import LeanMultisig.Model.StateMachine

namespace B004Aux

open LeanMultisig.Model

/-- One successful use: either it draws down the remaining amount exactly
    (no period reset), or it strictly advances `lastReset` (a reset). -/
private theorem step_facts {sl s : SpendingLimit} {a now : Nat}
    (h : spendingLimitUse sl a now = .ok s) :
    sl.lastReset ≤ s.lastReset ∧
      (a + s.remainingAmount = sl.remainingAmount ∨ sl.lastReset < s.lastReset) := by
  unfold spendingLimitUse at h
  dsimp only at h
  by_cases hreset :
      (sl.periodSeconds > 0 && now > sl.lastReset &&
        now - sl.lastReset > sl.periodSeconds) = true
  · simp only [hreset, ↓reduceIte] at h
    have hc : sl.periodSeconds > 0 ∧ now > sl.lastReset ∧
        now - sl.lastReset > sl.periodSeconds := by
      simpa [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hreset
    by_cases hgt : a > sl.amount
    · simp [hgt] at h
    · simp only [hgt, ↓reduceIte, Except.ok.injEq] at h
      subst h
      simp only
      constructor
      · omega
      · right
        have hper : 1 ≤ (now - sl.lastReset) / sl.periodSeconds := by
          rw [Nat.le_div_iff_mul_le hc.1]
          simp
          omega
        have : sl.periodSeconds ≤
            (now - sl.lastReset) / sl.periodSeconds * sl.periodSeconds :=
          Nat.le_mul_of_pos_left _ hper
        omega
  · simp only [hreset, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hgt : a > sl.remainingAmount
    · simp [hgt] at h
    · simp only [hgt, ↓reduceIte, Except.ok.injEq] at h
      subst h
      simp only
      exact ⟨Nat.le_refl _, Or.inl (by omega)⟩

/-- Folding successful uses: either the total drawn plus what remains equals
    the starting remaining amount (no reset ever happened), or `lastReset`
    strictly increased at some point (and never decreases). -/
private theorem fold_facts :
    ∀ (uses : List (Nat × Nat)) (sl sl' : SpendingLimit),
      uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl' →
      sl.lastReset ≤ sl'.lastReset ∧
        ((uses.map Prod.fst).sum + sl'.remainingAmount = sl.remainingAmount ∨
          sl.lastReset < sl'.lastReset)
  | [], sl, sl', h => by
      rw [List.foldlM_nil] at h
      injection h with h
      subst h
      exact ⟨Nat.le_refl _, Or.inl (by simp)⟩
  | u :: uses, sl, sl', h => by
      simp only [List.foldlM_cons] at h
      -- h : (spendingLimitUse sl u.1 u.2 >>= fun s => foldlM ... s) = .ok sl'
      cases hstep : spendingLimitUse sl u.1 u.2 with
      | error e =>
          rw [hstep] at h
          cases h
      | ok s =>
          rw [hstep] at h
          dsimp only [bind, Except.bind] at h
          obtain ⟨hle1, hcase1⟩ := step_facts hstep
          obtain ⟨hle2, hcase2⟩ := fold_facts uses s sl' h
          refine ⟨Nat.le_trans hle1 hle2, ?_⟩
          simp only [List.map_cons, List.sum_cons]
          rcases hcase1 with hdraw | hlt1
          · rcases hcase2 with hdraw2 | hlt2
            · exact Or.inl (by omega)
            · exact Or.inr ((by omega))
          · exact Or.inr ((by omega))

end B004Aux

theorem LeanMultisig.Model.spendingLimitUse_total_within_period (sl sl' : SpendingLimit)
    (uses : List (Nat × Nat))
    (h : uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl')
    (hsame : sl'.lastReset = sl.lastReset) :
    (uses.map Prod.fst).sum ≤ sl.remainingAmount := by
  obtain ⟨-, hcase⟩ := B004Aux.fold_facts uses sl sl' h
  rcases hcase with hdraw | hlt
  · omega
  · omega

