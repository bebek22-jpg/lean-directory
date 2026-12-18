import Postbasis.Policy

open Postbasis.Policy

private theorem amount_le_of_check (s : State) (a : Action) (f : Facts)
    (h : check s a f = 0) (hop : a.op = 1) : a.amount ≤ s.balance := by
  unfold check checkAuthorized at h
  rw [hop] at h
  simp only [beq_iff_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ne_eq,
    Bool.not_eq_false, ite_true, ite_false,
    show ¬ ((1 : UInt64) < 1 ∨ (1 : UInt64) > 6) by decide,
    show ¬ ((1 : UInt64) = 6) by decide,
    show ((1 : UInt64) != 4) = true from rfl, and_true] at h
  by_cases hc : (!validState s) = true
  · simp only [hc, ite_true] at h; exact absurd h (by decide)
  simp only [hc, ite_false] at h
  by_cases hc : s.nonce = maxNonce
  · simp only [hc, ite_true] at h; exact absurd h (by decide)
  simp only [hc, ite_false] at h
  by_cases hc : (!f.domain) = true
  · simp only [hc, ite_true] at h; exact absurd h (by decide)
  simp only [hc, ite_false] at h
  by_cases hc : (a.version != s.version) = true
  · simp only [hc, ite_true] at h; exact absurd h (by decide)
  simp only [hc, ite_false] at h
  by_cases hc : (a.nonce != s.nonce) = true
  · simp only [hc, ite_true] at h; exact absurd h (by decide)
  simp only [hc, ite_false] at h
  by_cases hc : a.expires < a.slot ∨ a.expires > expiryLimit a.slot
  · simp only [hc, ite_true] at h; exact absurd h (by decide)
  simp only [hc, ite_false] at h
  by_cases hc : (!f.signature) = true
  · simp only [hc, ite_true] at h; exact absurd h (by decide)
  simp only [hc, ite_false] at h
  by_cases hc : s.pending = 1
  · simp only [hc, ite_true] at h; exact absurd h (by decide)
  simp only [hc, ite_false] at h
  by_cases hc : (!f.fields) = true
  · simp only [hc, ite_true] at h; exact absurd h (by decide)
  simp only [hc, ite_false] at h
  by_cases hc : (!f.destination) = true
  · simp only [hc, ite_true] at h; exact absurd h (by decide)
  simp only [hc, ite_false] at h
  by_cases hc : a.amount = 0 ∨ a.amount > s.balance
  · simp only [hc, ite_true] at h; exact absurd h (by decide)
  simp only [not_or] at hc
  exact UInt64.le_iff_toNat_le.mpr (by
    have hlt : ¬ s.balance.toNat < a.amount.toNat :=
      fun hh => hc.2 (UInt64.lt_iff_toNat_lt.mpr hh)
    omega)

private theorem step_balance (s : State) (a : Action) (f : Facts) :
    (step s a f).state.balance.toNat +
      (if (step s a f).code = 0 ∧ a.op = 1 then a.amount.toNat else 0)
      = s.balance.toNat := by
  unfold step
  dsimp only
  by_cases hc : check s a f = 0
  · have hbeq : (check s a f == 0) = true := by simp [hc]
    simp only [hbeq, eq_self_iff_true, ite_true]
    unfold commit
    dsimp only
    by_cases hop : a.op = 1
    · have hle := amount_le_of_check s a f hc hop
      have hbeq1 : (a.op == 1) = true := by simp [hop]
      simp only [hbeq1, eq_self_iff_true, ite_true]
      simp only [hop, and_true, ite_true]
      rw [UInt64.toNat_sub_of_le _ _ hle]
      have h2 : a.amount.toNat ≤ s.balance.toNat := UInt64.le_iff_toNat_le.mp hle
      omega
    · have hbeq1 : (a.op == 1) = false := by simp [hop]
      simp only [hbeq1, Bool.false_eq_true, ite_false, hop, and_false, Nat.add_zero]
  · have hbeq : (check s a f == 0) = false := by simp [hc]
    simp only [hbeq, Bool.false_eq_true, ite_false, hc, false_and, Nat.add_zero]

private theorem fold_balance (tr : List (Action × Facts)) (s : State) (n : Nat) :
    (tr.foldl (fun (acc : State × Nat) af =>
      let res := step acc.1 af.1 af.2
      (res.state, acc.2 + (if res.code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0))) (s, n)).1.balance.toNat +
    (tr.foldl (fun (acc : State × Nat) af =>
      let res := step acc.1 af.1 af.2
      (res.state, acc.2 + (if res.code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0))) (s, n)).2
    = s.balance.toNat + n := by
  induction tr generalizing s n with
  | nil => simp
  | cons af tr ih =>
    simp only [List.foldl_cons]
    have h1 := ih ((step s af.1 af.2).state)
      (n + (if (step s af.1 af.2).code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0))
    have h2 := step_balance s af.1 af.2
    show (tr.foldl (fun (acc : State × Nat) af =>
      let res := step acc.1 af.1 af.2
      (res.state, acc.2 + (if res.code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0)))
      ((step s af.1 af.2).state, n + (if (step s af.1 af.2).code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0))).1.balance.toNat +
    (tr.foldl (fun (acc : State × Nat) af =>
      let res := step acc.1 af.1 af.2
      (res.state, acc.2 + (if res.code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0)))
      ((step s af.1 af.2).state, n + (if (step s af.1 af.2).code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0))).2
    = s.balance.toNat + n
    omega

private theorem pending_op (t : State) (a : Action) (f : Facts)
    (hp : t.pending = 1) (h : (step t a f).code = 0) : a.op = 4 ∨ a.op = 6 := by
  unfold step at h
  dsimp only at h
  by_cases hc : check t a f = 0
  · by_cases h6 : a.op = 6
    · exact Or.inr h6
    · left
      by_cases h4 : a.op = 4
      · exact h4
      · exfalso
        unfold check checkAuthorized at hc
        simp only [beq_iff_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ne_eq,
          Bool.not_eq_false, hp, h6, h4, bne_iff_ne, eq_self_iff_true, not_false_eq_true, and_true, true_and, ite_true] at hc
        by_cases c1 : (!validState t) = true
        · simp only [c1, ite_true] at hc; exact absurd hc (by decide)
        simp only [c1, Bool.false_eq_true, ite_false] at hc
        by_cases c2 : a.op < 1 ∨ a.op > 6
        · simp only [c2, ite_true] at hc; exact absurd hc (by decide)
        simp only [c2, Bool.false_eq_true, ite_false] at hc
        by_cases c3 : t.nonce = maxNonce
        · simp only [c3, ite_true] at hc; exact absurd hc (by decide)
        simp only [c3, Bool.false_eq_true, ite_false] at hc
        by_cases c4 : (!f.domain) = true
        · simp only [c4, ite_true] at hc; exact absurd hc (by decide)
        simp only [c4, Bool.false_eq_true, ite_false] at hc
        by_cases c5 : a.version ≠ t.version
        · simp only [c5, not_false_eq_true, ite_true] at hc; exact absurd hc (by decide)
        simp only [c5, Bool.false_eq_true, ite_false] at hc
        by_cases c6 : a.nonce ≠ t.nonce
        · simp only [c6, not_false_eq_true, ite_true] at hc; exact absurd hc (by decide)
        simp only [c6, Bool.false_eq_true, ite_false] at hc
        by_cases c7 : a.expires < a.slot ∨ a.expires > expiryLimit a.slot
        · simp only [c7, ite_true] at hc; exact absurd hc (by decide)
        simp only [c7, Bool.false_eq_true, ite_false] at hc
        by_cases c8 : (!f.signature) = true
        · simp only [c8, ite_true] at hc; exact absurd hc (by decide)
        simp only [c8, Bool.false_eq_true, ite_false] at hc
        exact absurd hc (by decide)
  · have hbeq : (check t a f == 0) = false := by simp [hc]
    simp only [hbeq, Bool.false_eq_true, ite_false] at h
    exact absurd h hc

theorem Postbasis.Policy.withdrawals_paused_and_balance_accounted (s : State)
    (tr : List (Action × Facts)) :
    let r := tr.foldl (fun (acc : State × Nat) af =>
      let res := step acc.1 af.1 af.2
      (res.state, acc.2 + (if res.code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0))) (s, 0)
    r.1.balance.toNat + r.2 = s.balance.toNat ∧
      ∀ (t : State) (a : Action) (f : Facts), t.pending = 1 → (step t a f).code = 0 →
        a.op = 4 ∨ a.op = 6 := by
  refine ⟨?_, fun t a f hp h => pending_op t a f hp h⟩
  have h := fold_balance tr s 0
  simpa using h

