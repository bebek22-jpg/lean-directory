import LeanBunker.Model.Trace

open LeanBunker.Model

private def Backed {T : Sorts} (o : Oracle T) (s : State T) : Prop :=
  ∀ i : Slot, s.approvals i = true →
    s.finalized = true ∧ s.pending = true ∧
      ∃ σ : T.Sig, o.valid (s.keys i) s.nonce s.pendingHash σ = .ok true

private theorem backed_step {T : Sorts} (o : Oracle T) (s s' : State T) (i : Instr T)
    (hs : Backed o s) (h : step o s i = .ok s') : Backed o s' := by
  cases i with
  | addKey c sg idx raw =>
    obtain ⟨-, -, hf, hi, k, -, -, -, rfl⟩ := step_addKey_ok h
    intro j hj
    exact absurd (hs j hj).1 (by rw [hf]; simp)
  | finalize c sg =>
    obtain ⟨-, -, hf, -, -, rfl⟩ := step_finalize_ok h
    intro j hj
    exact absurd (hs j hj).1 (by rw [hf]; simp)
  | propose hash idx σ =>
    obtain ⟨hf, hi, -, -, hval, hcase⟩ := step_propose_ok h
    intro j hj
    rcases hcase with ⟨hp, hh, -, rfl⟩ | ⟨-, rfl⟩
    · by_cases hji : j = ⟨idx, hi⟩
      · subst hji
        exact ⟨hf, hp, σ, by simpa [hh] using hval⟩
      · have hj' : s.approvals j = true := by
          simpa [setBit, hji] using hj
        obtain ⟨-, -, σ', hσ'⟩ := hs j hj'
        exact ⟨hf, hp, σ', by simpa [hh] using hσ'⟩
    · have hji : j = ⟨idx, hi⟩ := by
        simpa [onlyBit] using hj
      subst hji
      exact ⟨hf, rfl, σ, hval⟩
  | approve idx σ =>
    obtain ⟨hf, hp, hi, -, -, -, hval, rfl⟩ := step_approve_ok h
    intro j hj
    by_cases hji : j = ⟨idx, hi⟩
    · subst hji
      exact ⟨hf, hp, σ, hval⟩
    · have hj' : s.approvals j = true := by
        simpa [setBit, hji] using hj
      obtain ⟨-, -, σ', hσ'⟩ := hs j hj'
      exact ⟨hf, hp, σ', hσ'⟩
  | execute b c =>
    obtain ⟨-, -, -, -, -, hr⟩ := step_execute_ok h
    obtain ⟨ks, t, -, rfl⟩ := runAction_ok hr
    intro j hj
    simp [noBits] at hj
  | executeWithSigs es b c =>
    obtain ⟨-, -, -, -, -, hr⟩ := step_executeWithSigs_ok h
    obtain ⟨ks, t, -, rfl⟩ := runAction_ok hr
    intro j hj
    simp [noBits] at hj

private theorem backed_reachable {T : Sorts} (o : Oracle T) (s : State T)
    (hr : Reachable o s) : Backed o s := by
  obtain ⟨a, t, n, zk, zh, s0, tr, hi, rfl⟩ := hr
  refine runs_preserves (Backed o) o (fun s s' i hs h => backed_step o s s' i hs h) tr s0 ?_
  unfold init at hi
  split at hi
  · cases hi
    intro j hj
    simp [noBits] at hj
  · cases hi

theorem LeanBunker.Model.execute_backed_by_current_signatures {T : Sorts} (o : Oracle T)
    (s s' : State T) (action : T.Bytes) (ctx : T.Ctx) (hr : Reachable o s)
    (h : step o s (.execute action ctx) = .ok s') :
    ∃ S : List Slot, S.Nodup ∧ s.threshold ≤ S.length ∧
      ∀ i ∈ S, s.present i = true ∧ i.val < s.keyCount ∧
        ∃ σ : T.Sig, o.valid (s.keys i) s.nonce (o.sha action) σ = .ok true := by
  obtain ⟨-, -, hh, S, hnd, hlen, hS⟩ := I1_execute_needs_quorum o s s' action ctx h
  refine ⟨S, hnd, hlen, fun i hi => ?_⟩
  obtain ⟨ha, hp, hk⟩ := hS i hi
  obtain ⟨-, -, σ, hσ⟩ := backed_reachable o s hr i ha
  exact ⟨hp, hk, σ, by simpa [hh] using hσ⟩
