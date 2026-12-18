import Geppetto

open LeanSVM in
theorem Geppetto.Verify.close_exact (target recipient : AccountView) (s s' : SvmState)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00)
    (hrec : recipient + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7)
    (hdisj : recipient + ABI.accLamportsOffset + 8 ≤ target + ABI.accOwnerOffset ∨
      target + ABI.accDataOffset + 8 ≤ recipient + ABI.accLamportsOffset)
    (h : Geppetto.AccountView.close target recipient s = .ok () s') :
    s'.readU64 (target + ABI.accLamportsOffset) = 0 ∧
    s'.readU64 (recipient + ABI.accLamportsOffset) =
      s.readU64 (recipient + ABI.accLamportsOffset) + s.readU64 (target + ABI.accLamportsOffset) ∧
    s'.readU64 (target + ABI.accDataLenOffset) = 0 ∧
    ∀ k : UInt64, k < 32 → s'.mem (target + ABI.accOwnerOffset + k) = 0 := by
  have htgtN : target.toNat ≤ 0xFFFFFFFFFFFFFF00 := htgt
  have hrecN : (recipient + ABI.accLamportsOffset).toNat ≤ 0xFFFFFFFFFFFFFFF7 := hrec
  -- Bounds for every word `close` writes inside the target header.
  have hb : ∀ off : UInt64, off ≤ 96 → target + off ≤ 0xFFFFFFFFFFFFFFF7 := by
    intro off hoff
    have hoffN : off.toNat ≤ 96 := hoff
    apply UInt64.le_iff_toNat_le.mpr
    simp only [UInt64.toNat_add,
      show (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 0xFFFFFFFFFFFFFFF7 from rfl]
    omega
  have hleT0 : ∀ a b : UInt64, a ≤ 96 → b ≤ 96 → a ≤ b → target + a ≤ target + b := by
    intro a b ha hb hab
    have haN : a.toNat ≤ 96 := ha
    have hbN : b.toNat ≤ 96 := hb
    have habN : a.toNat ≤ b.toNat := hab
    apply UInt64.le_iff_toNat_le.mpr
    simp only [UInt64.toNat_add]
    omega
  have hleT : ∀ a b : UInt64, a ≤ 96 → b ≤ 96 → a + 8 ≤ b →
      target + a + 8 ≤ target + b := by
    intro a b ha hb hab
    have haN : a.toNat ≤ 96 := ha
    have hbN : b.toNat ≤ 96 := hb
    have habN : (a + 8).toNat ≤ b.toNat := hab
    have h8 : (8 : UInt64).toNat = 8 := rfl
    apply UInt64.le_iff_toNat_le.mpr
    simp only [UInt64.toNat_add, h8] at habN ⊢
    omega
  have hltT : ∀ a b : UInt64, a ≤ 96 → b ≤ 96 → a < b → target + a < target + b := by
    intro a b ha hb hab
    have haN : a.toNat ≤ 96 := ha
    have hbN : b.toNat ≤ 96 := hb
    have habN : a.toNat < b.toNat := hab
    apply UInt64.lt_iff_toNat_lt.mpr
    simp only [UInt64.toNat_add]
    omega
  have hown : ∀ off : UInt64, off ≤ 64 →
      (target + ABI.accOwnerOffset) + off = target + (40 + off) := by
    intro off _
    show (target + 40) + off = target + (40 + off)
    rw [UInt64.add_assoc]
  -- The recipient lamport word is disjoint from every target header word in
  -- [target+40, target+96).
  have hrecDisj : ∀ off : UInt64, 40 ≤ off → off ≤ 88 →
      (target + off) + 8 ≤ recipient + ABI.accLamportsOffset ∨
      recipient + ABI.accLamportsOffset + 8 ≤ target + off := by
    intro off h1 h2
    rcases hdisj with hd | hd
    · right
      exact Nat.le_trans hd (hleT0 ABI.accOwnerOffset off (by decide)
        (Nat.le_trans h2 (by decide)) h1)
    · left
      have hd' : target + 96 ≤ recipient + ABI.accLamportsOffset := by
        have h96 : target + ABI.accDataOffset + 8 = target + 96 := by
          show (target + 88) + 8 = target + 96
          rw [UInt64.add_assoc, show (88 : UInt64) + 8 = 96 from rfl]
        rwa [h96] at hd
      exact Nat.le_trans (hleT off 96 (Nat.le_trans h2 (by decide)) (by decide)
        (by
          have h2N : off.toNat ≤ 88 := h2
          apply UInt64.le_iff_toNat_le.mpr
          simp only [UInt64.toNat_add, show (8 : UInt64).toNat = 8 from rfl,
            show (96 : UInt64).toNat = 96 from rfl]
          omega)) hd'
  unfold Geppetto.AccountView.close at h
  dsimp only [bind, SolanaM.bind] at h
  cases hw1 : Geppetto.AccountView.requireWritable target
      Geppetto.ProgramError.invalidAccountData s with
  | err _ _ => rw [hw1] at h; cases h
  | ok _ sw1 =>
    rw [hw1] at h; dsimp only at h
    have hsw1 : sw1 = s :=
      ((Geppetto.Verify.requireWritable_ok_iff target _ s sw1).mp hw1).1
    rw [hsw1] at h
    cases hw2 : Geppetto.AccountView.requireWritable recipient
        Geppetto.ProgramError.invalidAccountData s with
    | err _ _ => rw [hw2] at h; cases h
    | ok _ sw2 =>
      rw [hw2] at h; dsimp only at h
      have hsw2 : sw2 = s :=
        ((Geppetto.Verify.requireWritable_ok_iff recipient _ s sw2).mp hw2).1
      rw [hsw2] at h
      cases hsame : pubkeyEq (LeanSVM.AccountView.keyPtr target)
          (LeanSVM.AccountView.keyPtr recipient) s with
      | err _ _ => rw [hsame] at h; cases h
      | ok isSame ss =>
        rw [hsame] at h; dsimp only at h
        have hss : ss = s :=
          (LeanSVM.Verify.pubkeyEq_ok_iff _ _ isSame s ss).mp hsame |>.2
        rw [hss] at h
        cases isSame
        · unfold SolanaM.require at h; simp [SolanaM.pure] at h
          unfold LeanSVM.AccountView.lamports LeanSVM.rawLoadU64 at h
          dsimp only at h
          cases hadd : checkedAdd64 (s.readU64 (recipient + ABI.accLamportsOffset))
              (s.readU64 (target + ABI.accLamportsOffset)) s with
          | err _ _ => rw [hadd] at h; cases h
          | ok newRec sadd =>
            rw [hadd] at h
            have hspec := (LeanSVM.Verify.checkedAdd64_ok_iff _ _ newRec s sadd).mp hadd
            rcases hspec with ⟨_, hnew, _, hsadd⟩
            rw [hsadd] at h
            unfold LeanSVM.AccountView.setLamports LeanSVM.AccountView.dataLen
              LeanSVM.AccountView.dataPtr LeanSVM.AccountView.ownerPtr
              LeanSVM.rawStoreU64 LeanSVM.rawLoadU64 at h
            dsimp only [bind, SolanaM.bind] at h
            -- Normalise the owner-word addresses: (target+40)+8 = target+48 etc.
            rw [hown 8 (by decide), hown 16 (by decide), hown 24 (by decide)] at h
            split at h <;> cases h
            all_goals
              refine ⟨?_, ?_, ?_, ?_⟩
              · -- target lamports = 0: peel owner/dataLen/(data)/recipient writes
                rw [SvmState.readU64_writeU64_disjoint _ _ _ _
                      (Or.inl (hleT (40+24) ABI.accLamportsOffset (by decide) (by decide) (by decide)))
                      (hb (40+24) (by decide)) (hb ABI.accLamportsOffset (by decide)),
                    SvmState.readU64_writeU64_disjoint _ _ _ _
                      (Or.inl (hleT (40+16) ABI.accLamportsOffset (by decide) (by decide) (by decide)))
                      (hb (40+16) (by decide)) (hb ABI.accLamportsOffset (by decide)),
                    SvmState.readU64_writeU64_disjoint _ _ _ _
                      (Or.inl (hleT (40+8) ABI.accLamportsOffset (by decide) (by decide) (by decide)))
                      (hb (40+8) (by decide)) (hb ABI.accLamportsOffset (by decide)),
                    SvmState.readU64_writeU64_disjoint _ _ _ _
                      (Or.inl (hleT ABI.accOwnerOffset ABI.accLamportsOffset (by decide) (by decide) (by decide)))
                      (hb ABI.accOwnerOffset (by decide)) (hb ABI.accLamportsOffset (by decide)),
                    SvmState.readU64_writeU64_disjoint _ _ _ _
                      (Or.inr (hleT ABI.accLamportsOffset ABI.accDataLenOffset (by decide) (by decide) (by decide)))
                      (hb ABI.accDataLenOffset (by decide)) (hb ABI.accLamportsOffset (by decide))]
                try rw [SvmState.readU64_writeU64_disjoint _ _ _ _
                      (Or.inr (hleT ABI.accLamportsOffset ABI.accDataOffset (by decide) (by decide) (by decide)))
                      (hb ABI.accDataOffset (by decide)) (hb ABI.accLamportsOffset (by decide))]
                rw [SvmState.readU64_writeU64_disjoint _ _ _ _
                      (by rcases hrecDisj ABI.accLamportsOffset (by decide) (by decide) with hd | hd
                          · exact Or.inr hd
                          · exact Or.inl hd)
                      hrec (hb ABI.accLamportsOffset (by decide)),
                    SvmState.readU64_writeU64_same]
              · -- recipient gains exactly target's old balance
                rw [SvmState.readU64_writeU64_disjoint _ _ _ _
                      (hrecDisj (40+24) (by decide) (by decide)) (hb (40+24) (by decide)) hrec,
                    SvmState.readU64_writeU64_disjoint _ _ _ _
                      (hrecDisj (40+16) (by decide) (by decide)) (hb (40+16) (by decide)) hrec,
                    SvmState.readU64_writeU64_disjoint _ _ _ _
                      (hrecDisj (40+8) (by decide) (by decide)) (hb (40+8) (by decide)) hrec,
                    SvmState.readU64_writeU64_disjoint _ _ _ _
                      (hrecDisj ABI.accOwnerOffset (by decide) (by decide)) (hb ABI.accOwnerOffset (by decide)) hrec,
                    SvmState.readU64_writeU64_disjoint _ _ _ _
                      (hrecDisj ABI.accDataLenOffset (by decide) (by decide)) (hb ABI.accDataLenOffset (by decide)) hrec]
                try rw [SvmState.readU64_writeU64_disjoint _ _ _ _
                      (hrecDisj ABI.accDataOffset (by decide) (by decide)) (hb ABI.accDataOffset (by decide)) hrec]
                rw [SvmState.readU64_writeU64_same, hnew]
              · -- data_len = 0
                rw [SvmState.readU64_writeU64_disjoint _ _ _ _
                      (Or.inl (hleT (40+24) ABI.accDataLenOffset (by decide) (by decide) (by decide)))
                      (hb (40+24) (by decide)) (hb ABI.accDataLenOffset (by decide)),
                    SvmState.readU64_writeU64_disjoint _ _ _ _
                      (Or.inl (hleT (40+16) ABI.accDataLenOffset (by decide) (by decide) (by decide)))
                      (hb (40+16) (by decide)) (hb ABI.accDataLenOffset (by decide)),
                    SvmState.readU64_writeU64_disjoint _ _ _ _
                      (Or.inl (hleT (40+8) ABI.accDataLenOffset (by decide) (by decide) (by decide)))
                      (hb (40+8) (by decide)) (hb ABI.accDataLenOffset (by decide)),
                    SvmState.readU64_writeU64_disjoint _ _ _ _
                      (Or.inl (hleT ABI.accOwnerOffset ABI.accDataLenOffset (by decide) (by decide) (by decide)))
                      (hb ABI.accOwnerOffset (by decide)) (hb ABI.accDataLenOffset (by decide)),
                    SvmState.readU64_writeU64_same]
              · -- owner bytes all zero
                intro k hk
                have hx : target + ABI.accOwnerOffset + k = target + (40 + k) := by
                  show (target + 40) + k = target + (40 + k)
                  rw [UInt64.add_assoc]
                rw [hx]
                have hkN : k.toNat < 32 := hk
                have h40 : (40 : UInt64).toNat = 40 := rfl
                have hk40 : (40 + k).toNat = 40 + k.toNat := by
                  rw [UInt64.toNat_add, h40]; omega
                have hk96 : 40 + k ≤ 96 := by
                  apply UInt64.le_iff_toNat_le.mpr
                  rw [hk40, show (96 : UInt64).toNat = 96 from rfl]; omega
                have h40lt : ∀ n : UInt64, n ≤ 32 → k < n → 40 + k < 40 + n := by
                  intro n hn hkn
                  have hnN : n.toNat ≤ 32 := hn
                  have hknN : k.toNat < n.toNat := hkn
                  apply UInt64.lt_iff_toNat_lt.mpr
                  rw [hk40, UInt64.toNat_add, h40]; omega
                have hltK : ∀ n m : UInt64, k < n → n ≤ m → m ≤ 32 → 40 + k < 40 + m := by
                  intro n m hkn hnm hm
                  exact h40lt m hm (by
                    have hknN : k.toNat < n.toNat := hkn
                    have hnmN : n.toNat ≤ m.toNat := hnm
                    apply UInt64.lt_iff_toNat_lt.mpr; omega)
                have h40n : (ABI.accOwnerOffset).toNat = 40 := rfl
                have h48n : ((40 + 8 : UInt64)).toNat = 48 := rfl
                have h56n : ((40 + 16 : UInt64)).toNat = 56 := rfl
                have h64n : ((40 + 24 : UInt64)).toNat = 64 := rfl
                have haddr : ∀ off : UInt64, off ≤ 96 →
                    (target + off).toNat = target.toNat + off.toNat := by
                  intro off hoff
                  rw [UInt64.toNat_add]
                  have : off.toNat ≤ 96 := hoff
                  omega
                by_cases hk8 : k < 8
                · have hk8N : k.toNat < 8 := hk8
                  rw [SvmState.mem_writeU64_outside _ _ _ _ (hb (40+24) (by decide))
                        (Or.inl (hltT (40+k) (40+24) hk96 (by decide) (hltK 8 24 hk8 (by decide) (by decide)))),
                      SvmState.mem_writeU64_outside _ _ _ _ (hb (40+16) (by decide))
                        (Or.inl (hltT (40+k) (40+16) hk96 (by decide) (hltK 8 16 hk8 (by decide) (by decide)))),
                      SvmState.mem_writeU64_outside _ _ _ _ (hb (40+8) (by decide))
                        (Or.inl (hltT (40+k) (40+8) hk96 (by decide) (h40lt 8 (by decide) hk8)))]
                  exact LeanSVM.CPI.mem_writeU64_zero_inside _ _ _
                    (by rw [haddr ABI.accOwnerOffset (by decide) ]; simp only [h40n, h48n, h56n, h64n]; omega)
                    (by rw [haddr ABI.accOwnerOffset (by decide), haddr (40 + k) hk96 ]; simp only [h40n, h48n, h56n, h64n]; omega)
                    (by rw [haddr ABI.accOwnerOffset (by decide), haddr (40 + k) hk96 ]; simp only [h40n, h48n, h56n, h64n]; omega)
                by_cases hk16 : k < 16
                · have hk8N : ¬ k.toNat < 8 := hk8
                  have hk16N : k.toNat < 16 := hk16
                  rw [SvmState.mem_writeU64_outside _ _ _ _ (hb (40+24) (by decide))
                        (Or.inl (hltT (40+k) (40+24) hk96 (by decide) (hltK 16 24 hk16 (by decide) (by decide)))),
                      SvmState.mem_writeU64_outside _ _ _ _ (hb (40+16) (by decide))
                        (Or.inl (hltT (40+k) (40+16) hk96 (by decide) (h40lt 16 (by decide) hk16)))]
                  exact LeanSVM.CPI.mem_writeU64_zero_inside _ _ _
                    (by rw [haddr (40+8) (by decide) ]; simp only [h40n, h48n, h56n, h64n]; omega)
                    (by rw [haddr (40+8) (by decide), haddr (40 + k) hk96 ]; simp only [h40n, h48n, h56n, h64n]; omega)
                    (by rw [haddr (40+8) (by decide), haddr (40 + k) hk96 ]; simp only [h40n, h48n, h56n, h64n]; omega)
                by_cases hk24 : k < 24
                · have hk16N : ¬ k.toNat < 16 := hk16
                  have hk24N : k.toNat < 24 := hk24
                  rw [SvmState.mem_writeU64_outside _ _ _ _ (hb (40+24) (by decide))
                        (Or.inl (hltT (40+k) (40+24) hk96 (by decide) (h40lt 24 (by decide) hk24)))]
                  exact LeanSVM.CPI.mem_writeU64_zero_inside _ _ _
                    (by rw [haddr (40+16) (by decide) ]; simp only [h40n, h48n, h56n, h64n]; omega)
                    (by rw [haddr (40+16) (by decide), haddr (40 + k) hk96 ]; simp only [h40n, h48n, h56n, h64n]; omega)
                    (by rw [haddr (40+16) (by decide), haddr (40 + k) hk96 ]; simp only [h40n, h48n, h56n, h64n]; omega)
                · have hk24N : ¬ k.toNat < 24 := hk24
                  exact LeanSVM.CPI.mem_writeU64_zero_inside _ _ _
                    (by rw [haddr (40+24) (by decide) ]; simp only [h40n, h48n, h56n, h64n]; omega)
                    (by rw [haddr (40+24) (by decide), haddr (40 + k) hk96 ]; simp only [h40n, h48n, h56n, h64n]; omega)
                    (by rw [haddr (40+24) (by decide), haddr (40 + k) hk96 ]; simp only [h40n, h48n, h56n, h64n]; omega)
        · unfold SolanaM.require at h; simp [SolanaM.fail] at h
