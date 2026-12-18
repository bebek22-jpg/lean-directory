import ProtectedTransfer

open LeanSVM
open ProtectedTransfer

private theorem rawLoadU8_state {p : Ptr} {s s' : SvmState} {v : UInt8}
    (h : rawLoadU8 p s = .ok v s') : s' = s ∧ v = s.readU8 p := by
  unfold rawLoadU8 at h
  cases h
  exact ⟨rfl, rfl⟩

private theorem rawLoadU64_state {p : Ptr} {s s' : SvmState} {v : UInt64}
    (h : rawLoadU64 p s = .ok v s') : s' = s ∧ v = s.readU64 p := by
  unfold rawLoadU64 at h
  cases h
  exact ⟨rfl, rfl⟩

private theorem nextCursor_state {acc : Ptr} {s s' : SvmState} {v : Ptr}
    (h : AccountView.nextCursor acc s = .ok v s') : s' = s := by
  unfold AccountView.nextCursor at h
  obtain ⟨dup, s1, h1, h2⟩ := Verify.bind_ok h
  obtain ⟨rfl, -⟩ := rawLoadU8_state h1
  by_cases hd : dup = ABI.nonDupMarker
  · have hbeq : (dup == ABI.nonDupMarker) = true := by simp [hd]
    simp only [hbeq, eq_self_iff_true, ite_true] at h2
    obtain ⟨dlen, s2, h3, h4⟩ := Verify.bind_ok h2
    obtain ⟨rfl, -⟩ := rawLoadU64_state h3
    exact (Verify.pure_ok h4).2
  · have hbeq : (dup == ABI.nonDupMarker) = false := by simp [hd]
    simp only [hbeq, Bool.false_eq_true, ite_false] at h2
    exact (Verify.pure_ok h2).2

private theorem requireNonDup_state {acc : Ptr} {s s' : SvmState}
    (h : (AccountView.requireNonDup acc) s = .ok () s') : s' = s := by
  unfold AccountView.requireNonDup at h
  obtain ⟨b, s1, h1, h2⟩ := Verify.bind_ok h
  obtain ⟨rfl, -⟩ := rawLoadU8_state h1
  exact (Verify.require_ok h2).2

private theorem isWritable_state {acc : Ptr} {s s' : SvmState} {v : Bool}
    (h : AccountView.isWritable acc s = .ok v s') : s' = s := by
  unfold AccountView.isWritable at h
  obtain ⟨b, s1, h1, h2⟩ := Verify.bind_ok h
  obtain ⟨rfl, -⟩ := rawLoadU8_state h1
  exact (Verify.pure_ok h2).2

private theorem isSigner_val {acc : Ptr} {s s' : SvmState} {v : Bool}
    (h : AccountView.isSigner acc s = .ok v s') :
    s' = s ∧ v = (s.readU8 (acc + ABI.accIsSignerOffset) != 0) := by
  unfold AccountView.isSigner at h
  obtain ⟨b, s1, h1, h2⟩ := Verify.bind_ok h
  obtain ⟨rfl, hb⟩ := rawLoadU8_state h1
  obtain ⟨hv, hs⟩ := Verify.pure_ok h2
  exact ⟨hs, by rw [← hv, hb]⟩

private theorem dataLen_state {acc : Ptr} {s s' : SvmState} {v : UInt64}
    (h : AccountView.dataLen acc s = .ok v s') : s' = s := by
  unfold AccountView.dataLen at h
  exact (rawLoadU64_state h).1

private theorem readDataU64_state {acc : Ptr} {off : UInt64} {s s' : SvmState} {v : UInt64}
    (h : AccountView.readDataU64 acc off s = .ok v s') : s' = s := by
  unfold AccountView.readDataU64 at h
  exact (rawLoadU64_state h).1

private theorem pubkeyEq_state {p1 p2 : Ptr} {s s' : SvmState} {v : Bool}
    (h : pubkeyEq p1 p2 s = .ok v s') : s' = s ∧
      (v = true → s.readU64 p1 = s.readU64 p2 ∧ s.readU64 (p1 + 8) = s.readU64 (p2 + 8) ∧
        s.readU64 (p1 + 16) = s.readU64 (p2 + 16) ∧ s.readU64 (p1 + 24) = s.readU64 (p2 + 24)) := by
  unfold pubkeyEq at h
  obtain ⟨a0, s1, h1, hh1⟩ := Verify.bind_ok h
  obtain ⟨rfl, ha0⟩ := rawLoadU64_state h1
  obtain ⟨b0, s2, h2, hh2⟩ := Verify.bind_ok hh1
  obtain ⟨rfl, hb0⟩ := rawLoadU64_state h2
  rcases Classical.em (a0 = b0) with hc0 | hc0
  · have hne : (a0 != b0) = false := by simp only [hc0, bne_self_eq_false]
    simp only [hne, Bool.false_eq_true, ite_false] at hh2
    obtain ⟨a1, s3, h3, hh3⟩ := Verify.bind_ok hh2
    obtain ⟨rfl, ha1⟩ := rawLoadU64_state h3
    obtain ⟨b1, s4, h4, hh4⟩ := Verify.bind_ok hh3
    obtain ⟨rfl, hb1⟩ := rawLoadU64_state h4
    rcases Classical.em (a1 = b1) with hc1 | hc1
    · have hne : (a1 != b1) = false := by simp only [hc1, bne_self_eq_false]
      simp only [hne, Bool.false_eq_true, ite_false] at hh4
      obtain ⟨a2, s5, h5, hh5⟩ := Verify.bind_ok hh4
      obtain ⟨rfl, ha2⟩ := rawLoadU64_state h5
      obtain ⟨b2, s6, h6, hh6⟩ := Verify.bind_ok hh5
      obtain ⟨rfl, hb2⟩ := rawLoadU64_state h6
      rcases Classical.em (a2 = b2) with hc2 | hc2
      · have hne : (a2 != b2) = false := by simp only [hc2, bne_self_eq_false]
        simp only [hne, Bool.false_eq_true, ite_false] at hh6
        obtain ⟨a3, s7, h7, hh7⟩ := Verify.bind_ok hh6
        obtain ⟨rfl, ha3⟩ := rawLoadU64_state h7
        obtain ⟨b3, s8, h8, hh8⟩ := Verify.bind_ok hh7
        obtain ⟨rfl, hb3⟩ := rawLoadU64_state h8
        obtain ⟨hv, hs⟩ := Verify.pure_ok hh8
        refine ⟨hs, fun hvt => ⟨?_, ?_, ?_, ?_⟩⟩
        · rw [← ha0, ← hb0, hc0]
        · rw [← ha1, ← hb1, hc1]
        · rw [← ha2, ← hb2, hc2]
        · have hbeq : (a3 == b3) = true := by rw [hv, hvt]
          rw [← ha3, ← hb3, beq_iff_eq.mp hbeq]
      · have hne : (a2 != b2) = true := bne_iff_ne.mpr hc2
        simp only [hne, eq_self_iff_true, ite_true] at hh6
        obtain ⟨hv, hs⟩ := Verify.pure_ok hh6
        exact ⟨hs, fun hvt => absurd (hv.trans hvt) (by decide)⟩
    · have hne : (a1 != b1) = true := bne_iff_ne.mpr hc1
      simp only [hne, eq_self_iff_true, ite_true] at hh4
      obtain ⟨hv, hs⟩ := Verify.pure_ok hh4
      exact ⟨hs, fun hvt => absurd (hv.trans hvt) (by decide)⟩
  · have hne : (a0 != b0) = true := bne_iff_ne.mpr hc0
    simp only [hne, eq_self_iff_true, ite_true] at hh2
    obtain ⟨hv, hs⟩ := Verify.pure_ok hh2
    exact ⟨hs, fun hvt => absurd (hv.trans hvt) (by decide)⟩

private theorem checkVault_state {vault progId : Ptr} {s s' : SvmState}
    (h : (do
      AccountView.requireNonDup vault
      SolanaM.require (← AccountView.isWritable vault) Err.invalidAccountData
      SolanaM.require (← pubkeyEq (AccountView.ownerPtr vault) progId) Err.illegalOwner
      SolanaM.require ((← AccountView.dataLen vault) == vSize) Err.invalidAccountData
      SolanaM.require ((← AccountView.readDataU64 vault offMagic) == magic) Err.uninitializedAccount) s
      = .ok () s') : s' = s := by
  obtain ⟨_, s1, h1, hh1⟩ := Verify.bind_ok h
  have hs1 : s1 = s := requireNonDup_state h1
  subst s1
  obtain ⟨w, s2, h2, hh2⟩ := Verify.bind_ok hh1
  have hs2 : s2 = s := isWritable_state h2
  subst s2
  obtain ⟨_, s3, h3, hh3⟩ := Verify.bind_ok hh2
  have hs3 : s3 = s := (Verify.require_ok h3).2
  subst s3
  obtain ⟨pk, s4, h4, hh4⟩ := Verify.bind_ok hh3
  have hs4 : s4 = s := (pubkeyEq_state h4).1
  subst s4
  obtain ⟨_, s5, h5, hh5⟩ := Verify.bind_ok hh4
  have hs5 : s5 = s := (Verify.require_ok h5).2
  subst s5
  obtain ⟨dl, s6, h6, hh6⟩ := Verify.bind_ok hh5
  have hs6 : s6 = s := dataLen_state h6
  subst s6
  obtain ⟨_, s7, h7, hh7⟩ := Verify.bind_ok hh6
  have hs7 : s7 = s := (Verify.require_ok h7).2
  subst s7
  obtain ⟨mg, s8, h8, hh8⟩ := Verify.bind_ok hh7
  have hs8 : s8 = s := readDataU64_state h8
  subst s8
  exact (Verify.require_ok hh8).2

private theorem or_mul_pow (x y n : Nat) (hx : x < 2 ^ n) :
    x ||| y * 2 ^ n = x + y * 2 ^ n := by
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  have hdiv : (x ||| y * 2 ^ n) / 2 ^ n = y := by
    rw [Nat.or_div_two_pow]
    simp [Nat.div_eq_of_lt hx, Nat.mul_div_cancel y hpos]
  have hmod : (x ||| y * 2 ^ n) % 2 ^ n = x := by
    rw [Nat.or_mod_two_pow]
    simp [Nat.mod_eq_of_lt hx]
  have h := Nat.div_add_mod (x ||| y * 2 ^ n) (2 ^ n)
  rw [hdiv, hmod] at h
  calc x ||| y * 2 ^ n = 2 ^ n * y + x := h.symm
    _ = x + y * 2 ^ n := by rw [Nat.mul_comm (2 ^ n) y, Nat.add_comm]

private theorem readU32_toNat (s : SvmState) (a : UInt64) :
    (s.readU32 a).toNat = (s.mem a).toNat + (s.mem (a + 1)).toNat * 256
      + (s.mem (a + 2)).toNat * 65536 + (s.mem (a + 3)).toNat * 16777216 := by
  have h0 := (s.mem a).toNat_lt
  have h1 := (s.mem (a + 1)).toNat_lt
  have h2 := (s.mem (a + 2)).toNat_lt
  have h3 := (s.mem (a + 3)).toNat_lt
  unfold SvmState.readU32
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, Nat.shiftLeft_eq,
    show UInt32.toNat 8 % 32 = 8 by decide, show UInt32.toNat 16 % 32 = 16 by decide,
    show UInt32.toNat 24 % 32 = 24 by decide]
  rw [show (s.mem (a + 1)).toNat * 2 ^ 8 % 2 ^ 32 = (s.mem (a + 1)).toNat * 2 ^ 8 from
        Nat.mod_eq_of_lt (by omega),
      show (s.mem (a + 2)).toNat * 2 ^ 16 % 2 ^ 32 = (s.mem (a + 2)).toNat * 2 ^ 16 from
        Nat.mod_eq_of_lt (by omega),
      show (s.mem (a + 3)).toNat * 2 ^ 24 % 2 ^ 32 = (s.mem (a + 3)).toNat * 2 ^ 24 from
        Nat.mod_eq_of_lt (by omega),
      or_mul_pow _ _ 8 (by omega), or_mul_pow _ _ 16 (by omega), or_mul_pow _ _ 24 (by omega)]

private theorem readU64_toNat (s : SvmState) (a : UInt64) :
    (s.readU64 a).toNat = (s.mem a).toNat + (s.mem (a + 1)).toNat * 256
      + (s.mem (a + 2)).toNat * 65536 + (s.mem (a + 3)).toNat * 16777216
      + (s.mem (a + 4)).toNat * 4294967296 + (s.mem (a + 5)).toNat * 1099511627776
      + (s.mem (a + 6)).toNat * 281474976710656
      + (s.mem (a + 7)).toNat * 72057594037927936 := by
  have h0 := (s.mem a).toNat_lt
  have h1 := (s.mem (a + 1)).toNat_lt
  have h2 := (s.mem (a + 2)).toNat_lt
  have h3 := (s.mem (a + 3)).toNat_lt
  have h4 := (s.mem (a + 4)).toNat_lt
  have h5 := (s.mem (a + 5)).toNat_lt
  have h6 := (s.mem (a + 6)).toNat_lt
  have h7 := (s.mem (a + 7)).toNat_lt
  unfold SvmState.readU64
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, Nat.shiftLeft_eq,
    show UInt64.toNat 32 % 64 = 32 by decide, readU32_toNat,
    show ∀ x : UInt64, x + 4 + 1 = x + 5 from fun x => UInt64.add_assoc x 4 1,
    show ∀ x : UInt64, x + 4 + 2 = x + 6 from fun x => UInt64.add_assoc x 4 2,
    show ∀ x : UInt64, x + 4 + 3 = x + 7 from fun x => UInt64.add_assoc x 4 3]
  rw [show ((s.mem (a + 4)).toNat + (s.mem (a + 5)).toNat * 256
        + (s.mem (a + 6)).toNat * 65536 + (s.mem (a + 7)).toNat * 16777216) * 2 ^ 32 % 2 ^ 64
      = ((s.mem (a + 4)).toNat + (s.mem (a + 5)).toNat * 256
        + (s.mem (a + 6)).toNat * 65536 + (s.mem (a + 7)).toNat * 16777216) * 2 ^ 32 from
        Nat.mod_eq_of_lt (by omega),
      or_mul_pow _ _ 32 (by omega)]
  omega

private theorem byte_of_readU64_eq (s : SvmState) (a b : UInt64)
    (h : s.readU64 a = s.readU64 b) (j : UInt64) (hj : j < 8) :
    s.readU8 (a + j) = s.readU8 (b + j) := by
  have hsum : (s.readU64 a).toNat = (s.readU64 b).toNat := by rw [h]
  rw [readU64_toNat, readU64_toNat] at hsum
  have ha0 := (s.mem a).toNat_lt
  have ha1 := (s.mem (a + 1)).toNat_lt
  have ha2 := (s.mem (a + 2)).toNat_lt
  have ha3 := (s.mem (a + 3)).toNat_lt
  have ha4 := (s.mem (a + 4)).toNat_lt
  have ha5 := (s.mem (a + 5)).toNat_lt
  have ha6 := (s.mem (a + 6)).toNat_lt
  have ha7 := (s.mem (a + 7)).toNat_lt
  have hb0 := (s.mem b).toNat_lt
  have hb1 := (s.mem (b + 1)).toNat_lt
  have hb2 := (s.mem (b + 2)).toNat_lt
  have hb3 := (s.mem (b + 3)).toNat_lt
  have hb4 := (s.mem (b + 4)).toNat_lt
  have hb5 := (s.mem (b + 5)).toNat_lt
  have hb6 := (s.mem (b + 6)).toNat_lt
  have hb7 := (s.mem (b + 7)).toNat_lt
  have hjn : j.toNat < 8 := by
    have hh := UInt64.lt_iff_toNat_lt.mp hj
    simpa using hh
  have hcases : j.toNat = 0 ∨ j.toNat = 1 ∨ j.toNat = 2 ∨ j.toNat = 3 ∨ j.toNat = 4 ∨ j.toNat = 5 ∨ j.toNat = 6 ∨ j.toNat = 7 := by omega
  rcases hcases with hjc | hjc | hjc | hjc | hjc | hjc | hjc | hjc
  · have hjj : j = 0 := UInt64.toNat_inj.mp hjc; subst hjj
    unfold SvmState.readU8
    rw [UInt64.add_zero, UInt64.add_zero]
    apply UInt8.toNat_inj.mp
    omega
  · have hjj : j = 1 := UInt64.toNat_inj.mp hjc; subst hjj
    unfold SvmState.readU8
    apply UInt8.toNat_inj.mp
    omega
  · have hjj : j = 2 := UInt64.toNat_inj.mp hjc; subst hjj
    unfold SvmState.readU8
    apply UInt8.toNat_inj.mp
    omega
  · have hjj : j = 3 := UInt64.toNat_inj.mp hjc; subst hjj
    unfold SvmState.readU8
    apply UInt8.toNat_inj.mp
    omega
  · have hjj : j = 4 := UInt64.toNat_inj.mp hjc; subst hjj
    unfold SvmState.readU8
    apply UInt8.toNat_inj.mp
    omega
  · have hjj : j = 5 := UInt64.toNat_inj.mp hjc; subst hjj
    unfold SvmState.readU8
    apply UInt8.toNat_inj.mp
    omega
  · have hjj : j = 6 := UInt64.toNat_inj.mp hjc; subst hjj
    unfold SvmState.readU8
    apply UInt8.toNat_inj.mp
    omega
  · have hjj : j = 7 := UInt64.toNat_inj.mp hjc; subst hjj
    unfold SvmState.readU8
    apply UInt8.toNat_inj.mp
    omega

open LeanSVM in
theorem ProtectedTransfer.cancel_ok_only_if_stored_sender_signed (sender progId : Ptr)
    (op : UInt8) (s s' : SvmState) (hop : op = opCancel ∨ op = opReclaim)
    (h : cancel sender progId op s = .ok () s') :
    s.readU8 (sender + ABI.accIsSignerOffset) ≠ 0 ∧
    ∃ vault : Ptr, AccountView.nextCursor sender s = .ok vault s ∧
      ∀ k : UInt64, k < 32 →
        s.readU8 (AccountView.dataPtr vault + offSender + k) =
          s.readU8 (AccountView.keyPtr sender + k) := by
  have addr0 : ∀ x : UInt64, x + 0 = x := fun x => UInt64.add_zero x
  change (do
    let vault ← AccountView.nextCursor sender
    AccountView.requireNonDup sender
    (do
      AccountView.requireNonDup vault
      SolanaM.require (← AccountView.isWritable vault) Err.invalidAccountData
      SolanaM.require (← pubkeyEq (AccountView.ownerPtr vault) progId) Err.illegalOwner
      SolanaM.require ((← AccountView.dataLen vault) == vSize) Err.invalidAccountData
      SolanaM.require ((← AccountView.readDataU64 vault offMagic) == magic) Err.uninitializedAccount)
    SolanaM.require (← AccountView.isWritable sender) Err.invalidAccountData
    let isSender ← pubkeyEq (AccountView.dataPtr vault + offSender) (AccountView.keyPtr sender)
    let signed ← AccountView.isSigner sender
    (do
      let now ← (do
        let buf ← stackAlloc 40
        let rc ← getClock buf
        SolanaM.require (rc == 0) Err.unsupportedSysvar
        loadU64 buf 32)
      let releaseAt ← AccountView.readDataU64 vault offRelAt
      let amount ← AccountView.readDataU64 vault offAmount
      let lam ← AccountView.lamports vault
      let (r, sd) ← payoutStep op (isSender && signed) now releaseAt amount lam
      AccountView.writeDataU64 vault offMagic 0
      AccountView.setLamports vault 0
      (do
        let bal ← AccountView.lamports sender
        let nb ← checkedAdd64 bal r
        AccountView.setLamports sender nb)
      (do
        let bal ← AccountView.lamports sender
        let nb ← checkedAdd64 bal sd
        AccountView.setLamports sender nb))) s = .ok () s' at h
  obtain ⟨vault, s1, hnc, hh1⟩ := Verify.bind_ok h
  have hs1 : s1 = s := nextCursor_state hnc
  subst s1
  obtain ⟨_, s2, h2, hh2⟩ := Verify.bind_ok hh1
  have hs2 : s2 = s := requireNonDup_state h2
  subst s2
  obtain ⟨_, s3, h3, hh3⟩ := Verify.bind_ok hh2
  have hs3 : s3 = s := checkVault_state h3
  subst s3
  obtain ⟨w, s4, h4, hh4⟩ := Verify.bind_ok hh3
  have hs4 : s4 = s := isWritable_state h4
  subst s4
  obtain ⟨_, s5, h5, hh5⟩ := Verify.bind_ok hh4
  have hs5 : s5 = s := (Verify.require_ok h5).2
  subst s5
  obtain ⟨isSender, s6, hpk, hh6⟩ := Verify.bind_ok hh5
  have hs6 : s6 = s := (pubkeyEq_state hpk).1
  subst s6
  obtain ⟨signed, s7, hsg, hh7⟩ := Verify.bind_ok hh6
  have hs7 : s7 = s := (isSigner_val hsg).1
  subst s7
  obtain ⟨now, sa, -, hh8⟩ := Verify.bind_ok hh7
  obtain ⟨releaseAt, sb, -, hh9⟩ := Verify.bind_ok hh8
  obtain ⟨amount, sc, -, hh10⟩ := Verify.bind_ok hh9
  obtain ⟨lam, sd0, -, hh11⟩ := Verify.bind_ok hh10
  obtain ⟨⟨r, sd⟩, se, hpay, -⟩ := Verify.bind_ok hh11
  have hok : (isSender && signed) = true := by
    obtain ⟨-, -, hc | hc | hc⟩ := Verify.payoutStep_ok hpay
    · exact hc.2.1
    · have hrel : op = opRelease := hc.2.1
      rcases hop with hop | hop <;> rw [hop] at hrel <;> exact absurd hrel (by decide)
    · exact hc.2.2.2.1
  simp only [Bool.and_eq_true] at hok
  obtain ⟨his, hsgn⟩ := hok
  have hsigner : s.readU8 (sender + ABI.accIsSignerOffset) ≠ 0 := by
    have hv := (isSigner_val hsg).2
    rw [hsgn] at hv
    intro hz
    rw [hz] at hv
    simp at hv
  obtain ⟨hchunk0, hchunk1, hchunk2, hchunk3⟩ := (pubkeyEq_state hpk).2 his
  refine ⟨hsigner, vault, hnc, fun k hk => ?_⟩
  have hkn : k.toNat < 32 := by
    have hh := UInt64.lt_iff_toNat_lt.mp hk
    simpa using hh
  have hcases : k.toNat = 0 ∨ k.toNat = 1 ∨ k.toNat = 2 ∨ k.toNat = 3 ∨ k.toNat = 4 ∨ k.toNat = 5 ∨ k.toNat = 6 ∨ k.toNat = 7 ∨ k.toNat = 8 ∨ k.toNat = 9 ∨ k.toNat = 10 ∨ k.toNat = 11 ∨ k.toNat = 12 ∨ k.toNat = 13 ∨ k.toNat = 14 ∨ k.toNat = 15 ∨ k.toNat = 16 ∨ k.toNat = 17 ∨ k.toNat = 18 ∨ k.toNat = 19 ∨ k.toNat = 20 ∨ k.toNat = 21 ∨ k.toNat = 22 ∨ k.toNat = 23 ∨ k.toNat = 24 ∨ k.toNat = 25 ∨ k.toNat = 26 ∨ k.toNat = 27 ∨ k.toNat = 28 ∨ k.toNat = 29 ∨ k.toNat = 30 ∨ k.toNat = 31 := by omega
  rcases hcases with hkc | hkc | hkc | hkc | hkc | hkc | hkc | hkc | hkc | hkc | hkc | hkc | hkc | hkc | hkc | hkc | hkc | hkc | hkc | hkc | hkc | hkc | hkc | hkc | hkc | hkc | hkc | hkc | hkc | hkc | hkc | hkc
  · have hkk : k = 0 := UInt64.toNat_inj.mp hkc; subst hkk
    exact byte_of_readU64_eq s _ _ hchunk0 0 (by decide)
  · have hkk : k = 1 := UInt64.toNat_inj.mp hkc; subst hkk
    have hb := byte_of_readU64_eq s _ _ hchunk0 1 (by decide)
    simpa only [show ∀ x : UInt64, x + 0 + 1 = x + 1 from fun x => UInt64.add_assoc x 0 1] using hb
  · have hkk : k = 2 := UInt64.toNat_inj.mp hkc; subst hkk
    have hb := byte_of_readU64_eq s _ _ hchunk0 2 (by decide)
    simpa only [show ∀ x : UInt64, x + 0 + 2 = x + 2 from fun x => UInt64.add_assoc x 0 2] using hb
  · have hkk : k = 3 := UInt64.toNat_inj.mp hkc; subst hkk
    have hb := byte_of_readU64_eq s _ _ hchunk0 3 (by decide)
    simpa only [show ∀ x : UInt64, x + 0 + 3 = x + 3 from fun x => UInt64.add_assoc x 0 3] using hb
  · have hkk : k = 4 := UInt64.toNat_inj.mp hkc; subst hkk
    have hb := byte_of_readU64_eq s _ _ hchunk0 4 (by decide)
    simpa only [show ∀ x : UInt64, x + 0 + 4 = x + 4 from fun x => UInt64.add_assoc x 0 4] using hb
  · have hkk : k = 5 := UInt64.toNat_inj.mp hkc; subst hkk
    have hb := byte_of_readU64_eq s _ _ hchunk0 5 (by decide)
    simpa only [show ∀ x : UInt64, x + 0 + 5 = x + 5 from fun x => UInt64.add_assoc x 0 5] using hb
  · have hkk : k = 6 := UInt64.toNat_inj.mp hkc; subst hkk
    have hb := byte_of_readU64_eq s _ _ hchunk0 6 (by decide)
    simpa only [show ∀ x : UInt64, x + 0 + 6 = x + 6 from fun x => UInt64.add_assoc x 0 6] using hb
  · have hkk : k = 7 := UInt64.toNat_inj.mp hkc; subst hkk
    have hb := byte_of_readU64_eq s _ _ hchunk0 7 (by decide)
    simpa only [show ∀ x : UInt64, x + 0 + 7 = x + 7 from fun x => UInt64.add_assoc x 0 7] using hb
  · have hkk : k = 8 := UInt64.toNat_inj.mp hkc; subst hkk
    have hb := byte_of_readU64_eq s _ _ hchunk1 0 (by decide)
    simpa only [addr0] using hb
  · have hkk : k = 9 := UInt64.toNat_inj.mp hkc; subst hkk
    have hb := byte_of_readU64_eq s _ _ hchunk1 1 (by decide)
    simpa only [show ∀ x : UInt64, x + 8 + 1 = x + 9 from fun x => UInt64.add_assoc x 8 1] using hb
  · have hkk : k = 10 := UInt64.toNat_inj.mp hkc; subst hkk
    have hb := byte_of_readU64_eq s _ _ hchunk1 2 (by decide)
    simpa only [show ∀ x : UInt64, x + 8 + 2 = x + 10 from fun x => UInt64.add_assoc x 8 2] using hb
  · have hkk : k = 11 := UInt64.toNat_inj.mp hkc; subst hkk
    have hb := byte_of_readU64_eq s _ _ hchunk1 3 (by decide)
    simpa only [show ∀ x : UInt64, x + 8 + 3 = x + 11 from fun x => UInt64.add_assoc x 8 3] using hb
  · have hkk : k = 12 := UInt64.toNat_inj.mp hkc; subst hkk
    have hb := byte_of_readU64_eq s _ _ hchunk1 4 (by decide)
    simpa only [show ∀ x : UInt64, x + 8 + 4 = x + 12 from fun x => UInt64.add_assoc x 8 4] using hb
  · have hkk : k = 13 := UInt64.toNat_inj.mp hkc; subst hkk
    have hb := byte_of_readU64_eq s _ _ hchunk1 5 (by decide)
    simpa only [show ∀ x : UInt64, x + 8 + 5 = x + 13 from fun x => UInt64.add_assoc x 8 5] using hb
  · have hkk : k = 14 := UInt64.toNat_inj.mp hkc; subst hkk
    have hb := byte_of_readU64_eq s _ _ hchunk1 6 (by decide)
    simpa only [show ∀ x : UInt64, x + 8 + 6 = x + 14 from fun x => UInt64.add_assoc x 8 6] using hb
  · have hkk : k = 15 := UInt64.toNat_inj.mp hkc; subst hkk
    have hb := byte_of_readU64_eq s _ _ hchunk1 7 (by decide)
    simpa only [show ∀ x : UInt64, x + 8 + 7 = x + 15 from fun x => UInt64.add_assoc x 8 7] using hb
  · have hkk : k = 16 := UInt64.toNat_inj.mp hkc; subst hkk
    have hb := byte_of_readU64_eq s _ _ hchunk2 0 (by decide)
    simpa only [addr0] using hb
  · have hkk : k = 17 := UInt64.toNat_inj.mp hkc; subst hkk
    have hb := byte_of_readU64_eq s _ _ hchunk2 1 (by decide)
    simpa only [show ∀ x : UInt64, x + 16 + 1 = x + 17 from fun x => UInt64.add_assoc x 16 1] using hb
  · have hkk : k = 18 := UInt64.toNat_inj.mp hkc; subst hkk
    have hb := byte_of_readU64_eq s _ _ hchunk2 2 (by decide)
    simpa only [show ∀ x : UInt64, x + 16 + 2 = x + 18 from fun x => UInt64.add_assoc x 16 2] using hb
  · have hkk : k = 19 := UInt64.toNat_inj.mp hkc; subst hkk
    have hb := byte_of_readU64_eq s _ _ hchunk2 3 (by decide)
    simpa only [show ∀ x : UInt64, x + 16 + 3 = x + 19 from fun x => UInt64.add_assoc x 16 3] using hb
  · have hkk : k = 20 := UInt64.toNat_inj.mp hkc; subst hkk
    have hb := byte_of_readU64_eq s _ _ hchunk2 4 (by decide)
    simpa only [show ∀ x : UInt64, x + 16 + 4 = x + 20 from fun x => UInt64.add_assoc x 16 4] using hb
  · have hkk : k = 21 := UInt64.toNat_inj.mp hkc; subst hkk
    have hb := byte_of_readU64_eq s _ _ hchunk2 5 (by decide)
    simpa only [show ∀ x : UInt64, x + 16 + 5 = x + 21 from fun x => UInt64.add_assoc x 16 5] using hb
  · have hkk : k = 22 := UInt64.toNat_inj.mp hkc; subst hkk
    have hb := byte_of_readU64_eq s _ _ hchunk2 6 (by decide)
    simpa only [show ∀ x : UInt64, x + 16 + 6 = x + 22 from fun x => UInt64.add_assoc x 16 6] using hb
  · have hkk : k = 23 := UInt64.toNat_inj.mp hkc; subst hkk
    have hb := byte_of_readU64_eq s _ _ hchunk2 7 (by decide)
    simpa only [show ∀ x : UInt64, x + 16 + 7 = x + 23 from fun x => UInt64.add_assoc x 16 7] using hb
  · have hkk : k = 24 := UInt64.toNat_inj.mp hkc; subst hkk
    have hb := byte_of_readU64_eq s _ _ hchunk3 0 (by decide)
    simpa only [addr0] using hb
  · have hkk : k = 25 := UInt64.toNat_inj.mp hkc; subst hkk
    have hb := byte_of_readU64_eq s _ _ hchunk3 1 (by decide)
    simpa only [show ∀ x : UInt64, x + 24 + 1 = x + 25 from fun x => UInt64.add_assoc x 24 1] using hb
  · have hkk : k = 26 := UInt64.toNat_inj.mp hkc; subst hkk
    have hb := byte_of_readU64_eq s _ _ hchunk3 2 (by decide)
    simpa only [show ∀ x : UInt64, x + 24 + 2 = x + 26 from fun x => UInt64.add_assoc x 24 2] using hb
  · have hkk : k = 27 := UInt64.toNat_inj.mp hkc; subst hkk
    have hb := byte_of_readU64_eq s _ _ hchunk3 3 (by decide)
    simpa only [show ∀ x : UInt64, x + 24 + 3 = x + 27 from fun x => UInt64.add_assoc x 24 3] using hb
  · have hkk : k = 28 := UInt64.toNat_inj.mp hkc; subst hkk
    have hb := byte_of_readU64_eq s _ _ hchunk3 4 (by decide)
    simpa only [show ∀ x : UInt64, x + 24 + 4 = x + 28 from fun x => UInt64.add_assoc x 24 4] using hb
  · have hkk : k = 29 := UInt64.toNat_inj.mp hkc; subst hkk
    have hb := byte_of_readU64_eq s _ _ hchunk3 5 (by decide)
    simpa only [show ∀ x : UInt64, x + 24 + 5 = x + 29 from fun x => UInt64.add_assoc x 24 5] using hb
  · have hkk : k = 30 := UInt64.toNat_inj.mp hkc; subst hkk
    have hb := byte_of_readU64_eq s _ _ hchunk3 6 (by decide)
    simpa only [show ∀ x : UInt64, x + 24 + 6 = x + 30 from fun x => UInt64.add_assoc x 24 6] using hb
  · have hkk : k = 31 := UInt64.toNat_inj.mp hkc; subst hkk
    have hb := byte_of_readU64_eq s _ _ hchunk3 7 (by decide)
    simpa only [show ∀ x : UInt64, x + 24 + 7 = x + 31 from fun x => UInt64.add_assoc x 24 7] using hb

