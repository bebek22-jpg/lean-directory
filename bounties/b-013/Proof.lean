import FoundraSpendQuota

open LeanSVM LeanSVM.Verify

private def NZ {α : Type} (m : SolanaM α) : Prop :=
  ∀ s c s', m s = .err c s' → c ≠ 0

private theorem nz_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : NZ m) (hf : ∀ a, NZ (f a)) : NZ (m >>= f) := by
  intro s c s' h
  change SolanaM.bind m f s = .err c s' at h
  unfold SolanaM.bind at h
  cases hm_eq : m s with
  | err c' st =>
      rw [hm_eq] at h
      cases h
      exact hm s _ _ hm_eq
  | ok a s1 =>
      rw [hm_eq] at h
      exact hf a s1 c s' h

private theorem nz_pure {α : Type} (a : α) : NZ (Pure.pure a : SolanaM α) := by
  intro s c s' h; cases h

private theorem nz_solanaPure {α : Type} (a : α) : NZ (SolanaM.pure a) := by
  intro s c s' h; cases h

private theorem nz_fail {α : Type} {code : UInt64} (hc : code ≠ 0) :
    NZ (SolanaM.fail code : SolanaM α) := by
  intro s c s' h; cases h; exact hc

private theorem nz_require {cond : Bool} {code : UInt64} (hc : code ≠ 0) :
    NZ (SolanaM.require cond code) := by
  unfold SolanaM.require
  cases cond
  · exact nz_fail hc
  · exact nz_solanaPure ()

private theorem nz_rawLoadU8 (ptr : Ptr) : NZ (rawLoadU8 ptr) := by
  intro s c s' h; cases h

private theorem nz_rawLoadU64 (ptr : Ptr) : NZ (rawLoadU64 ptr) := by
  intro s c s' h; cases h

private theorem nz_rawStoreU64 (ptr v : UInt64) : NZ (rawStoreU64 ptr v) := by
  intro s c s' h; cases h

private theorem nz_loadU64 (ptr off : UInt64) : NZ (loadU64 ptr off) :=
  nz_rawLoadU64 _

private theorem nz_cond {α : Type} {b : Bool} {t e : SolanaM α}
    (ht : NZ t) (he : NZ e) : NZ (if b then t else e) := by
  cases b with
  | false => simpa using he
  | true => simpa using ht

private theorem nz_ite {α : Type} {c : Prop} [Decidable c] {t e : SolanaM α}
    (ht : NZ t) (he : NZ e) : NZ (if c then t else e) := by
  by_cases hc : c <;> simp [hc, ht, he]

private theorem nz_pubkeyEq (p1 p2 : Ptr) : NZ (pubkeyEq p1 p2) := by
  unfold pubkeyEq
  refine nz_bind (nz_rawLoadU64 _) fun _ => nz_bind (nz_rawLoadU64 _) fun _ =>
    nz_cond (nz_pure _) ?_
  refine nz_bind (nz_rawLoadU64 _) fun _ => nz_bind (nz_rawLoadU64 _) fun _ =>
    nz_cond (nz_pure _) ?_
  refine nz_bind (nz_rawLoadU64 _) fun _ => nz_bind (nz_rawLoadU64 _) fun _ =>
    nz_cond (nz_pure _) ?_
  refine nz_bind (nz_rawLoadU64 _) fun _ => nz_bind (nz_rawLoadU64 _) fun _ =>
    nz_pure _

private theorem nz_requireKeyEq (p1 p2 : Ptr) {err : UInt64} (herr : err ≠ 0) :
    NZ (requireKeyEq p1 p2 err) := by
  unfold requireKeyEq
  exact nz_bind (nz_pubkeyEq p1 p2) fun _ => nz_require herr

private theorem nz_requireSigner (acc : AccountView) : NZ (AccountView.requireSigner acc) := by
  unfold AccountView.requireSigner AccountView.isSigner
  refine nz_bind (nz_bind (nz_rawLoadU8 _) fun _ => nz_pure _) fun _ =>
    nz_require (by decide)

private theorem nz_requireWritable (acc : AccountView) :
    NZ (AccountView.requireWritable acc) := by
  unfold AccountView.requireWritable AccountView.isWritable
  refine nz_bind (nz_bind (nz_rawLoadU8 _) fun _ => nz_pure _) fun _ =>
    nz_require (by decide)

private theorem nz_requireNonDup (acc : AccountView) :
    NZ (AccountView.requireNonDup acc) := by
  unfold AccountView.requireNonDup
  exact nz_bind (nz_rawLoadU8 _) fun _ => nz_require (by decide)

private theorem nz_nextCursor (acc : AccountView) : NZ (AccountView.nextCursor acc) := by
  unfold AccountView.nextCursor
  refine nz_bind (nz_rawLoadU8 _) fun _ => nz_cond ?_ (nz_pure _)
  exact nz_bind (nz_rawLoadU64 _) fun _ => nz_pure _

private theorem nz_skipAccounts : ∀ (n : Nat) (cursor : Ptr) (rem : UInt64),
    rem.toNat = n → NZ (Input.skipAccounts cursor rem) := by
  intro n
  induction n with
  | zero =>
      intro cursor rem hrem
      have : rem = 0 := UInt64.toNat_inj.mp (by rw [hrem]; rfl)
      unfold Input.skipAccounts
      simp [this]
      exact nz_pure _
  | succ n ih =>
      intro cursor rem hrem
      unfold Input.skipAccounts
      by_cases h0 : rem = 0
      · simp [h0]; exact nz_pure _
      · simp only [h0, ↓reduceDIte]
        refine nz_bind (nz_nextCursor _) fun next => ih next (rem - 1) ?_
        have hpos : 0 < rem.toNat := by omega
        have hle : (1 : UInt64) ≤ rem := by
          rw [UInt64.le_iff_toNat_le]
          have h1 : (1 : UInt64).toNat = 1 := rfl
          omega
        have hsub := UInt64.toNat_sub_of_le rem 1 hle
        have h1 : (1 : UInt64).toNat = 1 := rfl
        omega

private theorem nz_parse2 (input : Ptr) : NZ (Input.parse2 input) := by
  unfold Input.parse2 Input.numAccounts
  refine nz_bind (nz_rawLoadU64 _) fun _ => nz_bind (nz_require (by decide)) fun _ =>
    nz_bind (nz_nextCursor _) fun _ => nz_bind (nz_nextCursor _) fun _ =>
    nz_bind (nz_skipAccounts _ _ _ rfl) fun _ => nz_bind (nz_rawLoadU64 _) fun _ =>
    nz_pure _

private theorem nz_pubkeyCopy (dst src : Ptr) : NZ (pubkeyCopy dst src) := by
  unfold pubkeyCopy
  refine nz_bind (nz_rawLoadU64 _) fun _ => nz_bind (nz_rawStoreU64 _ _) fun _ =>
    nz_bind (nz_rawLoadU64 _) fun _ => nz_bind (nz_rawStoreU64 _ _) fun _ =>
    nz_bind (nz_rawLoadU64 _) fun _ => nz_bind (nz_rawStoreU64 _ _) fun _ =>
    nz_bind (nz_rawLoadU64 _) fun _ => nz_rawStoreU64 _ _

private theorem nz_reserve (budget perRequest reserved expected sequence amount : UInt64) :
    NZ (Foundra.SpendQuota.reserve budget perRequest reserved expected sequence amount) := by
  unfold Foundra.SpendQuota.reserve
  refine nz_ite (nz_fail (by decide)) (nz_ite (nz_fail (by decide))
    (nz_ite (nz_fail (by decide)) (nz_ite (nz_fail (by decide)) (nz_solanaPure _))))

private theorem nz_initializeQuota (quota authority : AccountView) (budget perRequest : UInt64) :
    NZ (Foundra.SpendQuota.initializeQuota quota authority budget perRequest) := by
  unfold Foundra.SpendQuota.initializeQuota AccountView.readDataU64 AccountView.writeDataU64
  refine nz_bind (nz_requireSigner _) fun _ => nz_bind (nz_rawLoadU64 _) fun _ =>
    nz_bind (nz_require (by decide)) fun _ => nz_bind (nz_require (by decide)) fun _ =>
    nz_bind (nz_pubkeyCopy _ _) fun _ => nz_bind (nz_rawStoreU64 _ _) fun _ =>
    nz_bind (nz_rawStoreU64 _ _) fun _ => nz_bind (nz_rawStoreU64 _ _) fun _ =>
    nz_bind (nz_rawStoreU64 _ _) fun _ => nz_rawStoreU64 _ _

private theorem nz_reserveQuota (quota authority : AccountView) (sequence amount : UInt64) :
    NZ (Foundra.SpendQuota.reserveQuota quota authority sequence amount) := by
  unfold Foundra.SpendQuota.reserveQuota AccountView.readDataU64 AccountView.writeDataU64
  refine nz_bind (nz_rawLoadU64 _) fun _ => nz_bind (nz_require (by decide)) fun _ =>
    nz_bind (nz_requireKeyEq _ _ (by decide)) fun _ =>
    nz_bind (nz_rawLoadU64 _) fun _ => nz_bind (nz_rawLoadU64 _) fun _ =>
    nz_bind (nz_rawLoadU64 _) fun _ => nz_bind (nz_rawLoadU64 _) fun _ =>
    nz_bind (nz_reserve _ _ _ _ _ _) fun _ =>
    nz_bind (nz_rawStoreU64 _ _) fun _ => nz_rawStoreU64 _ _

private theorem nz_entrypoint (input : Ptr) : NZ (Foundra.SpendQuota.entrypoint input) := by
  unfold Foundra.SpendQuota.entrypoint Input.numAccounts AccountView.dataLen
  refine nz_bind (nz_rawLoadU64 _) fun _ => nz_bind (nz_require (by decide)) fun _ =>
    nz_bind (nz_parse2 _) fun _ =>
    nz_bind (nz_require (by decide)) fun _ =>
    nz_bind (nz_requireNonDup _) fun _ => nz_bind (nz_requireNonDup _) fun _ =>
    nz_bind (nz_requireWritable _) fun _ => nz_bind (nz_requireSigner _) fun _ =>
    nz_bind (nz_requireKeyEq _ _ (by decide)) fun _ =>
    nz_bind (nz_rawLoadU64 _) fun _ => nz_bind (nz_require (by decide)) fun _ =>
    nz_bind (nz_loadU64 _ _) fun _ => nz_bind (nz_loadU64 _ _) fun _ =>
    nz_bind (nz_loadU64 _ _) fun _ =>
    nz_cond (nz_initializeQuota _ _ _ _) (nz_cond (nz_reserveQuota _ _ _ _)
      (nz_fail (by decide)))

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_writes_only_quota_data (input : Ptr) (state result : SvmState)
    (fits : (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ 2 ^ 64)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result))
    (addr : UInt64)
    (outside : addr.toNat < (AccountView.dataPtr (Input.firstAccount input)).toNat ∨
      (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ addr.toNat) :
    result.readU8 addr = state.readU8 addr := by
  -- extract successful run
  have hok : Foundra.SpendQuota.entrypoint input state = .ok () result := by
    cases h : Foundra.SpendQuota.entrypoint input state with
    | ok u s' =>
        cases u
        unfold SolanaM.runEntry at accepted
        rw [h] at accepted
        cases accepted
        rfl
    | err c s' =>
        unfold SolanaM.runEntry at accepted
        rw [h] at accepted
        have hc : c = 0 := congrArg Prod.fst accepted
        exact absurd hc (nz_entrypoint input state c s' h)
  -- frame
  have pureW {α : Type} {m : SolanaM α} (h : PureM m) : WritesWithin (inSpan (AccountView.dataPtr (Input.firstAccount input)) 72) m :=
    WritesWithin.of_pureM_any _ h
  have writeW (off v : UInt64) (hoff : off.toNat + 8 ≤ 72) :
      WritesWithin (inSpan (AccountView.dataPtr (Input.firstAccount input)) 72) (AccountView.writeDataU64 (Input.firstAccount input) off v) := by
    have e1 : Input.firstAccount input + (ABI.accDataOffset + off) = AccountView.dataPtr (Input.firstAccount input) + off := by
      unfold AccountView.dataPtr
      rw [← UInt64.add_assoc]
    have e2 : (AccountView.dataPtr (Input.firstAccount input) + off).toNat = (AccountView.dataPtr (Input.firstAccount input)).toNat + off.toNat :=
      u64_add_toNat_noWrap (by omega)
    have h := WritesWithin.writeDataU64 (Input.firstAccount input) off v (by
      rw [e1, e2]; omega)
    refine WritesWithin.weaken (fun x hx => ?_) h
    unfold inSpan at hx ⊢
    rw [e1, e2] at hx
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h72 : (72 : UInt64).toNat = 72 := rfl
    constructor <;> omega
  have copyW (src : Ptr) :
      WritesWithin (inSpan (AccountView.dataPtr (Input.firstAccount input)) 72) (pubkeyCopy (AccountView.dataPtr (Input.firstAccount input) + Foundra.SpendQuota.authorityOffset) src) := by
    have e2 : (AccountView.dataPtr (Input.firstAccount input) + Foundra.SpendQuota.authorityOffset).toNat = (AccountView.dataPtr (Input.firstAccount input)).toNat + 8 :=
      u64_add_toNat_noWrap (by
        have : Foundra.SpendQuota.authorityOffset.toNat = 8 := rfl
        omega)
    have h := WritesWithin.pubkeyCopy (AccountView.dataPtr (Input.firstAccount input) + Foundra.SpendQuota.authorityOffset) src (by
      rw [e2]; omega)
    refine WritesWithin.weaken (fun x hx => ?_) h
    unfold inSpan at hx ⊢
    rw [e2] at hx
    have h32 : (32 : UInt64).toNat = 32 := rfl
    rw [h32] at hx
    have h72 : (72 : UInt64).toNat = 72 := rfl
    have he2 := e2
    constructor <;> omega
  have initW (authority : AccountView) (budget perRequest : UInt64) :
      WritesWithin (inSpan (AccountView.dataPtr (Input.firstAccount input)) 72) (Foundra.SpendQuota.initializeQuota
        (Input.firstAccount input) authority budget perRequest) := by
    unfold Foundra.SpendQuota.initializeQuota
    refine WritesWithin.bind (pureW (PureM.requireSigner _)) fun _ =>
      WritesWithin.bind (pureW (PureM.readDataU64 _ _)) fun _ =>
      WritesWithin.bind (pureW (PureM.require _ _)) fun _ =>
      WritesWithin.bind (pureW (PureM.require _ _)) fun _ =>
      WritesWithin.bind (copyW _) fun _ =>
      WritesWithin.bind (writeW _ _ (by decide)) fun _ =>
      WritesWithin.bind (writeW _ _ (by decide)) fun _ =>
      WritesWithin.bind (writeW _ _ (by decide)) fun _ =>
      WritesWithin.bind (writeW _ _ (by decide)) fun _ =>
      writeW _ _ (by decide)
  have reservePure (budget perRequest reserved expected sequence amount : UInt64) :
      PureM (Foundra.SpendQuota.reserve budget perRequest reserved expected sequence amount) := by
    unfold Foundra.SpendQuota.reserve
    refine PureM.ite _ (fun _ => PureM.fail _) fun _ =>
      PureM.ite _ (fun _ => PureM.fail _) fun _ =>
      PureM.ite _ (fun _ => PureM.fail _) fun _ =>
      PureM.ite _ (fun _ => PureM.fail _) fun _ => PureM.solanaPure _
  have reserveW (authority : AccountView) (sequence amount : UInt64) :
      WritesWithin (inSpan (AccountView.dataPtr (Input.firstAccount input)) 72) (Foundra.SpendQuota.reserveQuota
        (Input.firstAccount input) authority sequence amount) := by
    unfold Foundra.SpendQuota.reserveQuota
    refine WritesWithin.bind (pureW (PureM.readDataU64 _ _)) fun _ =>
      WritesWithin.bind (pureW (PureM.require _ _)) fun _ =>
      WritesWithin.bind (pureW (PureM.requireKeyEq _ _ (err := Err.incorrectProgramId))) fun _ =>
      WritesWithin.bind (pureW (PureM.readDataU64 _ _)) fun _ =>
      WritesWithin.bind (pureW (PureM.readDataU64 _ _)) fun _ =>
      WritesWithin.bind (pureW (PureM.readDataU64 _ _)) fun _ =>
      WritesWithin.bind (pureW (PureM.readDataU64 _ _)) fun _ =>
      WritesWithin.bind (pureW (reservePure _ _ _ _ _ _)) fun _ =>
      WritesWithin.bind (writeW _ _ (by decide)) fun _ =>
      writeW _ _ (by decide)
  have parse2_fst : ∀ (s : SvmState) (a : AccountView × AccountView × ByteSlice × Ptr)
      (s' : SvmState), Input.parse2 input s = .ok a s' → a.1 = Input.firstAccount input := by
    intro s a s' h
    unfold Input.parse2 at h
    simp only [bind_ok_iff] at h
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := h
    cases h
    rfl
  have bind_dep {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {P : α → Prop}
      (hm : WritesWithin (inSpan (AccountView.dataPtr (Input.firstAccount input)) 72) m) (hP : ∀ s a s', m s = .ok a s' → P a)
      (hf : ∀ a, P a → WritesWithin (inSpan (AccountView.dataPtr (Input.firstAccount input)) 72) (f a)) : WritesWithin (inSpan (AccountView.dataPtr (Input.firstAccount input)) 72) (m >>= f) := by
    intro s b s' hok x hx
    rcases (bind_ok_iff m f b s s').mp hok with ⟨a, s1, h1, h2⟩
    exact (hf a (hP s a s1 h1) s1 b s' h2 x hx).trans (hm s a s1 h1 x hx)
  have entryW : WritesWithin (inSpan (AccountView.dataPtr (Input.firstAccount input)) 72) (Foundra.SpendQuota.entrypoint input) := by
    unfold Foundra.SpendQuota.entrypoint
    refine WritesWithin.bind (pureW (PureM.numAccounts _)) fun _ =>
      WritesWithin.bind (pureW (PureM.require _ _)) fun _ =>
      bind_dep (pureW (PureM.parse2 _)) parse2_fst fun a ha => ?_
    obtain ⟨quota, authority, ix, programId⟩ := a
    simp only [] at ha
    subst ha
    refine WritesWithin.bind (pureW (PureM.require _ _)) fun _ =>
      WritesWithin.bind (pureW (PureM.requireNonDup _)) fun _ =>
      WritesWithin.bind (pureW (PureM.requireNonDup _)) fun _ =>
      WritesWithin.bind (pureW (PureM.requireWritable _)) fun _ =>
      WritesWithin.bind (pureW (PureM.requireSigner _)) fun _ =>
      WritesWithin.bind (pureW (PureM.requireKeyEq _ _ (err := Err.illegalOwner))) fun _ =>
      WritesWithin.bind (pureW (PureM.dataLen _)) fun _ =>
      WritesWithin.bind (pureW (PureM.require _ _)) fun _ =>
      WritesWithin.bind (pureW (PureM.loadU64 _ _)) fun _ =>
      WritesWithin.bind (pureW (PureM.loadU64 _ _)) fun _ =>
      WritesWithin.bind (pureW (PureM.loadU64 _ _)) fun _ =>
      WritesWithin.cond _ (fun _ => initW _ _ _)
        (fun _ => WritesWithin.cond _ (fun _ => reserveW _ _ _)
          (fun _ => pureW (PureM.fail _)))
  have haddr : ¬ inSpan (AccountView.dataPtr (Input.firstAccount input)) 72 addr := by
    unfold inSpan
    have h72 : (72 : UInt64).toNat = 72 := rfl
    rw [h72]
    omega
  exact WritesWithin.readU8_outside entryW hok haddr
