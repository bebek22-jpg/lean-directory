import LeanGuard

open LeanGuard

private theorem bind_some {α β} {x : Option α} {f : α → Option β} {b : β}
    (h : x >>= f = some b) : ∃ a, x = some a ∧ f a = some b :=
  Option.bind_eq_some_iff.mp h

private theorem takeN_spec {w : Nat} {bs k r : Bytes} (h : takeN w bs = some (k, r)) :
    k.length = w ∧ k ++ r = bs := by
  unfold takeN at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    constructor
    · simp [List.length_take]; omega
    · exact List.take_append_drop _ _
  · simp at h

private theorem decLE_lt (k : Bytes) : decLE k < 256 ^ k.length := by
  induction k with
  | nil => simp [decLE]
  | cons b bs ih =>
    have hb : b.toNat < 256 := b.toNat_lt
    simp only [decLE, List.length_cons, Nat.pow_succ]
    omega

private theorem encLE_decLE (k : Bytes) : encLE k.length (decLE k) = k := by
  induction k with
  | nil => rfl
  | cons b bs ih =>
    have hb : b.toNat < 256 := b.toNat_lt
    have h1 : (b.toNat + 256 * decLE bs) % 256 = b.toNat := by omega
    have h2 : (b.toNat + 256 * decLE bs) / 256 = decLE bs := by omega
    simp only [List.length_cons, decLE, encLE, h1, h2, ih]
    simp

private theorem readLE_spec {w : Nat} {bs : Bytes} {n : Nat} {r : Bytes}
    (h : readLE w bs = some (n, r)) : n < 256 ^ w ∧ encLE w n ++ r = bs := by
  unfold readLE at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨⟨k, r'⟩, hk, h2⟩ := h
  simp only [Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  obtain ⟨hlen, happ⟩ := takeN_spec hk
  constructor
  · rw [← hlen]; exact decLE_lt k
  · rw [← hlen, encLE_decLE]; exact happ

private theorem done_spec {a op : Op} {r : Bytes} (h : done a r = some op) :
    a = op ∧ r = [] := by
  unfold done at h
  split at h
  · simp only [Option.some.injEq] at h; exact ⟨h, ‹_›⟩
  · simp at h

private theorem doneEsc_spec {a e : EscOp} {r : Bytes} (h : done a r = some e) :
    a = e ∧ r = [] := by
  unfold done at h
  split at h
  · simp only [Option.some.injEq] at h; exact ⟨h, ‹_›⟩
  · simp at h

private theorem decodeOptKey_spec {r r' : Bytes} {k : Option Pubkey}
    (h : decodeOptKey r = some (k, r')) :
    (∀ key, k = some key → key.length = 32) ∧
    (match k with | none => [0] | some key => (1 : UInt8) :: key) ++ r' = r := by
  fun_cases decodeOptKey r
  · simp only [decodeOptKey, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun key hk => by simp at hk, rfl⟩
  · simp only [decodeOptKey, Option.map_eq_some_iff] at h
    obtain ⟨⟨key, r''⟩, hk, h2⟩ := h
    simp only [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    obtain ⟨hlen, happ⟩ := takeN_spec hk
    refine ⟨fun key' hk' => ?_, ?_⟩
    · simp only [Option.some.injEq] at hk'; subst hk'; exact hlen
    · show ((1 : UInt8) :: key) ++ r'' = (1 : UInt8) :: _
      simp only [List.cons_append]
      rw [happ]
  · unfold decodeOptKey at h; split at h <;> simp_all

open LeanGuard in
theorem LeanGuard.decodeOp_canonical (k : Kind) (d : Bytes) (op : Op)
    (h : decodeOp k d = some op) :
    op.kind = k ∧ op.WellFormed ∧ encodeOp op = d := by
  cases k with
  | system =>
    simp only [decodeOp] at h
    fun_cases decodeSystem d
    · simp only [decodeSystem] at h
      obtain ⟨⟨n, r'⟩, hr, hd⟩ := bind_some h
      obtain ⟨hn, henc⟩ := readLE_spec hr
      obtain ⟨rfl, rfl⟩ := done_spec hd
      simp only [List.append_nil] at henc
      refine ⟨rfl, ?_, ?_⟩
      · show n < 2 ^ 64; omega
      · show [2, 0, 0, 0] ++ encLE 8 n = 2 :: 0 :: 0 :: 0 :: _
        simp only [List.cons_append, List.nil_append, henc]
    · unfold decodeSystem at h; split at h <;> simp_all
  | token =>
    simp only [decodeOp] at h
    fun_cases decodeToken d
    · simp only [decodeToken] at h
      obtain ⟨⟨a, r'⟩, hr, hd⟩ := bind_some h
      obtain ⟨ha, henc⟩ := readLE_spec hr
      obtain ⟨rfl, rfl⟩ := done_spec hd
      simp only [List.append_nil] at henc
      refine ⟨rfl, ?_, ?_⟩
      · show a < 2 ^ 64; omega
      · show (3 : UInt8) :: encLE 8 a = 3 :: _; rw [henc]
    · simp only [decodeToken] at h
      obtain ⟨⟨a, r1⟩, hr1, h2⟩ := bind_some h
      obtain ⟨⟨dec, r'⟩, hr2, hd⟩ := bind_some h2
      obtain ⟨ha, henc1⟩ := readLE_spec hr1
      obtain ⟨hdec, henc2⟩ := readLE_spec hr2
      obtain ⟨rfl, rfl⟩ := done_spec hd
      simp only [List.append_nil] at henc2
      refine ⟨rfl, ⟨by omega, by omega⟩, ?_⟩
      show (12 : UInt8) :: (encLE 8 a ++ encLE 1 dec) = 12 :: _
      congr 1; rw [← henc1, henc2]
    · simp only [decodeToken] at h
      obtain ⟨⟨a, r'⟩, hr, hd⟩ := bind_some h
      obtain ⟨ha, henc⟩ := readLE_spec hr
      obtain ⟨rfl, rfl⟩ := done_spec hd
      simp only [List.append_nil] at henc
      refine ⟨rfl, ?_, ?_⟩
      · show a < 2 ^ 64; omega
      · show (4 : UInt8) :: encLE 8 a = 4 :: _; rw [henc]
    · simp only [decodeToken] at h
      obtain ⟨⟨a, r1⟩, hr1, h2⟩ := bind_some h
      obtain ⟨⟨dec, r'⟩, hr2, hd⟩ := bind_some h2
      obtain ⟨ha, henc1⟩ := readLE_spec hr1
      obtain ⟨hdec, henc2⟩ := readLE_spec hr2
      obtain ⟨rfl, rfl⟩ := done_spec hd
      simp only [List.append_nil] at henc2
      refine ⟨rfl, ⟨by omega, by omega⟩, ?_⟩
      show (13 : UInt8) :: (encLE 8 a ++ encLE 1 dec) = 13 :: _
      congr 1; rw [← henc1, henc2]
    · simp only [decodeToken] at h
      obtain ⟨⟨t, r1⟩, hr1, h2⟩ := bind_some h
      obtain ⟨⟨key, r'⟩, hr2, hd⟩ := bind_some h2
      obtain ⟨ht, henc1⟩ := readLE_spec hr1
      obtain ⟨hkey, happ⟩ := decodeOptKey_spec hr2
      obtain ⟨rfl, rfl⟩ := done_spec hd
      simp only [List.append_nil] at happ
      refine ⟨rfl, ⟨by omega, hkey⟩, ?_⟩
      cases key with
      | none =>
        show (6 : UInt8) :: (encLE 1 t ++ [0]) = 6 :: _
        congr 1; rw [← henc1]; congr 1
      | some key =>
        show (6 : UInt8) :: (encLE 1 t ++ (1 : UInt8) :: key) = 6 :: _
        congr 1; rw [← henc1]; congr 1
    · simp only [decodeToken] at h
      obtain ⟨rfl, rfl⟩ := done_spec h
      exact ⟨rfl, trivial, rfl⟩
    · simp only [decodeToken] at h
      obtain ⟨⟨a, r'⟩, hr, hd⟩ := bind_some h
      obtain ⟨ha, henc⟩ := readLE_spec hr
      obtain ⟨rfl, rfl⟩ := done_spec hd
      simp only [List.append_nil] at henc
      refine ⟨rfl, ?_, ?_⟩
      · show a < 2 ^ 64; omega
      · show (8 : UInt8) :: encLE 8 a = 8 :: _; rw [henc]
    · simp only [decodeToken] at h
      obtain ⟨⟨a, r1⟩, hr1, h2⟩ := bind_some h
      obtain ⟨⟨dec, r'⟩, hr2, hd⟩ := bind_some h2
      obtain ⟨ha, henc1⟩ := readLE_spec hr1
      obtain ⟨hdec, henc2⟩ := readLE_spec hr2
      obtain ⟨rfl, rfl⟩ := done_spec hd
      simp only [List.append_nil] at henc2
      refine ⟨rfl, ⟨by omega, by omega⟩, ?_⟩
      show (15 : UInt8) :: (encLE 8 a ++ encLE 1 dec) = 15 :: _
      congr 1; rw [← henc1, henc2]
    · unfold decodeToken at h; split at h <;> simp_all
  | computeBudget =>
    simp only [decodeOp] at h
    fun_cases decodeComputeBudget d
    · simp only [decodeComputeBudget] at h
      obtain ⟨⟨u, r'⟩, hr, hd⟩ := bind_some h
      obtain ⟨hu, henc⟩ := readLE_spec hr
      obtain ⟨rfl, rfl⟩ := done_spec hd
      simp only [List.append_nil] at henc
      refine ⟨rfl, ?_, ?_⟩
      · show u < 2 ^ 32; omega
      · show (2 : UInt8) :: encLE 4 u = 2 :: _; rw [henc]
    · simp only [decodeComputeBudget] at h
      obtain ⟨⟨p, r'⟩, hr, hd⟩ := bind_some h
      obtain ⟨hp, henc⟩ := readLE_spec hr
      obtain ⟨rfl, rfl⟩ := done_spec hd
      simp only [List.append_nil] at henc
      refine ⟨rfl, ?_, ?_⟩
      · show p < 2 ^ 64; omega
      · show (3 : UInt8) :: encLE 8 p = 3 :: _; rw [henc]
    · unfold decodeComputeBudget at h; split at h <;> simp_all
  | escrow =>
    simp only [decodeOp, Option.map_eq_some_iff] at h
    obtain ⟨e, he, rfl⟩ := h
    fun_cases decodeEsc d
    · simp only [decodeEsc] at he
      obtain ⟨⟨a, r'⟩, hr, hd⟩ := bind_some he
      obtain ⟨hlen, happ⟩ := takeN_spec hr
      obtain ⟨rfl, rfl⟩ := doneEsc_spec hd
      simp only [List.append_nil] at happ
      refine ⟨rfl, hlen, ?_⟩
      show (0 : UInt8) :: a = 0 :: _; rw [happ]
    · simp only [decodeEsc] at he
      obtain ⟨⟨a, r'⟩, hr, hd⟩ := bind_some he
      obtain ⟨hlen, happ⟩ := takeN_spec hr
      obtain ⟨rfl, rfl⟩ := doneEsc_spec hd
      simp only [List.append_nil] at happ
      refine ⟨rfl, hlen, ?_⟩
      show (1 : UInt8) :: a = 1 :: _; rw [happ]
    · simp only [decodeEsc] at he
      obtain ⟨⟨ph, r1⟩, hr1, h2⟩ := bind_some he
      obtain ⟨⟨pay, r2⟩, hr2, h3⟩ := bind_some h2
      obtain ⟨⟨salt, r3⟩, hr3, h4⟩ := bind_some h3
      obtain ⟨⟨n, r4⟩, hr4, h5⟩ := bind_some h4
      obtain ⟨⟨pr, r5⟩, hr5, h6⟩ := bind_some h5
      obtain ⟨⟨pv, r'⟩, hr6, hd⟩ := bind_some h6
      obtain ⟨hph, happ1⟩ := takeN_spec hr1
      obtain ⟨hpay, happ2⟩ := takeN_spec hr2
      obtain ⟨hsalt, happ3⟩ := takeN_spec hr3
      obtain ⟨hn, henc⟩ := readLE_spec hr4
      obtain ⟨hpr, happ4⟩ := takeN_spec hr5
      obtain ⟨hpv, happ5⟩ := takeN_spec hr6
      obtain ⟨rfl, rfl⟩ := doneEsc_spec hd
      have happ2' : pay ++ r2 = r1 := happ2
      have happ3' : salt ++ r3 = r2 := happ3
      have henc' : encLE 4 n ++ r4 = r3 := henc
      have hpr' : pr.length = n := hpr
      have happ4' : pr ++ r5 = r4 := happ4
      have happ5' : pv ++ [] = r5 := happ5
      simp only [List.append_nil] at happ5'
      have hwf : pr.length < 2 ^ 32 := by omega
      refine ⟨rfl, ⟨hph, hpay, hsalt, hwf, hpv⟩, ?_⟩
      show (2 : UInt8) :: (ph ++ (pay ++ (salt ++ (encLE 4 pr.length ++ (pr ++ pv))))) = 2 :: _
      congr 1
      rw [← happ1]; congr 1
      rw [← happ2']; congr 1
      rw [← happ3']; congr 1
      rw [hpr', ← henc']; congr 1
      rw [← happ4']; congr 1
    · simp only [decodeEsc, Option.some.injEq] at he
      subst he
      exact ⟨rfl, trivial, rfl⟩
    · simp only [decodeEsc, Option.some.injEq] at he
      subst he
      exact ⟨rfl, trivial, rfl⟩
    · simp only [decodeEsc] at he
      obtain ⟨⟨a, r'⟩, hr, hd⟩ := bind_some he
      obtain ⟨hlen, happ⟩ := takeN_spec hr
      obtain ⟨rfl, rfl⟩ := doneEsc_spec hd
      simp only [List.append_nil] at happ
      refine ⟨rfl, hlen, ?_⟩
      show (5 : UInt8) :: a = 5 :: _; rw [happ]
    · unfold decodeEsc at he; split at he <;> simp_all
  | ata =>
    simp only [decodeOp] at h
    fun_cases decodeAta d
    · simp only [decodeAta, Option.some.injEq] at h
      subst h
      exact ⟨rfl, trivial, rfl⟩
    · unfold decodeAta at h; split at h <;> simp_all
  | memo =>
    simp only [decodeOp, Option.some.injEq] at h
    subst h
    exact ⟨rfl, trivial, rfl⟩
