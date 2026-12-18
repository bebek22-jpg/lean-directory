import LeanBunker.Action

private theorem bind_ok {α β : Type} {m : LeanSVM.SolanaM α} {f : α → LeanSVM.SolanaM β} {s s' : LeanSVM.SvmState} {b : β}
    (h : (m >>= f) s = .ok b s') : ∃ a s₁, m s = .ok a s₁ ∧ f a s₁ = .ok b s' := by
  cases hm : m s with
  | ok a s₁ =>
    refine ⟨a, s₁, rfl, ?_⟩
    simpa only [Bind.bind, LeanSVM.SolanaM.bind, hm] using h
  | err c s₁ =>
    simp only [Bind.bind, LeanSVM.SolanaM.bind, hm] at h
    cases h

private theorem require_ok {c : Bool} {e : UInt64} {s s' : LeanSVM.SvmState}
    (h : LeanSVM.SolanaM.require c e s = .ok () s') : c = true ∧ s = s' := by
  by_cases hc : c = true
  · simp [LeanSVM.SolanaM.require, LeanSVM.SolanaM.pure, hc] at h
    exact ⟨hc, h⟩
  · have : c = false := by cases c <;> simp_all
    simp [LeanSVM.SolanaM.require, LeanSVM.SolanaM.fail, this] at h

private theorem pure_ok {α : Type} {a b : α} {s s' : LeanSVM.SvmState}
    (h : (pure a : LeanSVM.SolanaM α) s = .ok b s') : a = b ∧ s = s' := by
  cases h
  exact ⟨rfl, rfl⟩

private theorem loadU8_ok {p off : UInt64} {s s' : LeanSVM.SvmState} {v : UInt8}
    (h : LeanSVM.loadU8 p off s = .ok v s') : v = s.readU8 (p + off) ∧ s = s' := by
  have he : LeanSVM.loadU8 p off s = .ok (s.readU8 (p + off)) s := rfl
  rw [he] at h
  cases h
  exact ⟨rfl, rfl⟩

private theorem loadU64_state {p off : UInt64} {s s' : LeanSVM.SvmState} {v : UInt64}
    (h : LeanSVM.loadU64 p off s = .ok v s') : s = s' := by
  have he : LeanSVM.loadU64 p off s = .ok (s.readU64 (p + off)) s := rfl
  rw [he] at h
  cases h
  rfl

private theorem takeOpt_spec {p len off size : UInt64} {s s' : LeanSVM.SvmState}
    {r : Bool × UInt64 × UInt64}
    (h : LeanBunker.Action.takeOpt p len off size s = .ok r s') :
    s = s' ∧ ((r.1 = false ∧ s.readU8 (p + off) = 0 ∧ r.2.2 = off + 1) ∨
      (r.1 = true ∧ s.readU8 (p + off) = 1 ∧ r.2.2 = off + 1 + size)) := by
  unfold LeanBunker.Action.takeOpt at h
  obtain ⟨⟨⟩, s₁, h1, h2⟩ := bind_ok h
  obtain ⟨-, rfl⟩ := require_ok h1
  obtain ⟨flag, s₂, h3, h4⟩ := bind_ok h2
  obtain ⟨rfl, rfl⟩ := loadU8_ok h3
  by_cases hf : s.readU8 (p + off) = 0
  · simp [hf] at h4
    obtain ⟨rfl, rfl⟩ := h4
    exact ⟨rfl, Or.inl ⟨rfl, hf, rfl⟩⟩
  · have hne : (s.readU8 (p + off) == 0) = false := by simp [hf]
    simp [hne] at h4
    obtain ⟨⟨⟩, s₃, h5, h6⟩ := bind_ok h4
    obtain ⟨hcond, rfl⟩ := require_ok h5
    have hflag1 : s.readU8 (p + off) = 1 := by
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      exact hcond.1
    obtain ⟨rfl, rfl⟩ := pure_ok h6
    exact ⟨rfl, Or.inr ⟨rfl, hflag1, rfl⟩⟩

open LeanSVM in
theorem LeanBunker.Action.decode_ok_exact_layout (p len : UInt64) (s s' : SvmState)
    (a : LeanBunker.ActionView) (h : LeanBunker.Action.decode p len s = .ok a s') :
    (a.tag = 0 ∧ len = 73) ∨ (a.tag = 1 ∧ len = 65) ∨
    (a.tag = 2 ∧
      s.readU8 (p + 33) = (if a.hasUnixTs then 1 else 0) ∧
      s.readU8 (p + 34 + (if a.hasUnixTs then 8 else 0)) = (if a.hasEpoch then 1 else 0) ∧
      s.readU8 (p + 35 + (if a.hasUnixTs then 8 else 0) + (if a.hasEpoch then 8 else 0)) =
        (if a.hasCustodian then 1 else 0) ∧
      len = 36 + (if a.hasUnixTs then 8 else 0) + (if a.hasEpoch then 8 else 0) +
        (if a.hasCustodian then 32 else 0)) ∨
    (a.tag = 3 ∧ len = 899) ∨ (a.tag = 4 ∧ len = 2) := by
  unfold LeanBunker.Action.decode at h
  obtain ⟨⟨⟩, s₁, h1, h2⟩ := bind_ok h
  obtain ⟨-, rfl⟩ := require_ok h1
  obtain ⟨tag, s₂, h3, h4⟩ := bind_ok h2
  obtain ⟨-, rfl⟩ := loadU8_ok h3
  by_cases ht0 : tag = 0
  · rw [if_pos (by simp [ht0])] at h4
    obtain ⟨⟨⟩, s₃, h5, h6⟩ := bind_ok h4
    obtain ⟨hlen, rfl⟩ := require_ok h5
    obtain ⟨lamports, s₄, h7, h8⟩ := bind_ok h6
    have : s = s₄ := loadU64_state h7
    subst this
    obtain ⟨rfl, rfl⟩ := pure_ok h8
    exact Or.inl ⟨by simp [ht0], by simpa using hlen⟩
  · rw [if_neg (by simp [ht0])] at h4
    by_cases ht1 : tag = 1
    · rw [if_pos (by simp [ht1])] at h4
      obtain ⟨⟨⟩, s₃, h5, h6⟩ := bind_ok h4
      obtain ⟨hlen, rfl⟩ := require_ok h5
      obtain ⟨rfl, rfl⟩ := pure_ok h6
      exact Or.inr (Or.inl ⟨by simp [ht1], by simpa using hlen⟩)
    · rw [if_neg (by simp [ht1])] at h4
      by_cases ht2 : tag = 2
      · rw [if_pos (by simp [ht2])] at h4
        obtain ⟨x, s₃, hx, hrest⟩ := bind_ok h4
        obtain ⟨rfl, hxspec⟩ := takeOpt_spec hx
        obtain ⟨y, s₄, hy, hrest⟩ := bind_ok hrest
        obtain ⟨rfl, hyspec⟩ := takeOpt_spec hy
        obtain ⟨z, s₅, hz, hrest⟩ := bind_ok hrest
        obtain ⟨rfl, hzspec⟩ := takeOpt_spec hz
        obtain ⟨⟨⟩, s₆, hreq, hrest⟩ := bind_ok hrest
        obtain ⟨hlen, rfl⟩ := require_ok hreq
        cases hx1 : x.1 <;> cases hy1 : y.1 <;> cases hz1 : z.1 <;>
          simp only [hx1, hy1, hz1, Bool.false_eq_true, eq_self_iff_true, if_true, if_false] at hrest <;>
          (try dsimp only [] at hrest) <;>
          obtain ⟨unixTs, s₇, h7, hrest⟩ := bind_ok hrest <;>
          have hs7 : s = s₇ := (by first | exact loadU64_state h7 | exact (pure_ok h7).2) <;>
          subst hs7 <;>
          obtain ⟨epoch, s₈, h8, hrest⟩ := bind_ok hrest <;>
          have hs8 : s = s₈ := (by first | exact loadU64_state h8 | exact (pure_ok h8).2) <;>
          subst hs8 <;>
          obtain ⟨rfl, rfl⟩ := pure_ok hrest
        all_goals clear h h1 h3 hx hy hz hreq h7 h8
        all_goals refine Or.inr (Or.inr (Or.inl ⟨by simp [ht2], ?_, ?_, ?_, ?_⟩))
        all_goals solve
          | (rcases hxspec with ⟨hx1', hxflag, -⟩ | ⟨hx1', hxflag, -⟩ <;>
              simp [hx1] at hx1' <;> simp [hx1, hxflag])
          | (rcases hxspec with ⟨hx1', -, hxoff⟩ | ⟨hx1', -, hxoff⟩ <;>
              rcases hyspec with ⟨hy1', hyflag, -⟩ | ⟨hy1', hyflag, -⟩ <;>
              simp [hx1] at hx1' <;> simp [hy1] at hy1' <;>
              simp [hx1, hy1, hxoff, UInt64.add_assoc] at hyflag ⊢ <;> exact hyflag)
          | (rcases hxspec with ⟨hx1', -, hxoff⟩ | ⟨hx1', -, hxoff⟩ <;>
              rcases hyspec with ⟨hy1', -, hyoff⟩ | ⟨hy1', -, hyoff⟩ <;>
              rcases hzspec with ⟨hz1', hzflag, -⟩ | ⟨hz1', hzflag, -⟩ <;>
              simp [hx1] at hx1' <;> simp [hy1] at hy1' <;> simp [hz1] at hz1' <;>
              simp [hx1, hy1, hz1, hxoff, hyoff, UInt64.add_assoc] at hzflag ⊢ <;>
              exact hzflag)
          | (have hlen' : z.2.2 = len := by simpa using hlen
             rcases hxspec with ⟨hx1', -, hxoff⟩ | ⟨hx1', -, hxoff⟩ <;>
              rcases hyspec with ⟨hy1', -, hyoff⟩ | ⟨hy1', -, hyoff⟩ <;>
              rcases hzspec with ⟨hz1', -, hzoff⟩ | ⟨hz1', -, hzoff⟩ <;>
              simp [hx1] at hx1' <;> simp [hy1] at hy1' <;> simp [hz1] at hz1' <;>
              simp [hx1, hy1, hz1, hxoff, hyoff, hzoff] at hlen' ⊢ <;>
              exact hlen'.symm)
      · rw [if_neg (by simp [ht2])] at h4
        by_cases ht3 : tag = 3
        · rw [if_pos (by simp [ht3])] at h4
          obtain ⟨⟨⟩, s₃, h5, h6⟩ := bind_ok h4
          obtain ⟨hlen, rfl⟩ := require_ok h5
          obtain ⟨index, s₄, h7, h8⟩ := bind_ok h6
          obtain ⟨-, rfl⟩ := loadU8_ok h7
          obtain ⟨rfl, rfl⟩ := pure_ok h8
          refine Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [ht3], ?_⟩)))
          simpa [LeanBunker.Action.REPLACE_KEY_LEN, LeanBunker.RAW_PUBKEY_LEN] using hlen
        · rw [if_neg (by simp [ht3])] at h4
          by_cases ht4 : tag = 4
          · rw [if_pos (by simp [ht4])] at h4
            obtain ⟨⟨⟩, s₃, h5, h6⟩ := bind_ok h4
            obtain ⟨hlen, rfl⟩ := require_ok h5
            obtain ⟨threshold, s₄, h7, h8⟩ := bind_ok h6
            obtain ⟨-, rfl⟩ := loadU8_ok h7
            obtain ⟨rfl, rfl⟩ := pure_ok h8
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by simp [ht4], by simpa using hlen⟩)))
          · rw [if_neg (by simp [ht4])] at h4
            simp [LeanSVM.SolanaM.fail] at h4
