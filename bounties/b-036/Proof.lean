import AmmMath.TickMath

open AmmMath.TickMath

private def prodSel (a : Nat) : List (Nat × Nat) → Nat
  | [] => 1
  | (i, c) :: rest => (if a.testBit i then c else Q64) * prodSel a rest

private theorem factors_le' : ∀ p ∈ FACTORS, p.2 ≤ Q64 := by
  intro p hp
  simp only [FACTORS, List.mem_cons, List.not_mem_nil, or_false] at hp
  unfold Q64
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    (subst h; simp only; omega)

private theorem prodSel_le {a : Nat} {l : List (Nat × Nat)} (hl : ∀ p ∈ l, p.2 ≤ Q64) :
    prodSel a l ≤ Q64 ^ l.length := by
  induction l with
  | nil => simp [prodSel]
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hc : c ≤ Q64 := hl (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, q.2 ≤ Q64 := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    have hfac : (if a.testBit i then c else Q64) ≤ Q64 := by split <;> omega
    simp only [prodSel, List.length_cons, Nat.pow_succ]
    calc (if a.testBit i then c else Q64) * prodSel a rest
        ≤ Q64 * Q64 ^ rest.length := Nat.mul_le_mul hfac (ih hrest)
      _ = Q64 ^ rest.length * Q64 := Nat.mul_comm _ _

private theorem applyBits_append (a : Nat) (l₁ l₂ : List (Nat × Nat)) (r : Nat) :
    applyBits a (l₁ ++ l₂) r = applyBits a l₂ (applyBits a l₁ r) := by
  induction l₁ generalizing r with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    simp only [List.cons_append, applyBits]
    exact ih _

private theorem applyBits_upper (a : Nat) (l : List (Nat × Nat)) (r : Nat) :
    applyBits a l r * Q64 ^ l.length ≤ r * prodSel a l := by
  induction l generalizing r with
  | nil => simp [applyBits, prodSel]
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    simp only [applyBits, prodSel, List.length_cons, Nat.pow_succ]
    by_cases hb : a.testBit i = true
    · rw [ite_eq_left hb, ite_eq_left hb]
      calc applyBits a rest (mulShift r c) * (Q64 ^ rest.length * Q64)
          = (applyBits a rest (mulShift r c) * Q64 ^ rest.length) * Q64 := by ac_rfl
        _ ≤ (mulShift r c * prodSel a rest) * Q64 :=
            Nat.mul_le_mul_right Q64 (ih _)
        _ = (mulShift r c * Q64) * prodSel a rest := by ac_rfl
        _ ≤ (r * c) * prodSel a rest :=
            Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
        _ = r * (c * prodSel a rest) := by ac_rfl
    · have hb' : ¬ (a.testBit i = true) := hb
      rw [ite_eq_right hb', ite_eq_right hb']
      calc applyBits a rest r * (Q64 ^ rest.length * Q64)
          = (applyBits a rest r * Q64 ^ rest.length) * Q64 := by ac_rfl
        _ ≤ (r * prodSel a rest) * Q64 := Nat.mul_le_mul_right Q64 (ih _)
        _ = r * (Q64 * prodSel a rest) := by ac_rfl

private theorem applyBits_lower {a : Nat} {l : List (Nat × Nat)}
    (hl : ∀ p ∈ l, p.2 ≤ Q64) (r : Nat) :
    r * prodSel a l ≤ (applyBits a l r + l.length) * Q64 ^ l.length := by
  induction l generalizing r with
  | nil => simp [applyBits, prodSel]
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hc : c ≤ Q64 := hl (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, q.2 ≤ Q64 := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    have hQ : 0 < Q64 := by unfold Q64; omega
    simp only [applyBits, prodSel, List.length_cons, Nat.pow_succ]
    by_cases hb : a.testBit i = true
    · rw [ite_eq_left hb, ite_eq_left hb]
      have hstep : r * c ≤ Q64 * (mulShift r c + 1) := by
        unfold mulShift
        have h := Nat.div_add_mod (r * c) Q64
        have hmod : (r * c) % Q64 < Q64 := Nat.mod_lt _ hQ
        calc r * c = Q64 * (r * c / Q64) + (r * c) % Q64 := h.symm
          _ ≤ Q64 * (r * c / Q64) + Q64 := Nat.add_le_add_left (Nat.le_of_lt hmod) _
          _ = Q64 * (r * c / Q64 + 1) := by rw [Nat.left_distrib, Nat.mul_one]
      calc r * (c * prodSel a rest) = (r * c) * prodSel a rest := by ac_rfl
        _ ≤ (Q64 * (mulShift r c + 1)) * prodSel a rest :=
            Nat.mul_le_mul_right _ hstep
        _ = Q64 * (mulShift r c * prodSel a rest + prodSel a rest) := by
            rw [Nat.mul_assoc, Nat.add_mul, Nat.one_mul]
        _ ≤ Q64 * ((applyBits a rest (mulShift r c) + rest.length) * Q64 ^ rest.length
              + Q64 ^ rest.length) :=
            Nat.mul_le_mul_left Q64 (Nat.add_le_add (ih hrest _) (prodSel_le hrest))
        _ = (applyBits a rest (mulShift r c) + (rest.length + 1)) * (Q64 ^ rest.length * Q64) := by
            simp only [Nat.left_distrib, Nat.right_distrib]
            ac_rfl
    · have hb' : ¬ (a.testBit i = true) := hb
      rw [ite_eq_right hb', ite_eq_right hb']
      calc r * (Q64 * prodSel a rest) = Q64 * (r * prodSel a rest) := by ac_rfl
        _ ≤ Q64 * ((applyBits a rest r + rest.length) * Q64 ^ rest.length) :=
            Nat.mul_le_mul_left Q64 (ih hrest _)
        _ ≤ (applyBits a rest r + (rest.length + 1)) * (Q64 ^ rest.length * Q64) := by
            have h1 : Q64 * ((applyBits a rest r + rest.length) * Q64 ^ rest.length)
                = (applyBits a rest r + rest.length) * (Q64 ^ rest.length * Q64) := by ac_rfl
            rw [h1]
            apply Nat.mul_le_mul_right
            omega

private theorem applyAll_le_applyBits (a : Nat) (l : List (Nat × Nat))
    (hl : ∀ p ∈ l, p.2 ≤ Q64) (r r' : Nat) (h : r' ≤ r) :
    applyAll l r' ≤ applyBits a l r := by
  induction l generalizing r r' with
  | nil => exact h
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hc : c ≤ Q64 := hl (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, q.2 ≤ Q64 := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    have hQ : 0 < Q64 := by unfold Q64; omega
    simp only [applyAll, applyBits]
    apply ih hrest
    split
    · exact Nat.div_le_div_right (Nat.mul_le_mul_right c h)
    · refine Nat.le_trans ?_ h
      unfold mulShift
      apply Nat.div_le_of_le_mul
      rw [Nat.mul_comm Q64 r']
      exact Nat.mul_le_mul_left r' hc

private theorem ratio_ge (a : Nat) : 76162531 ≤ ratioAtAbsTick a := by
  have hinit : BIT0_FACTOR ≤ (if a.testBit 0 then BIT0_FACTOR else Q64) := by
    split
    · exact Nat.le_refl _
    · unfold BIT0_FACTOR Q64; omega
  have hall : applyAll FACTORS BIT0_FACTOR = 76162531 := rfl
  have := applyAll_le_applyBits a FACTORS factors_le' _ _ hinit
  unfold ratioAtAbsTick
  omega

private theorem prodSel_congr {a b : Nat} {l : List (Nat × Nat)}
    (h : ∀ p ∈ l, a.testBit p.1 = b.testBit p.1) : prodSel a l = prodSel b l := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hi : a.testBit i = b.testBit i := h (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, a.testBit q.1 = b.testBit q.1 :=
      fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp only [prodSel, hi, ih hrest]

private theorem suffix_strict {a b x y : Nat} {l : List (Nat × Nat)}
    (hl : ∀ p ∈ l, p.2 ≤ Q64) (hm : l.length ≤ 18)
    (hbits : ∀ p ∈ l, a.testBit p.1 = b.testBit p.1)
    (hgap : 21000 * y ≤ 20999 * x)
    (hFx : 76162531 ≤ applyBits a l x) :
    applyBits b l y < applyBits a l x := by
  rcases Nat.lt_or_ge (applyBits b l y) (applyBits a l x) with hle | hle
  · exact hle
  · exfalso
    have hQmpos : 1 ≤ Q64 ^ l.length := by
      exact Nat.one_le_pow l.length Q64 (by unfold Q64; omega)
    have hupper_y : applyBits b l y * Q64 ^ l.length ≤ y * prodSel a l := by
      have h := applyBits_upper b l y
      rw [← prodSel_congr hbits] at h
      exact h
    have hupper_x : applyBits a l x * Q64 ^ l.length ≤ x * prodSel a l := applyBits_upper a l x
    have hlower_x : x * prodSel a l ≤ (applyBits a l x + l.length) * Q64 ^ l.length := applyBits_lower hl x
    have hgapS : 21000 * (y * prodSel a l) ≤ 20999 * (x * prodSel a l) := by
      calc 21000 * (y * prodSel a l) = (21000 * y) * prodSel a l := by ac_rfl
        _ ≤ (20999 * x) * prodSel a l := Nat.mul_le_mul_right (prodSel a l) hgap
        _ = 20999 * (x * prodSel a l) := by ac_rfl
    have hFxQ : 76162531 * Q64 ^ l.length ≤ applyBits a l x * Q64 ^ l.length := Nat.mul_le_mul_right (Q64 ^ l.length) hFx
    have hleQ : applyBits a l x * Q64 ^ l.length ≤ applyBits b l y * Q64 ^ l.length := Nat.mul_le_mul_right (Q64 ^ l.length) hle
    have hmQ : l.length * Q64 ^ l.length ≤ 18 * Q64 ^ l.length := Nat.mul_le_mul_right (Q64 ^ l.length) hm
    have hexp : (applyBits a l x + l.length) * Q64 ^ l.length = applyBits a l x * Q64 ^ l.length + l.length * Q64 ^ l.length := Nat.add_mul _ _ _
    omega


private theorem mod_eq_of_bits {a k : Nat} (hlo : ∀ i < k, a.testBit i = true)
    (hk : a.testBit k = false) : a % 2 ^ (k + 1) = 2 ^ k - 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < k
  · simp [hi, hlo i hi, show i < k + 1 by omega]
  · by_cases hik : i = k
    · subst hik; simp [hk]
    · have h1 : ¬ i < k + 1 := by omega
      simp [h1, hi]

private theorem succ_bits {a k : Nat} (h : a % 2 ^ (k + 1) = 2 ^ k - 1) :
    (∀ i < k, (a + 1).testBit i = false) ∧ (a + 1).testBit k = true ∧
    ∀ i > k, a.testBit i = (a + 1).testBit i := by
  have hp : 0 < 2 ^ k := Nat.two_pow_pos k
  have hM : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  have hM1 : 1 < 2 ^ (k + 1) := by omega
  have hmod1 : (a + 1) % 2 ^ (k + 1) = 2 ^ k := by
    calc (a + 1) % 2 ^ (k + 1) = (a % 2 ^ (k + 1) + 1) % 2 ^ (k + 1) := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt hM1]
      _ = 2 ^ k := by
          rw [h]
          have : 2 ^ k - 1 + 1 = 2 ^ k := by omega
          rw [this]
          exact Nat.mod_eq_of_lt (by omega)
  have key : ∀ i < k + 1, (a + 1).testBit i = decide (k = i) := by
    intro i hi
    have h1 := Nat.testBit_mod_two_pow (a + 1) (k + 1) i
    rw [hmod1, Nat.testBit_two_pow] at h1
    simp [hi] at h1
    exact h1.symm
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rw [key i (by omega)]
    simp [show k ≠ i by omega]
  · rw [key k (by omega)]; simp
  · intro i hi
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hdiv : a / 2 ^ (k + 1) = (a + 1) / 2 ^ (k + 1) := by
      have hdecomp : a + 1 = 2 ^ k + 2 ^ (k + 1) * (a / 2 ^ (k + 1)) := by
        have hdm := Nat.div_add_mod a (2 ^ (k + 1))
        rw [h] at hdm
        generalize 2 ^ k = p at hdm hp ⊢
        omega
      rw [hdecomp, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt (show 2 ^ k < 2 ^ (k + 1) by omega), Nat.zero_add]
    obtain ⟨j, rfl⟩ : ∃ j, i = k + 1 + j := ⟨i - (k + 1), by omega⟩
    rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv]

private theorem exists_trailing_aux : ∀ n a : Nat, a < 2 ^ n →
    ∃ k ≤ n, (∀ i < k, a.testBit i = true) ∧ a.testBit k = false := by
  intro n
  induction n with
  | zero =>
    intro a ha
    simp at ha
    subst ha
    exact ⟨0, by omega, fun i hi => by omega, rfl⟩
  | succ n ih =>
    intro a ha
    by_cases hb : a.testBit 0 = false
    · exact ⟨0, by omega, fun i hi => by omega, hb⟩
    · have hb0 : a.testBit 0 = true := by
        cases hbi : a.testBit 0 with
        | false => exact absurd hbi hb
        | true => rfl
      have ha2 : a / 2 < 2 ^ n := by
        rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 2)]
        have hM : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
        omega
      obtain ⟨k, hk, hlo, hkf⟩ := ih (a / 2) ha2
      refine ⟨k + 1, by omega, ?_, ?_⟩
      · intro i hi
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · exact hb0
        · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          rw [Nat.testBit_succ]
          exact hlo j (by omega)
      · rw [Nat.testBit_succ]
        exact hkf

private theorem exists_trailing {a : Nat} (ha : a < 443636) :
    ∃ k ≤ 18, (∀ i < k, a.testBit i = true) ∧ a.testBit k = false := by
  have ha19 : a < 2 ^ 19 := by
    have : (2 : Nat) ^ 19 = 524288 := rfl
    omega
  obtain ⟨k, hk, hlo, hkf⟩ := exists_trailing_aux 19 a ha19
  rcases Nat.lt_or_ge k 19 with hlt | hge
  · exact ⟨k, by omega, hlo, hkf⟩
  · exfalso
    have hk19 : k = 19 := by omega
    subst hk19
    have hle : 524287 ≤ a := by
      apply Nat.le_of_testBit
      intro i hi
      by_cases hi19 : i < 19
      · exact hlo i hi19
      · have hfalse : (524287 : Nat).testBit i = false := by
          apply Nat.testBit_lt_two_pow
          have h2 : (2 : Nat) ^ i = 2 ^ 19 * 2 ^ (i - 19) := by
            rw [← Nat.pow_add]
            congr 1
            omega
          have h3 : (2 : Nat) ^ 19 = 524288 := rfl
          have h4 : 0 < (2 : Nat) ^ (i - 19) := Nat.two_pow_pos _
          omega
        rw [hfalse] at hi
        simp at hi
    omega

private theorem ratio_succ_lt {a : Nat} (ha : a < 443636) :
    ratioAtAbsTick (a + 1) < ratioAtAbsTick a := by
  obtain ⟨k, hk18, hlo, hkf⟩ := exists_trailing ha
  have hmod := mod_eq_of_bits hlo hkf
  obtain ⟨hlo', hk', habove⟩ := succ_bits hmod
  have hkcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 := by omega
  rcases hkcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hra : ratioAtAbsTick a = applyBits a FACTORS Q64 := by
      unfold ratioAtAbsTick
      simp only [hkf, Bool.false_eq_true, ite_false]
    have hrb : ratioAtAbsTick (a + 1) = applyBits (a + 1) FACTORS BIT0_FACTOR := by
      unfold ratioAtAbsTick
      simp only [hk', ite_true]
    rw [hra, hrb]
    apply suffix_strict factors_le' (by decide) ?_ (by decide) ?_
    · intro p hp
      exact habove p.1 ((by decide : ∀ p ∈ FACTORS, 0 < p.1) p hp)
    · rw [← hra]; exact ratio_ge a
  · have hb0 : a.testBit 0 = true := hlo 0 (by omega)
    have hb0' : (a + 1).testBit 0 = false := hlo' 0 (by omega)
    have hra : ratioAtAbsTick a = applyBits a [(2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] 18445821805675395072 := by
      unfold ratioAtAbsTick
      simp only [hb0, ite_true]
      rw [show FACTORS = [] ++ (1, 0xfff97272373d4000) :: [(2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] from rfl, applyBits_append]
      have hpre : applyBits a [] BIT0_FACTOR = 18445821805675395072 := by
        simp only [applyBits]
        rfl
      rw [hpre]
      simp [applyBits, hkf]
    have hrb : ratioAtAbsTick (a + 1) = applyBits (a + 1) [(2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] 18444899583751176192 := by
      unfold ratioAtAbsTick
      simp only [hb0', Bool.false_eq_true, ite_false]
      rw [show FACTORS = [] ++ (1, 0xfff97272373d4000) :: [(2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] from rfl, applyBits_append]
      have hpre : applyBits (a + 1) [] Q64 = Q64 := rfl
      rw [hpre]
      simp only [applyBits, hk', ite_true]
      rfl
    rw [hra, hrb]
    apply suffix_strict ?_ (by decide) ?_ (by decide) ?_
    · intro p hp
      exact factors_le' p ((by decide : [(2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] ⊆ FACTORS) hp)
    · intro p hp
      exact habove p.1 ((by decide : ∀ p ∈ [(2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)], 1 < p.1) p hp)
    · rw [← hra]; exact ratio_ge a
  · have hb0 : a.testBit 0 = true := hlo 0 (by omega)
    have hb0' : (a + 1).testBit 0 = false := hlo' 0 (by omega)
    have hra : ratioAtAbsTick a = applyBits a [(3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] 18443977407934601305 := by
      unfold ratioAtAbsTick
      simp only [hb0, ite_true]
      rw [show FACTORS = [(1, 0xfff97272373d4000)] ++ (2, 0xfff2e50f5f657000) :: [(3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] from rfl, applyBits_append]
      have hpre : applyBits a [(1, 0xfff97272373d4000)] BIT0_FACTOR = 18443977407934601305 := by
        simp only [applyBits, hlo 1 (by omega), ite_true]
        rfl
      rw [hpre]
      simp [applyBits, hkf]
    have hrb : ratioAtAbsTick (a + 1) = applyBits (a + 1) [(3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] 18443055278223355904 := by
      unfold ratioAtAbsTick
      simp only [hb0', Bool.false_eq_true, ite_false]
      rw [show FACTORS = [(1, 0xfff97272373d4000)] ++ (2, 0xfff2e50f5f657000) :: [(3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] from rfl, applyBits_append]
      have hpre : applyBits (a + 1) [(1, 0xfff97272373d4000)] Q64 = Q64 := by
        simp only [applyBits, hlo' 1 (by omega), Bool.false_eq_true, ite_false]
      rw [hpre]
      simp only [applyBits, hk', ite_true]
      rfl
    rw [hra, hrb]
    apply suffix_strict ?_ (by decide) ?_ (by decide) ?_
    · intro p hp
      exact factors_le' p ((by decide : [(3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] ⊆ FACTORS) hp)
    · intro p hp
      exact habove p.1 ((by decide : ∀ p ∈ [(3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)], 2 < p.1) p hp)
    · rw [← hra]; exact ratio_ge a
  · have hb0 : a.testBit 0 = true := hlo 0 (by omega)
    have hb0' : (a + 1).testBit 0 = false := hlo' 0 (by omega)
    have hra : ratioAtAbsTick a = applyBits a [(4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] 18440289165698571674 := by
      unfold ratioAtAbsTick
      simp only [hb0, ite_true]
      rw [show FACTORS = [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000)] ++ (3, 0xffe5caca7e10f000) :: [(4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] from rfl, applyBits_append]
      have hpre : applyBits a [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000)] BIT0_FACTOR = 18440289165698571674 := by
        simp only [applyBits, hlo 1 (by omega), hlo 2 (by omega), ite_true]
        rfl
      rw [hpre]
      simp [applyBits, hkf]
    have hrb : ratioAtAbsTick (a + 1) = applyBits (a + 1) [(4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] 18439367220385607680 := by
      unfold ratioAtAbsTick
      simp only [hb0', Bool.false_eq_true, ite_false]
      rw [show FACTORS = [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000)] ++ (3, 0xffe5caca7e10f000) :: [(4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] from rfl, applyBits_append]
      have hpre : applyBits (a + 1) [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000)] Q64 = Q64 := by
        simp only [applyBits, hlo' 1 (by omega), hlo' 2 (by omega), Bool.false_eq_true, ite_false]
      rw [hpre]
      simp only [applyBits, hk', ite_true]
      rfl
    rw [hra, hrb]
    apply suffix_strict ?_ (by decide) ?_ (by decide) ?_
    · intro p hp
      exact factors_le' p ((by decide : [(4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] ⊆ FACTORS) hp)
    · intro p hp
      exact habove p.1 ((by decide : ∀ p ∈ [(4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)], 3 < p.1) p hp)
    · rw [← hra]; exact ratio_ge a
  · have hb0 : a.testBit 0 = true := hlo 0 (by omega)
    have hb0' : (a + 1).testBit 0 = false := hlo' 0 (by omega)
    have hra : ratioAtAbsTick a = applyBits a [(5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] 18432914893692470403 := by
      unfold ratioAtAbsTick
      simp only [hb0, ite_true]
      rw [show FACTORS = [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000)] ++ (4, 0xffcb9843d60f7000) :: [(5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] from rfl, applyBits_append]
      have hpre : applyBits a [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000)] BIT0_FACTOR = 18432914893692470403 := by
        simp only [applyBits, hlo 1 (by omega), hlo 2 (by omega), hlo 3 (by omega), ite_true]
        rfl
      rw [hpre]
      simp [applyBits, hkf]
    have hrb : ratioAtAbsTick (a + 1) = applyBits (a + 1) [(5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] 18431993317065453568 := by
      unfold ratioAtAbsTick
      simp only [hb0', Bool.false_eq_true, ite_false]
      rw [show FACTORS = [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000)] ++ (4, 0xffcb9843d60f7000) :: [(5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] from rfl, applyBits_append]
      have hpre : applyBits (a + 1) [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000)] Q64 = Q64 := by
        simp only [applyBits, hlo' 1 (by omega), hlo' 2 (by omega), hlo' 3 (by omega), Bool.false_eq_true, ite_false]
      rw [hpre]
      simp only [applyBits, hk', ite_true]
      rfl
    rw [hra, hrb]
    apply suffix_strict ?_ (by decide) ?_ (by decide) ?_
    · intro p hp
      exact factors_le' p ((by decide : [(5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] ⊆ FACTORS) hp)
    · intro p hp
      exact habove p.1 ((by decide : ∀ p ∈ [(5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)], 4 < p.1) p hp)
    · rw [← hra]; exact ratio_ge a
  · have hb0 : a.testBit 0 = true := hlo 0 (by omega)
    have hb0' : (a + 1).testBit 0 = false := hlo' 0 (by omega)
    have hra : ratioAtAbsTick a = applyBits a [(6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] 18418175195415540256 := by
      unfold ratioAtAbsTick
      simp only [hb0, ite_true]
      rw [show FACTORS = [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000)] ++ (5, 0xff973b41fa98e800) :: [(6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] from rfl, applyBits_append]
      have hpre : applyBits a [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000)] BIT0_FACTOR = 18418175195415540256 := by
        simp only [applyBits, hlo 1 (by omega), hlo 2 (by omega), hlo 3 (by omega), hlo 4 (by omega), ite_true]
        rfl
      rw [hpre]
      simp [applyBits, hkf]
    have hrb : ratioAtAbsTick (a + 1) = applyBits (a + 1) [(6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] 18417254355718170624 := by
      unfold ratioAtAbsTick
      simp only [hb0', Bool.false_eq_true, ite_false]
      rw [show FACTORS = [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000)] ++ (5, 0xff973b41fa98e800) :: [(6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] from rfl, applyBits_append]
      have hpre : applyBits (a + 1) [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000)] Q64 = Q64 := by
        simp only [applyBits, hlo' 1 (by omega), hlo' 2 (by omega), hlo' 3 (by omega), hlo' 4 (by omega), Bool.false_eq_true, ite_false]
      rw [hpre]
      simp only [applyBits, hk', ite_true]
      rfl
    rw [hra, hrb]
    apply suffix_strict ?_ (by decide) ?_ (by decide) ?_
    · intro p hp
      exact factors_le' p ((by decide : [(6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] ⊆ FACTORS) hp)
    · intro p hp
      exact habove p.1 ((by decide : ∀ p ∈ [(6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)], 5 < p.1) p hp)
    · rw [← hra]; exact ratio_ge a
  · have hb0 : a.testBit 0 = true := hlo 0 (by omega)
    have hb0' : (a + 1).testBit 0 = false := hlo' 0 (by omega)
    have hra : ratioAtAbsTick a = applyBits a [(7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] 18388731148799056322 := by
      unfold ratioAtAbsTick
      simp only [hb0, ite_true]
      rw [show FACTORS = [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800)] ++ (6, 0xff2ea16466c9b000) :: [(7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] from rfl, applyBits_append]
      have hpre : applyBits a [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800)] BIT0_FACTOR = 18388731148799056322 := by
        simp only [applyBits, hlo 1 (by omega), hlo 2 (by omega), hlo 3 (by omega), hlo 4 (by omega), hlo 5 (by omega), ite_true]
        rfl
      rw [hpre]
      simp [applyBits, hkf]
    have hrb : ratioAtAbsTick (a + 1) = applyBits (a + 1) [(7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] 18387811781193609216 := by
      unfold ratioAtAbsTick
      simp only [hb0', Bool.false_eq_true, ite_false]
      rw [show FACTORS = [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800)] ++ (6, 0xff2ea16466c9b000) :: [(7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] from rfl, applyBits_append]
      have hpre : applyBits (a + 1) [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800)] Q64 = Q64 := by
        simp only [applyBits, hlo' 1 (by omega), hlo' 2 (by omega), hlo' 3 (by omega), hlo' 4 (by omega), hlo' 5 (by omega), Bool.false_eq_true, ite_false]
      rw [hpre]
      simp only [applyBits, hk', ite_true]
      rfl
    rw [hra, hrb]
    apply suffix_strict ?_ (by decide) ?_ (by decide) ?_
    · intro p hp
      exact factors_le' p ((by decide : [(7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] ⊆ FACTORS) hp)
    · intro p hp
      exact habove p.1 ((by decide : ∀ p ∈ [(7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)], 6 < p.1) p hp)
    · rw [← hra]; exact ratio_ge a
  · have hb0 : a.testBit 0 = true := hlo 0 (by omega)
    have hb0' : (a + 1).testBit 0 = false := hlo' 0 (by omega)
    have hra : ratioAtAbsTick a = applyBits a [(8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] 18329984191681429728 := by
      unfold ratioAtAbsTick
      simp only [hb0, ite_true]
      rw [show FACTORS = [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000)] ++ (7, 0xfe5dee046a9a3800) :: [(8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] from rfl, applyBits_append]
      have hpre : applyBits a [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000)] BIT0_FACTOR = 18329984191681429728 := by
        simp only [applyBits, hlo 1 (by omega), hlo 2 (by omega), hlo 3 (by omega), hlo 4 (by omega), hlo 5 (by omega), hlo 6 (by omega), ite_true]
        rfl
      rw [hpre]
      simp [applyBits, hkf]
    have hrb : ratioAtAbsTick (a + 1) = applyBits (a + 1) [(8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] 18329067761203558400 := by
      unfold ratioAtAbsTick
      simp only [hb0', Bool.false_eq_true, ite_false]
      rw [show FACTORS = [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000)] ++ (7, 0xfe5dee046a9a3800) :: [(8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] from rfl, applyBits_append]
      have hpre : applyBits (a + 1) [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000)] Q64 = Q64 := by
        simp only [applyBits, hlo' 1 (by omega), hlo' 2 (by omega), hlo' 3 (by omega), hlo' 4 (by omega), hlo' 5 (by omega), hlo' 6 (by omega), Bool.false_eq_true, ite_false]
      rw [hpre]
      simp only [applyBits, hk', ite_true]
      rfl
    rw [hra, hrb]
    apply suffix_strict ?_ (by decide) ?_ (by decide) ?_
    · intro p hp
      exact factors_le' p ((by decide : [(8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] ⊆ FACTORS) hp)
    · intro p hp
      exact habove p.1 ((by decide : ∀ p ∈ [(8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)], 7 < p.1) p hp)
    · rw [← hra]; exact ratio_ge a
  · have hb0 : a.testBit 0 = true := hlo 0 (by omega)
    have hb0' : (a + 1).testBit 0 = false := hlo' 0 (by omega)
    have hra : ratioAtAbsTick a = applyBits a [(9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] 18213052719148865012 := by
      unfold ratioAtAbsTick
      simp only [hb0, ite_true]
      rw [show FACTORS = [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800)] ++ (8, 0xfcbe86c7900bb000) :: [(9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] from rfl, applyBits_append]
      have hpre : applyBits a [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800)] BIT0_FACTOR = 18213052719148865012 := by
        simp only [applyBits, hlo 1 (by omega), hlo 2 (by omega), hlo 3 (by omega), hlo 4 (by omega), hlo 5 (by omega), hlo 6 (by omega), hlo 7 (by omega), ite_true]
        rfl
      rw [hpre]
      simp [applyBits, hkf]
    have hrb : ratioAtAbsTick (a + 1) = applyBits (a + 1) [(9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] 18212142134806163456 := by
      unfold ratioAtAbsTick
      simp only [hb0', Bool.false_eq_true, ite_false]
      rw [show FACTORS = [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800)] ++ (8, 0xfcbe86c7900bb000) :: [(9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] from rfl, applyBits_append]
      have hpre : applyBits (a + 1) [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800)] Q64 = Q64 := by
        simp only [applyBits, hlo' 1 (by omega), hlo' 2 (by omega), hlo' 3 (by omega), hlo' 4 (by omega), hlo' 5 (by omega), hlo' 6 (by omega), hlo' 7 (by omega), Bool.false_eq_true, ite_false]
      rw [hpre]
      simp only [applyBits, hk', ite_true]
      rfl
    rw [hra, hrb]
    apply suffix_strict ?_ (by decide) ?_ (by decide) ?_
    · intro p hp
      exact factors_le' p ((by decide : [(9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] ⊆ FACTORS) hp)
    · intro p hp
      exact habove p.1 ((by decide : ∀ p ∈ [(9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)], 8 < p.1) p hp)
    · rw [← hra]; exact ratio_ge a
  · have hb0 : a.testBit 0 = true := hlo 0 (by omega)
    have hb0' : (a + 1).testBit 0 = false := hlo' 0 (by omega)
    have hra : ratioAtAbsTick a = applyBits a [(10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] 17981422819357952666 := by
      unfold ratioAtAbsTick
      simp only [hb0, ite_true]
      rw [show FACTORS = [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000)] ++ (9, 0xf987a7253ac65800) :: [(10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] from rfl, applyBits_append]
      have hpre : applyBits a [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000)] BIT0_FACTOR = 17981422819357952666 := by
        simp only [applyBits, hlo 1 (by omega), hlo 2 (by omega), hlo 3 (by omega), hlo 4 (by omega), hlo 5 (by omega), hlo 6 (by omega), hlo 7 (by omega), hlo 8 (by omega), ite_true]
        rfl
      rw [hpre]
      simp [applyBits, hkf]
    have hrb : ratioAtAbsTick (a + 1) = applyBits (a + 1) [(10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] 17980523815641700352 := by
      unfold ratioAtAbsTick
      simp only [hb0', Bool.false_eq_true, ite_false]
      rw [show FACTORS = [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000)] ++ (9, 0xf987a7253ac65800) :: [(10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] from rfl, applyBits_append]
      have hpre : applyBits (a + 1) [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000)] Q64 = Q64 := by
        simp only [applyBits, hlo' 1 (by omega), hlo' 2 (by omega), hlo' 3 (by omega), hlo' 4 (by omega), hlo' 5 (by omega), hlo' 6 (by omega), hlo' 7 (by omega), hlo' 8 (by omega), Bool.false_eq_true, ite_false]
      rw [hpre]
      simp only [applyBits, hk', ite_true]
      rfl
    rw [hra, hrb]
    apply suffix_strict ?_ (by decide) ?_ (by decide) ?_
    · intro p hp
      exact factors_le' p ((by decide : [(10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] ⊆ FACTORS) hp)
    · intro p hp
      exact habove p.1 ((by decide : ∀ p ∈ [(10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)], 9 < p.1) p hp)
    · rw [← hra]; exact ratio_ge a
  · have hb0 : a.testBit 0 = true := hlo 0 (by omega)
    have hb0' : (a + 1).testBit 0 = false := hlo' 0 (by omega)
    have hra : ratioAtAbsTick a = applyBits a [(11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] 17526963021261866635 := by
      unfold ratioAtAbsTick
      simp only [hb0, ite_true]
      rw [show FACTORS = [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800)] ++ (10, 0xf3392b0822bb6000) :: [(11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] from rfl, applyBits_append]
      have hpre : applyBits a [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800)] BIT0_FACTOR = 17526963021261866635 := by
        simp only [applyBits, hlo 1 (by omega), hlo 2 (by omega), hlo 3 (by omega), hlo 4 (by omega), hlo 5 (by omega), hlo 6 (by omega), hlo 7 (by omega), hlo 8 (by omega), hlo 9 (by omega), ite_true]
        rfl
      rw [hpre]
      simp [applyBits, hkf]
    have hrb : ratioAtAbsTick (a + 1) = applyBits (a + 1) [(11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] 17526086738831433728 := by
      unfold ratioAtAbsTick
      simp only [hb0', Bool.false_eq_true, ite_false]
      rw [show FACTORS = [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800)] ++ (10, 0xf3392b0822bb6000) :: [(11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] from rfl, applyBits_append]
      have hpre : applyBits (a + 1) [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800)] Q64 = Q64 := by
        simp only [applyBits, hlo' 1 (by omega), hlo' 2 (by omega), hlo' 3 (by omega), hlo' 4 (by omega), hlo' 5 (by omega), hlo' 6 (by omega), hlo' 7 (by omega), hlo' 8 (by omega), hlo' 9 (by omega), Bool.false_eq_true, ite_false]
      rw [hpre]
      simp only [applyBits, hk', ite_true]
      rfl
    rw [hra, hrb]
    apply suffix_strict ?_ (by decide) ?_ (by decide) ?_
    · intro p hp
      exact factors_le' p ((by decide : [(11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] ⊆ FACTORS) hp)
    · intro p hp
      exact habove p.1 ((by decide : ∀ p ∈ [(11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)], 10 < p.1) p hp)
    · rw [← hra]; exact ratio_ge a
  · have hb0 : a.testBit 0 = true := hlo 0 (by omega)
    have hb0' : (a + 1).testBit 0 = false := hlo' 0 (by omega)
    have hra : ratioAtAbsTick a = applyBits a [(12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] 16652210978343902665 := by
      unfold ratioAtAbsTick
      simp only [hb0, ite_true]
      rw [show FACTORS = [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000)] ++ (11, 0xe7159475a2caf000) :: [(12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] from rfl, applyBits_append]
      have hpre : applyBits a [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000)] BIT0_FACTOR = 16652210978343902665 := by
        simp only [applyBits, hlo 1 (by omega), hlo 2 (by omega), hlo 3 (by omega), hlo 4 (by omega), hlo 5 (by omega), hlo 6 (by omega), hlo 7 (by omega), hlo 8 (by omega), hlo 9 (by omega), hlo 10 (by omega), ite_true]
        rfl
      rw [hpre]
      simp [applyBits, hkf]
    have hrb : ratioAtAbsTick (a + 1) = applyBits (a + 1) [(12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] 16651378430235570176 := by
      unfold ratioAtAbsTick
      simp only [hb0', Bool.false_eq_true, ite_false]
      rw [show FACTORS = [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000)] ++ (11, 0xe7159475a2caf000) :: [(12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] from rfl, applyBits_append]
      have hpre : applyBits (a + 1) [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000)] Q64 = Q64 := by
        simp only [applyBits, hlo' 1 (by omega), hlo' 2 (by omega), hlo' 3 (by omega), hlo' 4 (by omega), hlo' 5 (by omega), hlo' 6 (by omega), hlo' 7 (by omega), hlo' 8 (by omega), hlo' 9 (by omega), hlo' 10 (by omega), Bool.false_eq_true, ite_false]
      rw [hpre]
      simp only [applyBits, hk', ite_true]
      rfl
    rw [hra, hrb]
    apply suffix_strict ?_ (by decide) ?_ (by decide) ?_
    · intro p hp
      exact factors_le' p ((by decide : [(12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] ⊆ FACTORS) hp)
    · intro p hp
      exact habove p.1 ((by decide : ∀ p ∈ [(12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)], 11 < p.1) p hp)
    · rw [← hra]; exact ratio_ge a
  · have hb0 : a.testBit 0 = true := hlo 0 (by omega)
    have hb0' : (a + 1).testBit 0 = false := hlo' 0 (by omega)
    have hra : ratioAtAbsTick a = applyBits a [(13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] 15031501797420854576 := by
      unfold ratioAtAbsTick
      simp only [hb0, ite_true]
      rw [show FACTORS = [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000)] ++ (12, 0xd097f3bdfd2f2000) :: [(13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] from rfl, applyBits_append]
      have hpre : applyBits a [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000)] BIT0_FACTOR = 15031501797420854576 := by
        simp only [applyBits, hlo 1 (by omega), hlo 2 (by omega), hlo 3 (by omega), hlo 4 (by omega), hlo 5 (by omega), hlo 6 (by omega), hlo 7 (by omega), hlo 8 (by omega), hlo 9 (by omega), hlo 10 (by omega), hlo 11 (by omega), ite_true]
        rfl
      rw [hpre]
      simp [applyBits, hkf]
    have hrb : ratioAtAbsTick (a + 1) = applyBits (a + 1) [(13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] 15030750278694412288 := by
      unfold ratioAtAbsTick
      simp only [hb0', Bool.false_eq_true, ite_false]
      rw [show FACTORS = [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000)] ++ (12, 0xd097f3bdfd2f2000) :: [(13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] from rfl, applyBits_append]
      have hpre : applyBits (a + 1) [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000)] Q64 = Q64 := by
        simp only [applyBits, hlo' 1 (by omega), hlo' 2 (by omega), hlo' 3 (by omega), hlo' 4 (by omega), hlo' 5 (by omega), hlo' 6 (by omega), hlo' 7 (by omega), hlo' 8 (by omega), hlo' 9 (by omega), hlo' 10 (by omega), hlo' 11 (by omega), Bool.false_eq_true, ite_false]
      rw [hpre]
      simp only [applyBits, hk', ite_true]
      rfl
    rw [hra, hrb]
    apply suffix_strict ?_ (by decide) ?_ (by decide) ?_
    · intro p hp
      exact factors_le' p ((by decide : [(13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] ⊆ FACTORS) hp)
    · intro p hp
      exact habove p.1 ((by decide : ∀ p ∈ [(13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)], 12 < p.1) p hp)
    · rw [← hra]; exact ratio_ge a
  · have hb0 : a.testBit 0 = true := hlo 0 (by omega)
    have hb0' : (a + 1).testBit 0 = false := hlo' 0 (by omega)
    have hra : ratioAtAbsTick a = applyBits a [(14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] 12247947330324981103 := by
      unfold ratioAtAbsTick
      simp only [hb0, ite_true]
      rw [show FACTORS = [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000)] ++ (13, 0xa9f746462d9f8000) :: [(14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] from rfl, applyBits_append]
      have hpre : applyBits a [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000)] BIT0_FACTOR = 12247947330324981103 := by
        simp only [applyBits, hlo 1 (by omega), hlo 2 (by omega), hlo 3 (by omega), hlo 4 (by omega), hlo 5 (by omega), hlo 6 (by omega), hlo 7 (by omega), hlo 8 (by omega), hlo 9 (by omega), hlo 10 (by omega), hlo 11 (by omega), hlo 12 (by omega), ite_true]
        rfl
      rw [hpre]
      simp [applyBits, hkf]
    have hrb : ratioAtAbsTick (a + 1) = applyBits (a + 1) [(14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] 12247334978884435968 := by
      unfold ratioAtAbsTick
      simp only [hb0', Bool.false_eq_true, ite_false]
      rw [show FACTORS = [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000)] ++ (13, 0xa9f746462d9f8000) :: [(14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] from rfl, applyBits_append]
      have hpre : applyBits (a + 1) [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000)] Q64 = Q64 := by
        simp only [applyBits, hlo' 1 (by omega), hlo' 2 (by omega), hlo' 3 (by omega), hlo' 4 (by omega), hlo' 5 (by omega), hlo' 6 (by omega), hlo' 7 (by omega), hlo' 8 (by omega), hlo' 9 (by omega), hlo' 10 (by omega), hlo' 11 (by omega), hlo' 12 (by omega), Bool.false_eq_true, ite_false]
      rw [hpre]
      simp only [applyBits, hk', ite_true]
      rfl
    rw [hra, hrb]
    apply suffix_strict ?_ (by decide) ?_ (by decide) ?_
    · intro p hp
      exact factors_le' p ((by decide : [(14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] ⊆ FACTORS) hp)
    · intro p hp
      exact habove p.1 ((by decide : ∀ p ∈ [(14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)], 13 < p.1) p hp)
    · rw [← hra]; exact ratio_ge a
  · have hb0 : a.testBit 0 = true := hlo 0 (by omega)
    have hb0' : (a + 1).testBit 0 = false := hlo' 0 (by omega)
    have hra : ratioAtAbsTick a = applyBits a [(15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] 8131771826986601598 := by
      unfold ratioAtAbsTick
      simp only [hb0, ite_true]
      rw [show FACTORS = [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000)] ++ (14, 0x70d869a156f31c00) :: [(15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] from rfl, applyBits_append]
      have hpre : applyBits a [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000)] BIT0_FACTOR = 8131771826986601598 := by
        simp only [applyBits, hlo 1 (by omega), hlo 2 (by omega), hlo 3 (by omega), hlo 4 (by omega), hlo 5 (by omega), hlo 6 (by omega), hlo 7 (by omega), hlo 8 (by omega), hlo 9 (by omega), hlo 10 (by omega), hlo 11 (by omega), hlo 12 (by omega), hlo 13 (by omega), ite_true]
        rfl
      rw [hpre]
      simp [applyBits, hkf]
    have hrb : ratioAtAbsTick (a + 1) = applyBits (a + 1) [(15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] 8131365268886854656 := by
      unfold ratioAtAbsTick
      simp only [hb0', Bool.false_eq_true, ite_false]
      rw [show FACTORS = [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000)] ++ (14, 0x70d869a156f31c00) :: [(15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] from rfl, applyBits_append]
      have hpre : applyBits (a + 1) [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000)] Q64 = Q64 := by
        simp only [applyBits, hlo' 1 (by omega), hlo' 2 (by omega), hlo' 3 (by omega), hlo' 4 (by omega), hlo' 5 (by omega), hlo' 6 (by omega), hlo' 7 (by omega), hlo' 8 (by omega), hlo' 9 (by omega), hlo' 10 (by omega), hlo' 11 (by omega), hlo' 12 (by omega), hlo' 13 (by omega), Bool.false_eq_true, ite_false]
      rw [hpre]
      simp only [applyBits, hk', ite_true]
      rfl
    rw [hra, hrb]
    apply suffix_strict ?_ (by decide) ?_ (by decide) ?_
    · intro p hp
      exact factors_le' p ((by decide : [(15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] ⊆ FACTORS) hp)
    · intro p hp
      exact habove p.1 ((by decide : ∀ p ∈ [(15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)], 14 < p.1) p hp)
    · rw [← hra]; exact ratio_ge a
  · have hb0 : a.testBit 0 = true := hlo 0 (by omega)
    have hb0' : (a + 1).testBit 0 = false := hlo' 0 (by omega)
    have hra : ratioAtAbsTick a = applyBits a [(16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] 3584502866427774895 := by
      unfold ratioAtAbsTick
      simp only [hb0, ite_true]
      rw [show FACTORS = [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00)] ++ (15, 0x31be135f97ed3200) :: [(16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] from rfl, applyBits_append]
      have hpre : applyBits a [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00)] BIT0_FACTOR = 3584502866427774895 := by
        simp only [applyBits, hlo 1 (by omega), hlo 2 (by omega), hlo 3 (by omega), hlo 4 (by omega), hlo 5 (by omega), hlo 6 (by omega), hlo 7 (by omega), hlo 8 (by omega), hlo 9 (by omega), hlo 10 (by omega), hlo 11 (by omega), hlo 12 (by omega), hlo 13 (by omega), hlo 14 (by omega), ite_true]
        rfl
      rw [hpre]
      simp [applyBits, hkf]
    have hrb : ratioAtAbsTick (a + 1) = applyBits (a + 1) [(16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] 3584323654725218816 := by
      unfold ratioAtAbsTick
      simp only [hb0', Bool.false_eq_true, ite_false]
      rw [show FACTORS = [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00)] ++ (15, 0x31be135f97ed3200) :: [(16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] from rfl, applyBits_append]
      have hpre : applyBits (a + 1) [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00)] Q64 = Q64 := by
        simp only [applyBits, hlo' 1 (by omega), hlo' 2 (by omega), hlo' 3 (by omega), hlo' 4 (by omega), hlo' 5 (by omega), hlo' 6 (by omega), hlo' 7 (by omega), hlo' 8 (by omega), hlo' 9 (by omega), hlo' 10 (by omega), hlo' 11 (by omega), hlo' 12 (by omega), hlo' 13 (by omega), hlo' 14 (by omega), Bool.false_eq_true, ite_false]
      rw [hpre]
      simp only [applyBits, hk', ite_true]
      rfl
    rw [hra, hrb]
    apply suffix_strict ?_ (by decide) ?_ (by decide) ?_
    · intro p hp
      exact factors_le' p ((by decide : [(16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] ⊆ FACTORS) hp)
    · intro p hp
      exact habove p.1 ((by decide : ∀ p ∈ [(16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)], 15 < p.1) p hp)
    · rw [← hra]; exact ratio_ge a
  · have hb0 : a.testBit 0 = true := hlo 0 (by omega)
    have hb0' : (a + 1).testBit 0 = false := hlo' 0 (by omega)
    have hra : ratioAtAbsTick a = applyBits a [(17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] 696492473860388424 := by
      unfold ratioAtAbsTick
      simp only [hb0, ite_true]
      rw [show FACTORS = [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200)] ++ (16, 0x9aa508b5b85a500) :: [(17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] from rfl, applyBits_append]
      have hpre : applyBits a [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200)] BIT0_FACTOR = 696492473860388424 := by
        simp only [applyBits, hlo 1 (by omega), hlo 2 (by omega), hlo 3 (by omega), hlo 4 (by omega), hlo 5 (by omega), hlo 6 (by omega), hlo 7 (by omega), hlo 8 (by omega), hlo 9 (by omega), hlo 10 (by omega), hlo 11 (by omega), hlo 12 (by omega), hlo 13 (by omega), hlo 14 (by omega), hlo 15 (by omega), ite_true]
        rfl
      rw [hpre]
      simp [applyBits, hkf]
    have hrb : ratioAtAbsTick (a + 1) = applyBits (a + 1) [(17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] 696457651848324352 := by
      unfold ratioAtAbsTick
      simp only [hb0', Bool.false_eq_true, ite_false]
      rw [show FACTORS = [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200)] ++ (16, 0x9aa508b5b85a500) :: [(17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] from rfl, applyBits_append]
      have hpre : applyBits (a + 1) [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200)] Q64 = Q64 := by
        simp only [applyBits, hlo' 1 (by omega), hlo' 2 (by omega), hlo' 3 (by omega), hlo' 4 (by omega), hlo' 5 (by omega), hlo' 6 (by omega), hlo' 7 (by omega), hlo' 8 (by omega), hlo' 9 (by omega), hlo' 10 (by omega), hlo' 11 (by omega), hlo' 12 (by omega), hlo' 13 (by omega), hlo' 14 (by omega), hlo' 15 (by omega), Bool.false_eq_true, ite_false]
      rw [hpre]
      simp only [applyBits, hk', ite_true]
      rfl
    rw [hra, hrb]
    apply suffix_strict ?_ (by decide) ?_ (by decide) ?_
    · intro p hp
      exact factors_le' p ((by decide : [(17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)] ⊆ FACTORS) hp)
    · intro p hp
      exact habove p.1 ((by decide : ∀ p ∈ [(17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)], 16 < p.1) p hp)
    · rw [← hra]; exact ratio_ge a
  · have hb0 : a.testBit 0 = true := hlo 0 (by omega)
    have hb0' : (a + 1).testBit 0 = false := hlo' 0 (by omega)
    have hra : ratioAtAbsTick a = applyBits a [(18, 0x2216e584f5fa)] 26296104664138151 := by
      unfold ratioAtAbsTick
      simp only [hb0, ite_true]
      rw [show FACTORS = [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500)] ++ (17, 0x5d6af8dedc582c) :: [(18, 0x2216e584f5fa)] from rfl, applyBits_append]
      have hpre : applyBits a [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500)] BIT0_FACTOR = 26296104664138151 := by
        simp only [applyBits, hlo 1 (by omega), hlo 2 (by omega), hlo 3 (by omega), hlo 4 (by omega), hlo 5 (by omega), hlo 6 (by omega), hlo 7 (by omega), hlo 8 (by omega), hlo 9 (by omega), hlo 10 (by omega), hlo 11 (by omega), hlo 12 (by omega), hlo 13 (by omega), hlo 14 (by omega), hlo 15 (by omega), hlo 16 (by omega), ite_true]
        rfl
      rw [hpre]
      simp [applyBits, hkf]
    have hrb : ratioAtAbsTick (a + 1) = applyBits (a + 1) [(18, 0x2216e584f5fa)] 26294789957507116 := by
      unfold ratioAtAbsTick
      simp only [hb0', Bool.false_eq_true, ite_false]
      rw [show FACTORS = [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500)] ++ (17, 0x5d6af8dedc582c) :: [(18, 0x2216e584f5fa)] from rfl, applyBits_append]
      have hpre : applyBits (a + 1) [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500)] Q64 = Q64 := by
        simp only [applyBits, hlo' 1 (by omega), hlo' 2 (by omega), hlo' 3 (by omega), hlo' 4 (by omega), hlo' 5 (by omega), hlo' 6 (by omega), hlo' 7 (by omega), hlo' 8 (by omega), hlo' 9 (by omega), hlo' 10 (by omega), hlo' 11 (by omega), hlo' 12 (by omega), hlo' 13 (by omega), hlo' 14 (by omega), hlo' 15 (by omega), hlo' 16 (by omega), Bool.false_eq_true, ite_false]
      rw [hpre]
      simp only [applyBits, hk', ite_true]
      rfl
    rw [hra, hrb]
    apply suffix_strict ?_ (by decide) ?_ (by decide) ?_
    · intro p hp
      exact factors_le' p ((by decide : [(18, 0x2216e584f5fa)] ⊆ FACTORS) hp)
    · intro p hp
      exact habove p.1 ((by decide : ∀ p ∈ [(18, 0x2216e584f5fa)], 17 < p.1) p hp)
    · rw [← hra]; exact ratio_ge a
  · have hb0 : a.testBit 0 = true := hlo 0 (by omega)
    have hb0' : (a + 1).testBit 0 = false := hlo' 0 (by omega)
    have hra : ratioAtAbsTick a = applyBits a [] 37483609361155 := by
      unfold ratioAtAbsTick
      simp only [hb0, ite_true]
      rw [show FACTORS = [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c)] ++ (18, 0x2216e584f5fa) :: [] from rfl, applyBits_append]
      have hpre : applyBits a [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c)] BIT0_FACTOR = 37483609361155 := by
        simp only [applyBits, hlo 1 (by omega), hlo 2 (by omega), hlo 3 (by omega), hlo 4 (by omega), hlo 5 (by omega), hlo 6 (by omega), hlo 7 (by omega), hlo 8 (by omega), hlo 9 (by omega), hlo 10 (by omega), hlo 11 (by omega), hlo 12 (by omega), hlo 13 (by omega), hlo 14 (by omega), hlo 15 (by omega), hlo 16 (by omega), hlo 17 (by omega), ite_true]
        rfl
      rw [hpre]
      simp [applyBits, hkf]
    have hrb : ratioAtAbsTick (a + 1) = applyBits (a + 1) [] 37481735321082 := by
      unfold ratioAtAbsTick
      simp only [hb0', Bool.false_eq_true, ite_false]
      rw [show FACTORS = [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c)] ++ (18, 0x2216e584f5fa) :: [] from rfl, applyBits_append]
      have hpre : applyBits (a + 1) [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c)] Q64 = Q64 := by
        simp only [applyBits, hlo' 1 (by omega), hlo' 2 (by omega), hlo' 3 (by omega), hlo' 4 (by omega), hlo' 5 (by omega), hlo' 6 (by omega), hlo' 7 (by omega), hlo' 8 (by omega), hlo' 9 (by omega), hlo' 10 (by omega), hlo' 11 (by omega), hlo' 12 (by omega), hlo' 13 (by omega), hlo' 14 (by omega), hlo' 15 (by omega), hlo' 16 (by omega), hlo' 17 (by omega), Bool.false_eq_true, ite_false]
      rw [hpre]
      simp only [applyBits, hk', ite_true]
      rfl
    rw [hra, hrb]
    apply suffix_strict ?_ (by decide) ?_ (by decide) ?_
    · intro p hp
      exact factors_le' p ((by decide : [] ⊆ FACTORS) hp)
    · intro p hp
      exact habove p.1 ((by decide : ∀ p ∈ [], 18 < p.1) p hp)
    · rw [← hra]; exact ratio_ge a

private theorem ratio_strictAnti {a b : Nat} (h : a < b) (hb : b ≤ 443636) :
    ratioAtAbsTick b < ratioAtAbsTick a := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + 1 + d := ⟨b - (a + 1), by omega⟩
  revert hb
  induction d with
  | zero =>
    intro hb
    simpa using ratio_succ_lt (a := a) (by omega)
  | succ d ih =>
    intro hb
    have h1 := ratio_succ_lt (a := a + 1 + d) (by omega)
    have h2 : ratioAtAbsTick (a + 1 + d) < ratioAtAbsTick a := ih (by omega) (by omega)
    have heq : a + 1 + (d + 1) = (a + 1 + d) + 1 := by omega
    rw [heq]
    exact Nat.lt_trans h1 h2

private theorem div_strict {x y : Nat} (hx : 0 < x) (hxy : x < y) (hy : y ≤ Q64) :
    U128_MAX / y < U128_MAX / x := by
  have h1 : U128_MAX / y ≤ U128_MAX / (x + 1) :=
    Nat.div_le_div_left hxy (by omega)
  have h2 : U128_MAX / (x + 1) < U128_MAX / x := by
    apply Nat.lt_of_succ_le
    rw [Nat.le_div_iff_mul_le hx]
    have hq : U128_MAX / (x + 1) * (x + 1) ≤ U128_MAX := Nat.div_mul_le_self _ _
    have hqx : x ≤ U128_MAX / (x + 1) := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < x + 1)]
      have hle : x * (x + 1) ≤ (2 ^ 64 - 1) * 2 ^ 64 :=
        Nat.mul_le_mul (by unfold Q64 at hy; omega) (by unfold Q64 at hy; omega)
      have hnum : (2 ^ 64 - 1) * 2 ^ 64 ≤ 2 ^ 128 - 1 := by decide
      unfold U128_MAX
      omega
    calc (U128_MAX / (x + 1) + 1) * x = U128_MAX / (x + 1) * x + x := by
          rw [Nat.add_mul, Nat.one_mul]
      _ ≤ U128_MAX / (x + 1) * x + U128_MAX / (x + 1) :=
          Nat.add_le_add_left hqx _
      _ = U128_MAX / (x + 1) * (x + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ U128_MAX := hq
  exact Nat.lt_of_le_of_lt h1 h2

open AmmMath.TickMath in
theorem AmmMath.TickMath.sqrtPriceAtTick_strictMono (t t' : Int)
    (hlo : MIN_TICK ≤ t) (hlt : t < t') (hhi : t' ≤ MAX_TICK) :
    sqrtPriceAtTick t < sqrtPriceAtTick t' := by
  by_cases ht' : 0 < t'
  · by_cases ht : 0 < t
    · unfold sqrtPriceAtTick
      rw [ite_eq_left ht, ite_eq_left ht']
      apply div_strict
      · have hge := ratio_ge t'.natAbs
        omega
      · apply ratio_strictAnti
        · omega
        · unfold MAX_TICK at hhi; omega
      · exact (sqrt_price_at_tick_well_defined t).2.1
    · unfold sqrtPriceAtTick
      rw [ite_eq_right (by omega : ¬ 0 < t), ite_eq_left ht']
      have hratio_le : ratioAtAbsTick t'.natAbs ≤ BIT0_FACTOR := by
        by_cases h1 : t'.natAbs = 1
        · rw [h1]
          exact Nat.le_refl _
        · have hlt1 : ratioAtAbsTick t'.natAbs < ratioAtAbsTick 1 := by
            apply ratio_strictAnti
            · omega
            · unfold MAX_TICK at hhi; omega
          have hr1 : ratioAtAbsTick 1 = BIT0_FACTOR := rfl
          omega
      calc ratioAtAbsTick t.natAbs ≤ Q64 := (sqrt_price_at_tick_well_defined t).2.1
        _ < U128_MAX / BIT0_FACTOR := by decide
        _ ≤ U128_MAX / ratioAtAbsTick t'.natAbs :=
            Nat.div_le_div_left hratio_le (by have hge := ratio_ge t'.natAbs; omega)
  · unfold sqrtPriceAtTick
    rw [ite_eq_right (by omega : ¬ 0 < t), ite_eq_right ht']
    apply ratio_strictAnti
    · unfold MIN_TICK at hlo; omega
    · unfold MIN_TICK at hlo; omega
