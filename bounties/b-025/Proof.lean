import Poc.Amm

open Poc.Amm in
theorem Poc.Amm.addLiq_removeLiq_le_deposit (p : Pool) (a0 a1 : Nat)
    (hempty : p.shares = 0 → p.r0 = 0 ∧ p.r1 = 0) :
    (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1 ≤ a0 ∧
      (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2 ≤ a1 := by
  by_cases hs : p.shares = 0
  · obtain ⟨hr0, hr1⟩ := hempty hs
    have hadd : addLiq p a0 a1 =
        ({ p with r0 := p.r0 + a0, r1 := p.r1 + a1, shares := Nat.sqrt (a0 * a1) }, Nat.sqrt (a0 * a1)) := by
      simp [addLiq, hs]
    rw [hadd]
    constructor
    · show min (Nat.sqrt (a0 * a1)) (Nat.sqrt (a0 * a1)) * (p.r0 + a0) /
          Nat.sqrt (a0 * a1) ≤ a0
      rw [Nat.min_self, hr0]
      simp only [Nat.zero_add]
      exact Nat.div_le_of_le_mul (Nat.le_refl _)
    · show min (Nat.sqrt (a0 * a1)) (Nat.sqrt (a0 * a1)) * (p.r1 + a1) /
          Nat.sqrt (a0 * a1) ≤ a1
      rw [Nat.min_self, hr1]
      simp only [Nat.zero_add]
      exact Nat.div_le_of_le_mul (Nat.le_refl _)
  · generalize hm : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) = m
    have hadd : addLiq p a0 a1 =
        ({ p with r0 := p.r0 + a0, r1 := p.r1 + a1, shares := p.shares + m }, m) := by
      simp [addLiq, hs, hm]
    have hmin0 : m ≤ a0 * p.shares / p.r0 := hm ▸ Nat.min_le_left _ _
    have hmin1 : m ≤ a1 * p.shares / p.r1 := hm ▸ Nat.min_le_right _ _
    have key0 : m * p.r0 ≤ a0 * p.shares := by
      calc m * p.r0 ≤ (a0 * p.shares / p.r0) * p.r0 :=
            Nat.mul_le_mul_right p.r0 hmin0
        _ ≤ a0 * p.shares := Nat.div_mul_le_self _ _
    have key1 : m * p.r1 ≤ a1 * p.shares := by
      calc m * p.r1 ≤ (a1 * p.shares / p.r1) * p.r1 :=
            Nat.mul_le_mul_right p.r1 hmin1
        _ ≤ a1 * p.shares := Nat.div_mul_le_self _ _
    rw [hadd]
    have hmin : min m (p.shares + m) = m :=
      Nat.min_eq_left (Nat.le_add_left m p.shares)
    constructor
    · show min m (p.shares + m) * (p.r0 + a0) / (p.shares + m) ≤ a0
      rw [hmin]
      apply Nat.div_le_of_le_mul
      rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm p.shares a0,
        Nat.mul_comm a0 p.shares] at *
      omega
    · show min m (p.shares + m) * (p.r1 + a1) / (p.shares + m) ≤ a1
      rw [hmin]
      apply Nat.div_le_of_le_mul
      rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm p.shares a1,
        Nat.mul_comm a1 p.shares] at *
      omega
