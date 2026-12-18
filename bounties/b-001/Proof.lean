import TokenSwap

namespace B001Aux

open TokenSwap

/-- Cross-multiplying two per-reserve bounds:
    `a / T ≤ a' / T'` and `b / T ≤ b' / T'` give `a·b / T² ≤ a'·b' / T'²`,
    written without division. -/
private theorem combine {a b a' b' T T' : Nat} (h1 : a * T' ≤ T * a') (h2 : b * T' ≤ T * b') :
    a * b * T' ^ 2 ≤ a' * b' * T ^ 2 := by
  have h := Nat.mul_le_mul h1 h2
  have e1 : a * b * T' ^ 2 = (a * T') * (b * T') := by grind
  have e2 : a' * b' * T ^ 2 = (T * a') * (T * b') := by grind
  omega

/-- Minting `liq` LP for a deposit of `useA` into reserve `a`, when
    `liq ≤ useA · T / a`, does not decrease `a / T`. -/
private theorem deposit_bound {a useA T liq : Nat} (h : liq * a ≤ useA * T) :
    a * (T + liq) ≤ T * (a + useA) := by grind

/-- Burning `amount` LP for a payout of `out` from reserve `a`, when
    `out ≤ amount · a / T`, does not decrease `a / T`. -/
private theorem withdraw_bound {a out T amount : Nat} (h : out * T ≤ amount * a) :
    a * (T - amount) ≤ T * (a - out) := by
  have e1 : T * (a - out) = T * a - out * T := by
    rw [Nat.mul_sub, Nat.mul_comm T out]
  have e2 : a * (T - amount) = a * T - amount * a := by
    rw [Nat.mul_sub, Nat.mul_comm a amount]
  have e3 : T * a = a * T := Nat.mul_comm T a
  omega

/-- The goal, packaged for a deposit-shaped step. -/
private theorem deposit_abstract {pool pool' : Pool} {useA useB liq : Nat}
    (hA' : pool'.effectiveA = pool.effectiveA + useA)
    (hB' : pool'.effectiveB = pool.effectiveB + useB)
    (hT' : pool'.lpSupply + MINIMUM_LIQUIDITY = (pool.lpSupply + MINIMUM_LIQUIDITY) + liq)
    (hA : liq * pool.effectiveA ≤ useA * (pool.lpSupply + MINIMUM_LIQUIDITY))
    (hB : liq * pool.effectiveB ≤ useB * (pool.lpSupply + MINIMUM_LIQUIDITY)) :
    pool.effectiveA * pool.effectiveB * (pool'.lpSupply + MINIMUM_LIQUIDITY) ^ 2 ≤
      pool'.effectiveA * pool'.effectiveB * (pool.lpSupply + MINIMUM_LIQUIDITY) ^ 2 := by
  rw [hA', hB', hT']
  exact combine (deposit_bound hA) (deposit_bound hB)

/-- The goal, packaged for a withdrawal-shaped step. -/
private theorem withdraw_abstract {pool pool' : Pool} {outA outB amount : Nat}
    (hA' : pool'.effectiveA = pool.effectiveA - outA)
    (hB' : pool'.effectiveB = pool.effectiveB - outB)
    (hT' : pool'.lpSupply + MINIMUM_LIQUIDITY = (pool.lpSupply + MINIMUM_LIQUIDITY) - amount)
    (hA : outA * (pool.lpSupply + MINIMUM_LIQUIDITY) ≤ amount * pool.effectiveA)
    (hB : outB * (pool.lpSupply + MINIMUM_LIQUIDITY) ≤ amount * pool.effectiveB) :
    pool.effectiveA * pool.effectiveB * (pool'.lpSupply + MINIMUM_LIQUIDITY) ^ 2 ≤
      pool'.effectiveA * pool'.effectiveB * (pool.lpSupply + MINIMUM_LIQUIDITY) ^ 2 := by
  rw [hA', hB', hT']
  exact combine (withdraw_bound hA) (withdraw_bound hB)

/-- The goal, packaged for a step that keeps the LP supply and does not
    decrease the effective reserve product (swap, fee claim). -/
private theorem product_abstract {pool pool' : Pool}
    (hprod : pool.effectiveA * pool.effectiveB ≤ pool'.effectiveA * pool'.effectiveB)
    (hlp : pool'.lpSupply = pool.lpSupply) :
    pool.effectiveA * pool.effectiveB * (pool'.lpSupply + MINIMUM_LIQUIDITY) ^ 2 ≤
      pool'.effectiveA * pool'.effectiveB * (pool.lpSupply + MINIMUM_LIQUIDITY) ^ 2 := by
  rw [hlp]
  exact Nat.mul_le_mul hprod (Nat.le_refl _)

private theorem deposit_case (pool pool' : Pool) (w w' : Wallet)
    (amountA amountB minimumLpOut : Nat) (hp : pool.Inv)
    (h : depositLiquidity pool w amountA amountB minimumLpOut = .ok (pool', w')) :
    pool.effectiveA * pool.effectiveB * (pool'.lpSupply + MINIMUM_LIQUIDITY) ^ 2 ≤
      pool'.effectiveA * pool'.effectiveB * (pool.lpSupply + MINIMUM_LIQUIDITY) ^ 2 := by
  have eA : 0 < pool.vaultA - pool.owedA := hp.effectiveA_pos
  have eB : 0 < pool.vaultB - pool.owedB := hp.effectiveB_pos
  have oA := hp.owedA_le
  have oB := hp.owedB_le
  unfold depositLiquidity depositAndMint at h
  ok_facts h
  all_goals try subst pool'
  · -- Clamp branch: all of `amountA` is used, `useB` is the matching B amount.
    refine deposit_abstract
      (useA := amountA)
      (useB := amountA * (pool.vaultB - pool.owedB) / (pool.vaultA - pool.owedA))
      (liq := min (amountA * (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultA - pool.owedA))
        (amountA * (pool.vaultB - pool.owedB) / (pool.vaultA - pool.owedA) *
          (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultB - pool.owedB)))
      ?_ ?_ ?_ ?_ ?_
    · simp only [Pool.effectiveA]; omega
    · simp only [Pool.effectiveB]
      generalize amountA * (pool.vaultB - pool.owedB) / (pool.vaultA - pool.owedA) = useB
      omega
    · dsimp only; omega
    · simp only [Pool.effectiveA]
      exact (Nat.le_div_iff_mul_le eA).1 (Nat.min_le_left _ _)
    · simp only [Pool.effectiveB]
      exact (Nat.le_div_iff_mul_le eB).1 (Nat.min_le_right _ _)
  · -- Clamp branch: all of `amountB` is used, `useA` is the matching A amount.
    refine deposit_abstract
      (useA := amountB * (pool.vaultA - pool.owedA) / (pool.vaultB - pool.owedB))
      (useB := amountB)
      (liq := min (amountB * (pool.vaultA - pool.owedA) / (pool.vaultB - pool.owedB) *
          (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultA - pool.owedA))
        (amountB * (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultB - pool.owedB)))
      ?_ ?_ ?_ ?_ ?_
    · simp only [Pool.effectiveA]
      generalize amountB * (pool.vaultA - pool.owedA) / (pool.vaultB - pool.owedB) = useA
      omega
    · simp only [Pool.effectiveB]; omega
    · dsimp only; omega
    · simp only [Pool.effectiveA]
      exact (Nat.le_div_iff_mul_le eA).1 (Nat.min_le_left _ _)
    · simp only [Pool.effectiveB]
      exact (Nat.le_div_iff_mul_le eB).1 (Nat.min_le_right _ _)

private theorem withdraw_case (pool pool' : Pool) (w w' : Wallet)
    (amount minimumAOut minimumBOut : Nat) (hp : pool.Inv)
    (h : withdrawLiquidity pool w amount minimumAOut minimumBOut = .ok (pool', w')) :
    pool.effectiveA * pool.effectiveB * (pool'.lpSupply + MINIMUM_LIQUIDITY) ^ 2 ≤
      pool'.effectiveA * pool'.effectiveB * (pool.lpSupply + MINIMUM_LIQUIDITY) ^ 2 := by
  have oA := hp.owedA_le
  have oB := hp.owedB_le
  unfold withdrawLiquidity at h
  ok_facts h
  try subst pool'
  refine withdraw_abstract
    (outA := amount * (pool.vaultA - pool.owedA) / (pool.lpSupply + MINIMUM_LIQUIDITY))
    (outB := amount * (pool.vaultB - pool.owedB) / (pool.lpSupply + MINIMUM_LIQUIDITY))
    (amount := amount)
    ?_ ?_ ?_ ?_ ?_
  · simp only [Pool.effectiveA]; exact Nat.sub_right_comm _ _ _
  · simp only [Pool.effectiveB]; exact Nat.sub_right_comm _ _ _
  · dsimp only; omega
  · simp only [Pool.effectiveA]; exact Nat.div_mul_le_self _ _
  · simp only [Pool.effectiveB]; exact Nat.div_mul_le_self _ _

private theorem swap_case (config : Config) (pool pool' : Pool) (w w' : Wallet)
    (inputIsA : Bool) (input minimumOutput : Nat)
    (h : swapTokens config pool w inputIsA input minimumOutput = .ok (pool', w')) :
    pool.effectiveA * pool.effectiveB * (pool'.lpSupply + MINIMUM_LIQUIDITY) ^ 2 ≤
      pool'.effectiveA * pool'.effectiveB * (pool.lpSupply + MINIMUM_LIQUIDITY) ^ 2 := by
  cases inputIsA <;>
    unfold swapTokens feeSplit swapOutput at h <;>
    simp only [Bool.false_eq_true, false_and, true_and, not_false_eq_true,
      not_true_eq_false, ↓reduceIte] at h <;>
    ok_facts h <;>
    refine product_abstract ?_ ?_
  all_goals
    first
      | (simp only [Pool.effectiveA, Pool.effectiveB]; omega)
      | rfl

private theorem claim_case (pool pool' : Pool) (w w' : Wallet) (hp : pool.Inv)
    (h : claimAdminFees pool w = .ok (pool', w')) :
    pool.effectiveA * pool.effectiveB * (pool'.lpSupply + MINIMUM_LIQUIDITY) ^ 2 ≤
      pool'.effectiveA * pool'.effectiveB * (pool.lpSupply + MINIMUM_LIQUIDITY) ^ 2 := by
  have oA := hp.owedA_le
  have oB := hp.owedB_le
  unfold claimAdminFees at h
  simp only [debit, credit] at h
  repeat' (first | (split at h) | (split at *))
  all_goals simp_all [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure]
  all_goals
    obtain ⟨rfl, -⟩ := h
    apply Nat.mul_le_mul _ (Nat.le_refl _)
    apply Nat.mul_le_mul <;> simp only [Pool.effectiveA, Pool.effectiveB] <;> omega

end B001Aux

theorem TokenSwap.step_lp_share_value_nondecreasing (config : Config) (pool pool' : Pool)
    (hp : pool.Inv) (hs : Step config pool pool') :
    pool.effectiveA * pool.effectiveB * (pool'.lpSupply + MINIMUM_LIQUIDITY) ^ 2 ≤
      pool'.effectiveA * pool'.effectiveB * (pool.lpSupply + MINIMUM_LIQUIDITY) ^ 2 := by
  cases hs with
  | deposit w w' a b m h => exact B001Aux.deposit_case pool pool' w w' a b m hp h
  | withdraw w w' a ma mb h => exact B001Aux.withdraw_case pool pool' w w' a ma mb hp h
  | swap w w' d i m h => exact B001Aux.swap_case config pool pool' w w' d i m h
  | claim w w' h => exact B001Aux.claim_case pool pool' w w' hp h

