import SplStakePoolCore

open Aeneas Aeneas.Std

theorem spl_stake_pool_core.state.StakePool.deposit_then_withdraw_no_profit
    (pool pool' : spl_stake_pool_core.state.StakePool) (lamports tokens out : Aeneas.Std.U64)
    (hempty : pool.pool_token_supply.val = 0 → pool.total_lamports.val = 0)
    (hdeposit : spl_stake_pool_core.state.StakePool.calc_pool_tokens_for_deposit pool lamports =
      Aeneas.Std.Result.ok (some tokens))
    (hlamports : pool'.total_lamports.val = pool.total_lamports.val + lamports.val)
    (hsupply : pool'.pool_token_supply.val = pool.pool_token_supply.val + tokens.val)
    (hwithdraw : spl_stake_pool_core.state.StakePool.calc_lamports_withdraw_amount pool' tokens =
      Aeneas.Std.Result.ok (some out)) :
    out.val ≤ lamports.val := by
  have hdep_key : tokens.val * pool.total_lamports.val
      ≤ lamports.val * pool.pool_token_supply.val := by
    unfold spl_stake_pool_core.state.StakePool.calc_pool_tokens_for_deposit at hdeposit
    split_ifs at hdeposit with h1 h2
    · have htot : pool.total_lamports.val = 0 := by simp [h1]
      simp [htot]
    · exfalso
      apply h1
      apply UScalar.eq_of_val_eq
      simp [hempty (by simp [h2])]
    · simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok,
        core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
        core.result.Result.ok] at hdeposit
      cases hmul : U128.checked_mul (UScalar.cast .U128 lamports)
          (UScalar.cast .U128 pool.pool_token_supply) with
      | none => simp [hmul] at hdeposit
      | some val =>
        have hmulspec := U128.checked_mul_bv_spec (UScalar.cast .U128 lamports)
          (UScalar.cast .U128 pool.pool_token_supply)
        rw [hmul] at hmulspec
        simp only [hmul, Aeneas.Std.bind_ok] at hdeposit
        cases hdiv : val.checked_div (UScalar.cast .U128 pool.total_lamports) with
        | none => simp [hdiv] at hdeposit
        | some val1 =>
          have hdivspec := U128.checked_div_bv_spec val
            (UScalar.cast .U128 pool.total_lamports)
          rw [hdiv] at hdivspec
          simp only [hdiv, Aeneas.Std.bind_ok] at hdeposit
          unfold U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from
            core.num.tryFromUScalar at hdeposit
          split_ifs at hdeposit with hle
          · simp only [Aeneas.Std.bind_ok, Result.ok.injEq, Option.some.injEq] at hdeposit
            have htok : tokens.val = val1.val := by
              rw [← hdeposit]; simp [UScalar.cast_val_eq]; scalar_tac
            rw [htok, hdivspec.2.1, hmulspec.2.1]
            simp only [U64.cast_U128_val_eq]
            exact Nat.div_mul_le_self _ _
          · simp at hdeposit
  have hwd_key : out.val = 0 ∨ (out.val * pool'.pool_token_supply.val
      ≤ tokens.val * pool'.total_lamports.val ∧ pool'.pool_token_supply.val ≠ 0) := by
    unfold spl_stake_pool_core.state.StakePool.calc_lamports_withdraw_amount at hwithdraw
    simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
      core.result.Result.ok] at hwithdraw
    cases hmul : U128.checked_mul (UScalar.cast .U128 tokens)
        (UScalar.cast .U128 pool'.total_lamports) with
    | none => simp [hmul] at hwithdraw
    | some val =>
      have hmulspec := U128.checked_mul_bv_spec (UScalar.cast .U128 tokens)
        (UScalar.cast .U128 pool'.total_lamports)
      rw [hmul] at hmulspec
      simp only [hmul, Aeneas.Std.bind_ok] at hwithdraw
      split_ifs at hwithdraw with hlt hden0
      · left
        simp only [Result.ok.injEq, Option.some.injEq] at hwithdraw
        simp [← hwithdraw]
      · left
        simp only [Result.ok.injEq, Option.some.injEq] at hwithdraw
        simp [← hwithdraw]
      · cases hdiv : val.checked_div (UScalar.cast .U128 pool'.pool_token_supply) with
        | none => simp [hdiv] at hwithdraw
        | some val1 =>
          have hdivspec := U128.checked_div_bv_spec val
            (UScalar.cast .U128 pool'.pool_token_supply)
          rw [hdiv] at hdivspec
          simp only [hdiv, Aeneas.Std.bind_ok] at hwithdraw
          unfold U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from
            core.num.tryFromUScalar at hwithdraw
          split_ifs at hwithdraw with hle
          · right
            simp only [Aeneas.Std.bind_ok, Result.ok.injEq, Option.some.injEq] at hwithdraw
            have hout : out.val = val1.val := by
              rw [← hwithdraw]; simp [UScalar.cast_val_eq]; scalar_tac
            constructor
            · rw [hout, hdivspec.2.1, hmulspec.2.1]
              simp only [U64.cast_U128_val_eq]
              exact Nat.div_mul_le_self _ _
            · have hne := hdivspec.1
              simp only [U64.cast_U128_val_eq] at hne
              exact hne
          · simp at hwithdraw
  rcases hwd_key with h0 | ⟨hwd, hsup'⟩
  · omega
  · rw [hsupply, hlamports] at hwd
    by_contra hcon
    have hcon : lamports.val < out.val := Nat.lt_of_not_le hcon
    have hpos : 0 < pool.pool_token_supply.val + tokens.val := by
      rw [← hsupply]; omega
    have hS : (lamports.val + 1) * pool.pool_token_supply.val
        ≤ out.val * pool.pool_token_supply.val :=
      Nat.mul_le_mul_right _ hcon
    have ht : (lamports.val + 1) * tokens.val ≤ out.val * tokens.val :=
      Nat.mul_le_mul_right _ hcon
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm tokens.val lamports.val] at hwd
    rw [Nat.add_mul] at hS
    rw [Nat.add_mul] at ht
    omega
