import FoundraSpendQuota

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_reserve_signed_by_stored_authority (input authority : Ptr)
    (state result : SvmState)
    (second : AccountView.nextCursor (Input.firstAccount input) state = .ok authority state)
    (initialized : state.readU64 (AccountView.dataPtr (Input.firstAccount input)) = 1)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result)) :
    state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey state (AccountView.dataPtr (Input.firstAccount input) + authorityOffset) =
        readPubkey state (AccountView.keyPtr authority) := by
  obtain ⟨after, hafter⟩ : ∃ p, AccountView.nextCursor authority state = .ok p state := by
    unfold AccountView.nextCursor
    simp only [Bind.bind, SolanaM.bind, rawLoadU8, Pure.pure]
    split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  have hskip : Input.skipAccounts after 0 state = .ok after state := by
    simp [Input.skipAccounts]
  have hinit : state.readU64 (Input.firstAccount input + ABI.accDataOffset) = 1 := initialized
  by_cases hcount : state.readU64 input = 2
  · simp [SolanaM.runEntry, entrypoint, Input.numAccounts, Input.parse2, Bind.bind,
      SolanaM.bind, Pure.pure, SolanaM.pure, SolanaM.require, rawLoadU64,
      hcount, second, hafter, hskip] at accepted
    by_cases hlen : state.readU64 after = 24
    · simp [hlen, SolanaM.pure, Pure.pure, SolanaM.fail, Bind.bind, SolanaM.bind] at accepted
      by_cases hnd1 : state.readU8 (Input.firstAccount input) = ABI.nonDupMarker
      · simp [AccountView.requireNonDup, rawLoadU8, SolanaM.require, SolanaM.pure, Pure.pure, SolanaM.fail,
          Bind.bind, SolanaM.bind, hnd1] at accepted
        by_cases hnd2 : state.readU8 authority = ABI.nonDupMarker
        · simp [AccountView.requireNonDup, rawLoadU8, SolanaM.require, SolanaM.pure, Pure.pure, SolanaM.fail,
            Bind.bind, SolanaM.bind, hnd2] at accepted
          by_cases hwritable :
              state.readU8 (Input.firstAccount input + ABI.accIsWritableOffset) ≠ 0
          · simp [AccountView.requireWritable, AccountView.isWritable, rawLoadU8, SolanaM.require,
              SolanaM.pure, Pure.pure, SolanaM.fail, Bind.bind, SolanaM.bind, hwritable] at accepted
            by_cases hsigner : state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0
            · simp [AccountView.requireSigner, AccountView.isSigner, rawLoadU8, SolanaM.require,
                SolanaM.pure, Pure.pure, SolanaM.fail, Bind.bind, SolanaM.bind, hsigner] at accepted
              by_cases howner : readPubkey state (AccountView.ownerPtr (Input.firstAccount input)) =
                  readPubkey state (after + 8 + 24)
              · have ownerCheck := (pubkeyEq_ok_iff (AccountView.ownerPtr (Input.firstAccount input))
                    (after + 8 + 24)
                    (decide (readPubkey state (AccountView.ownerPtr (Input.firstAccount input)) =
                      readPubkey state (after + 8 + 24))) state state).mpr ⟨rfl, rfl⟩
                simp [requireKeyEq, ownerCheck, howner, hlen, SolanaM.require, SolanaM.pure, Pure.pure, SolanaM.fail,
                  Bind.bind, SolanaM.bind] at accepted
                by_cases hsize :
                    state.readU64 (Input.firstAccount input + ABI.accDataLenOffset) = quotaSize
                · simp [AccountView.dataLen, rawLoadU64, SolanaM.pure, Pure.pure, SolanaM.fail, Bind.bind,
                    SolanaM.bind, hsize] at accepted
                  by_cases hop1 : state.readU64 (after + 8) = 1
                  · simp [loadU64, rawLoadU64, hop1, Bind.bind, SolanaM.bind] at accepted
                    by_cases hqsigner :
                        state.readU8 (Input.firstAccount input + ABI.accIsSignerOffset) ≠ 0
                    · simp [initializeQuota, AccountView.requireSigner, AccountView.isSigner,
                        rawLoadU8, AccountView.readDataU64, rawLoadU64, AccountView.dataPtr,
                        SolanaM.require, SolanaM.pure, Pure.pure, SolanaM.fail, Bind.bind, SolanaM.bind,
                        hqsigner, hinit, Err.accountAlreadyInitialized] at accepted
                    · simp [initializeQuota, AccountView.requireSigner, AccountView.isSigner,
                        rawLoadU8, SolanaM.require, SolanaM.pure, Pure.pure, SolanaM.fail, Bind.bind,
                        SolanaM.bind, hqsigner, Err.missingRequiredSignature] at accepted
                  · by_cases hop2 : state.readU64 (after + 8) = 2
                    · simp [loadU64, rawLoadU64, hop1, hop2, Bind.bind, SolanaM.bind] at accepted
                      by_cases hkey :
                          readPubkey state
                              (AccountView.dataPtr (Input.firstAccount input) + authorityOffset) =
                            readPubkey state (AccountView.keyPtr authority)
                      · exact ⟨hsigner, hkey⟩
                      · have keyCheck := (pubkeyEq_ok_iff
                            (AccountView.dataPtr (Input.firstAccount input) + authorityOffset)
                            (AccountView.keyPtr authority)
                            (decide (readPubkey state
                                (AccountView.dataPtr (Input.firstAccount input) + authorityOffset) =
                              readPubkey state (AccountView.keyPtr authority))) state state).mpr
                            ⟨rfl, rfl⟩
                        simp [reserveQuota, AccountView.readDataU64, rawLoadU64,
                          requireKeyEq, keyCheck, hkey, hinit, SolanaM.require, SolanaM.pure,
                          SolanaM.fail, Bind.bind, SolanaM.bind, Err.incorrectProgramId,
                          ← UInt64.add_assoc] at accepted
                    · simp [loadU64, rawLoadU64, hop1, hop2, SolanaM.fail, Bind.bind, SolanaM.bind,
                        Err.invalidInstructionData] at accepted
                · simp [AccountView.dataLen, rawLoadU64, SolanaM.pure, Pure.pure, SolanaM.fail, Bind.bind,
                    SolanaM.bind, hsize, Err.invalidAccountData] at accepted
              · have ownerCheck := (pubkeyEq_ok_iff (AccountView.ownerPtr (Input.firstAccount input))
                    (after + 8 + 24)
                    (decide (readPubkey state (AccountView.ownerPtr (Input.firstAccount input)) =
                      readPubkey state (after + 8 + 24))) state state).mpr ⟨rfl, rfl⟩
                simp [requireKeyEq, ownerCheck, howner, hlen, SolanaM.require, SolanaM.pure, Pure.pure, SolanaM.fail,
                  Bind.bind, SolanaM.bind, Err.illegalOwner] at accepted
            · simp [AccountView.requireSigner, AccountView.isSigner, rawLoadU8, SolanaM.require,
                SolanaM.pure, Pure.pure, SolanaM.fail, Bind.bind, SolanaM.bind, hsigner,
                Err.missingRequiredSignature] at accepted
          · simp [AccountView.requireWritable, AccountView.isWritable, rawLoadU8, SolanaM.require,
              SolanaM.pure, Pure.pure, SolanaM.fail, Bind.bind, SolanaM.bind, hwritable,
              Err.invalidAccountData] at accepted
        · simp [AccountView.requireNonDup, rawLoadU8, SolanaM.require, SolanaM.pure, Pure.pure, SolanaM.fail,
            Bind.bind, SolanaM.bind, hnd2, Err.invalidAccountData] at accepted
      · simp [AccountView.requireNonDup, rawLoadU8, SolanaM.require, SolanaM.pure, Pure.pure, SolanaM.fail,
          Bind.bind, SolanaM.bind, hnd1, Err.invalidAccountData] at accepted
    · simp [hlen, SolanaM.pure, Pure.pure, SolanaM.fail, Err.invalidInstructionData] at accepted
  · simp [SolanaM.runEntry, entrypoint, Input.numAccounts, rawLoadU64, Bind.bind, SolanaM.bind,
      SolanaM.require, SolanaM.pure, Pure.pure, SolanaM.fail, hcount, Err.invalidArgument] at accepted
