import LeanGuard

open LeanGuard

private theorem toNat_lt_of_lt {b : UInt8} {n : Nat} (hn : n < 256)
    (h : b < UInt8.ofNat n) : b.toNat < n := by
  have := UInt8.lt_iff_toNat_lt.mp h
  simpa [Nat.mod_eq_of_lt hn] using this

private theorem not_toNat_lt_of_not_lt {b : UInt8} {n : Nat} (hn : n < 256)
    (h : ¬ b < UInt8.ofNat n) : ¬ b.toNat < n := by
  intro hc
  exact h (UInt8.lt_iff_toNat_lt.mpr (by simpa [Nat.mod_eq_of_lt hn] using hc))

private theorem byte_eq_of_toNat_eq {b : UInt8} {n : Nat} (h : n % 256 = b.toNat) :
    UInt8.ofNat n = b := by
  apply UInt8.toNat_inj.mp
  simp [h]

/-- Canonicality of compact-u16: a successful decode fixes the input bytes. -/
private theorem decCompact_eq {b : Bytes} {n : Nat} {r : Bytes}
    (h : decCompact b = some (n, r)) : b = encCompact n ++ r := by
  match b with
  | [] => simp [decCompact] at h
  | b0 :: rest =>
    by_cases h0 : b0 < 0x80
    · simp only [decCompact, h0, ↓reduceIte] at h
      obtain ⟨rfl, rfl⟩ := Option.some.inj h
      have hb0 : b0.toNat < 128 := toNat_lt_of_lt (by decide) h0
      simp [encCompact, hb0]
    · match rest with
      | [] => simp [decCompact, h0] at h
      | b1 :: rest =>
        by_cases h1 : b1 < 0x80
        · by_cases h1' : b1 = 0
          · simp [decCompact, h0, h1'] at h
          · simp only [decCompact, h0, h1, h1', ↓reduceIte] at h
            obtain ⟨rfl, rfl⟩ := Option.some.inj h
            have hb0 : ¬ b0.toNat < 128 := not_toNat_lt_of_not_lt (by decide) h0
            have hb0' : b0.toNat < 256 := UInt8.toNat_lt b0
            have hb1 : b1.toNat < 128 := toNat_lt_of_lt (by decide) h1
            have hb1' : 1 ≤ b1.toNat := by
              rcases Nat.eq_zero_or_pos b1.toNat with hz | hp
              · exfalso; exact h1' (UInt8.toNat_inj.mp (by simp [hz]))
              · exact hp
            have e1 : encCompact (b0.toNat - 0x80 + 128 * b1.toNat) = [b0, b1] := by
              simp only [encCompact, show ¬ (b0.toNat - 0x80 + 128 * b1.toNat < 0x80) by omega,
                show (b0.toNat - 0x80 + 128 * b1.toNat < 0x4000) by omega, ↓reduceIte]
              congr 1
              · exact byte_eq_of_toNat_eq (by omega)
              · congr 1
                exact byte_eq_of_toNat_eq (by omega)
            rw [e1]; rfl
        · match rest with
          | [] => simp [decCompact, h0, h1] at h
          | b2 :: rest =>
            by_cases h2 : b2 = 0 ∨ b2 > 3
            · simp [decCompact, h0, h1, h2] at h
            · simp only [decCompact, h0, h1, h2, ↓reduceIte] at h
              obtain ⟨rfl, rfl⟩ := Option.some.inj h
              have hb0 : ¬ b0.toNat < 128 := not_toNat_lt_of_not_lt (by decide) h0
              have hb0' : b0.toNat < 256 := UInt8.toNat_lt b0
              have hb1 : ¬ b1.toNat < 128 := not_toNat_lt_of_not_lt (by decide) h1
              have hb1' : b1.toNat < 256 := UInt8.toNat_lt b1
              have hb2 : ¬ 3 < b2.toNat := by
                intro hc
                exact h2 (Or.inr (UInt8.lt_iff_toNat_lt.mpr (by simpa using hc)))
              have hb2' : 1 ≤ b2.toNat := by
                rcases Nat.eq_zero_or_pos b2.toNat with hz | hp
                · exfalso; exact h2 (Or.inl (UInt8.toNat_inj.mp (by simp [hz])))
                · exact hp
              have e1 : encCompact (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat)
                  = [b0, b1, b2] := by
                simp only [encCompact,
                  show ¬ (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat < 0x80) by omega,
                  show ¬ (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat < 0x4000) by omega,
                  ↓reduceIte]
                congr 1
                · exact byte_eq_of_toNat_eq (by omega)
                · congr 1
                  · exact byte_eq_of_toNat_eq (by omega)
                  · congr 1
                    exact byte_eq_of_toNat_eq (by omega)
              rw [e1]; rfl

private theorem takeN_eq {w : Nat} {b k r : Bytes} (h : takeN w b = some (k, r)) :
    b = k ++ r ∧ k.length = w := by
  unfold takeN at h
  split at h
  · rename_i hw
    obtain ⟨rfl, rfl⟩ := Option.some.inj h
    exact ⟨(List.take_append_drop w b).symm, by simp [List.length_take, hw]⟩
  · simp at h

/-- A one-byte little-endian read fixes that byte. -/
private theorem readLE_one_eq {b r : Bytes} {n : Nat} (h : readLE 1 b = some (n, r)) :
    b = [UInt8.ofNat n] ++ r ∧ n < 256 := by
  unfold readLE at h
  cases ht : takeN 1 b with
  | none => simp [ht] at h
  | some p =>
    obtain ⟨k, r'⟩ := p
    simp only [ht, Option.map_some] at h
    obtain ⟨rfl, rfl⟩ := Option.some.inj h
    obtain ⟨hb, hk⟩ := takeN_eq ht
    match k, hk with
    | [x], _ =>
      refine ⟨?_, by simpa [decLE] using UInt8.toNat_lt x⟩
      rw [hb]; simp [decLE]
    | [], hk => simp at hk
    | _ :: _ :: _, hk => simp at hk

/-- Encoding of one compiled instruction, mirroring `readIx`. -/
private def encIx (ix : CIx) : Bytes :=
  [UInt8.ofNat ix.progIdx] ++ encCompact ix.accts.length ++
    ix.accts.map UInt8.ofNat ++ encCompact ix.data.length ++ ix.data

private theorem readIx_eq {b r : Bytes} {ix : CIx} (h : readIx b = some (ix, r)) :
    b = encIx ix ++ r := by
  unfold readIx at h
  cases h1 : readLE 1 b with
  | none => simp [h1] at h
  | some p =>
    obtain ⟨p, r1⟩ := p
    simp only [h1, bind, Option.bind] at h
    cases h2 : decCompact r1 with
    | none => simp [h2] at h
    | some q =>
      obtain ⟨na, r2⟩ := q
      simp only [h2, bind, Option.bind] at h
      cases h3 : takeN na r2 with
      | none => simp [h3] at h
      | some q =>
        obtain ⟨as, r3⟩ := q
        simp only [h3, bind, Option.bind] at h
        cases h4 : decCompact r3 with
        | none => simp [h4] at h
        | some q =>
          obtain ⟨nd, r4⟩ := q
          simp only [h4, bind, Option.bind] at h
          cases h5 : takeN nd r4 with
          | none => simp [h5] at h
          | some q =>
            obtain ⟨d, r5⟩ := q
            simp only [h5, bind, Option.bind] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨hb, -⟩ := readLE_one_eq h1
            have hr1 := decCompact_eq h2
            obtain ⟨hr2, has⟩ := takeN_eq h3
            have hr3 := decCompact_eq h4
            obtain ⟨hr4, hd⟩ := takeN_eq h5
            have has' : as = (as.map UInt8.toNat).map UInt8.ofNat := by
              have gen : ∀ l : Bytes, l = (l.map UInt8.toNat).map UInt8.ofNat := by
                intro l
                induction l with
                | nil => rfl
                | cons x xs ih => simp only [List.map_cons, UInt8.ofNat_toNat, ← ih]
              exact gen as
            have hlen : (as.map UInt8.toNat).length = na := by simp [has]
            have hlen2 : d.length = nd := hd
            unfold encIx
            rw [hb, hr1, hr2, hr3, hr4, ← hlen, ← hlen2, ← has']
            simp [List.append_assoc]

private theorem readKeys_eq : ∀ {n : Nat} {b r : Bytes} {ks : List Pubkey},
    readKeys n b = some (ks, r) → n = ks.length ∧ b = ks.flatten ++ r
  | 0, b, r, ks, h => by
      simp only [readKeys] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl⟩
  | n + 1, b, r, ks, h => by
      unfold readKeys at h
      cases h1 : takeN 32 b with
      | none => simp [h1] at h
      | some p =>
        obtain ⟨k, r1⟩ := p
        simp only [h1, bind, Option.bind] at h
        cases h2 : readKeys n r1 with
        | none => simp [h2] at h
        | some q =>
          obtain ⟨ks', r2⟩ := q
          simp only [h2, bind, Option.bind] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hb, -⟩ := takeN_eq h1
          obtain ⟨hn, hr1⟩ := readKeys_eq h2
          refine ⟨by simp [hn], ?_⟩
          rw [hb, hr1]
          simp [List.append_assoc]

private theorem readIxs_eq : ∀ {n : Nat} {b r : Bytes} {ixs : List CIx},
    readIxs n b = some (ixs, r) → n = ixs.length ∧ b = (ixs.map encIx).flatten ++ r
  | 0, b, r, ixs, h => by
      simp only [readIxs] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl⟩
  | n + 1, b, r, ixs, h => by
      unfold readIxs at h
      cases h1 : readIx b with
      | none => simp [h1] at h
      | some p =>
        obtain ⟨ix, r1⟩ := p
        simp only [h1, bind, Option.bind] at h
        cases h2 : readIxs n r1 with
        | none => simp [h2] at h
        | some q =>
          obtain ⟨ixs', r2⟩ := q
          simp only [h2, bind, Option.bind] at h
          obtain ⟨rfl, rfl⟩ := h
          have hb := readIx_eq h1
          obtain ⟨hn, hr1⟩ := readIxs_eq h2
          refine ⟨by simp [hn], ?_⟩
          rw [hb, hr1]
          simp [List.append_assoc]

/-- Encoding of a message body, mirroring `decodeBody`. -/
private def encBody (m : Msg) : Bytes :=
  [UInt8.ofNat m.header.numSig, UInt8.ofNat m.header.numROSigned,
   UInt8.ofNat m.header.numROUnsigned] ++
  encCompact m.keys.length ++ m.keys.flatten ++ m.blockhash ++
  encCompact m.ixs.length ++ (m.ixs.map encIx).flatten

private theorem decodeBody_eq {b r : Bytes} {header : Header} {keys : List Pubkey}
    {bh : Bytes} {ixs : List CIx}
    (h : decodeBody b = some (header, keys, bh, ixs, r)) :
    b = encBody ⟨false, header, keys, bh, ixs⟩ ++ r := by
  unfold decodeBody at h
  cases h1 : readLE 1 b with
  | none => simp [h1] at h
  | some p =>
    obtain ⟨s, r1⟩ := p
    simp only [h1, bind, Option.bind] at h
    cases h2 : readLE 1 r1 with
    | none => simp [h2] at h
    | some p =>
      obtain ⟨ros, r2⟩ := p
      simp only [h2, bind, Option.bind] at h
      cases h3 : readLE 1 r2 with
      | none => simp [h3] at h
      | some p =>
        obtain ⟨rou, r3⟩ := p
        simp only [h3, bind, Option.bind] at h
        cases h4 : decCompact r3 with
        | none => simp [h4] at h
        | some p =>
          obtain ⟨nk, r4⟩ := p
          simp only [h4, bind, Option.bind] at h
          cases h5 : readKeys nk r4 with
          | none => simp [h5] at h
          | some p =>
            obtain ⟨keys', r5⟩ := p
            simp only [h5, bind, Option.bind] at h
            cases h6 : takeN 32 r5 with
            | none => simp [h6] at h
            | some p =>
              obtain ⟨bh', r6⟩ := p
              simp only [h6, bind, Option.bind] at h
              cases h7 : decCompact r6 with
              | none => simp [h7] at h
              | some p =>
                obtain ⟨ni, r7⟩ := p
                simp only [h7, bind, Option.bind] at h
                cases h8 : readIxs ni r7 with
                | none => simp [h8] at h
                | some p =>
                  obtain ⟨ixs', r8⟩ := p
                  simp only [h8, bind, Option.bind] at h
                  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
                  obtain ⟨hb, -⟩ := readLE_one_eq h1
                  obtain ⟨hr1, -⟩ := readLE_one_eq h2
                  obtain ⟨hr2, -⟩ := readLE_one_eq h3
                  have hr3 := decCompact_eq h4
                  obtain ⟨hnk, hr4⟩ := readKeys_eq h5
                  obtain ⟨hr5, -⟩ := takeN_eq h6
                  have hr6 := decCompact_eq h7
                  obtain ⟨hni, hr7⟩ := readIxs_eq h8
                  unfold encBody
                  rw [hb, hr1, hr2, hr3, hr4, hr5, hr6, hr7, ← hnk, ← hni]
                  simp [List.append_assoc]

/-- Canonical encoding of a whole message, mirroring `decodeMessage`. -/
private def encMsg (m : Msg) : Bytes :=
  if m.versioned then 0x80 :: (encBody m ++ [0]) else encBody m

private theorem lookupsTail_eq {r : Bytes} (h : lookupsTail r = .ok ()) : r = [0] := by
  unfold lookupsTail at h
  cases hd : decCompact r with
  | none => simp [hd] at h
  | some p =>
    obtain ⟨k, rest⟩ := p
    have hr := decCompact_eq hd
    match k, rest with
    | 0, [] =>
      rw [hr]; rfl
    | 0, _ :: _ => simp [hd] at h
    | _ + 1, _ => simp [hd] at h

/-- A successful message decode fixes every byte of the input. -/
private theorem decodeMessage_eq {b : Bytes} {m : Msg} (h : decodeMessage b = .ok m) :
    b = encMsg m := by
  cases b with
  | nil => simp [decodeMessage, bind, Except.bind] at h
  | cons b0 rest =>
    by_cases h0 : b0 < 0x80
    · cases hd : decodeBody (b0 :: rest) with
      | none => simp [decodeMessage, need, h0, hd, bind, Except.bind, pure, Except.pure] at h
      | some p =>
        obtain ⟨header, keys, bh, ixs, r⟩ := p
        by_cases hr : r = []
        · simp [decodeMessage, need, h0, hd, hr, bind, Except.bind, pure, Except.pure] at h
          have hb := decodeBody_eq hd
          rw [← h]
          simp [encMsg, encBody, hb, hr]
        · simp [decodeMessage, need, h0, hd, hr, bind, Except.bind, pure, Except.pure] at h
    · by_cases h80 : b0 = 0x80
      · cases hd : decodeBody rest with
        | none => simp [decodeMessage, need, h80, hd, bind, Except.bind, pure, Except.pure] at h
        | some p =>
          obtain ⟨header, keys, bh, ixs, r⟩ := p
          cases ht : lookupsTail r with
          | error e =>
            simp [decodeMessage, need, h80, hd, ht, bind, Except.bind, pure, Except.pure] at h
          | ok u =>
            obtain ⟨⟩ := u
            simp [decodeMessage, need, h80, hd, ht, bind, Except.bind, pure, Except.pure] at h
            have hb := decodeBody_eq hd
            have hr : r = [0] := lookupsTail_eq ht
            rw [← h]
            simp [encMsg, encBody, hb, hr, h80]
      · simp [decodeMessage, h0, h80, bind, Except.bind] at h

open LeanGuard in
theorem LeanGuard.decodeTx_same_message (b b' : Bytes) (m : Msg)
    (h : decodeTx b = .ok m) (h' : decodeTx b' = .ok m) :
    ∃ sigs sigs' body : Bytes,
      sigs.length = 64 * m.header.numSig ∧ sigs'.length = 64 * m.header.numSig ∧
      b = encCompact m.header.numSig ++ sigs ++ body ∧
      b' = encCompact m.header.numSig ++ sigs' ++ body := by
  have key : ∀ {x : Bytes}, decodeTx x = .ok m →
      ∃ sigs : Bytes, sigs.length = 64 * m.header.numSig ∧
        x = encCompact m.header.numSig ++ sigs ++ encMsg m := by
    intro x hx
    cases h1 : decCompact x with
    | none => simp [decodeTx, need, h1, bind, Except.bind] at hx
    | some p =>
      obtain ⟨ns, r1⟩ := p
      cases h2 : takeN (64 * ns) r1 with
      | none => simp [decodeTx, need, h1, h2, bind, Except.bind] at hx
      | some p =>
        obtain ⟨sigs, r2⟩ := p
        cases h3 : decodeMessage r2 with
        | error e => simp [decodeTx, need, h1, h2, h3, bind, Except.bind] at hx
        | ok m' =>
          by_cases hns : ns = m'.header.numSig
          · subst hns
            simp [decodeTx, need, h1, h2, h3, bind, Except.bind, pure, Except.pure] at hx
            subst hx
            have hx1 := decCompact_eq h1
            obtain ⟨hr1, hsigs⟩ := takeN_eq h2
            have hr2 := decodeMessage_eq h3
            refine ⟨sigs, hsigs, ?_⟩
            rw [hx1, hr1, hr2]
            simp [List.append_assoc]
          · simp [decodeTx, need, h1, h2, h3, hns, bind, Except.bind] at hx
  obtain ⟨sigs, hs, hb⟩ := key h
  obtain ⟨sigs', hs', hb'⟩ := key h'
  exact ⟨sigs, sigs', encMsg m, hs, hs', hb, hb'⟩
