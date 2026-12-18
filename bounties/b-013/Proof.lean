import FoundraSpendQuota

open LeanSVM LeanSVM.Verify

namespace Foundra.SpendQuota.B013Proof

/-- The fast two-account parser is state-preserving on every successful execution. -/
theorem parse2_preserves (input : Ptr) (s s' : SvmState)
    (r : AccountView × AccountView × ByteSlice × Ptr)
    (h : Input.parse2 input s = .ok r s') :
    s' = s ∧ s.readU64 input ≥ 2 := by
  unfold Input.parse2 Input.numAccounts rawLoadU64 SolanaM.require at h
  dsimp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, SolanaM.fail] at h
  by_cases hn : s.readU64 input ≥ 2
  · simp only [hn, decide_true, ↓reduceIte, SolanaM.pure, AccountView.nextCursor_exact] at h
    cases hsk : Input.skipAccounts _ _ s with
    | err _ _ => rw [hsk] at h; cases h
    | ok _ s1 =>
      rw [hsk] at h; cases h
      exact ⟨Input.skipAccounts_preserves_state _ _ _ _ _ hsk, hn⟩
  · simp [hn, SolanaM.fail] at h


/-- A single U64 store whose complete eight-byte footprint is inside the quota
    preserves every memory byte outside the quota's 72-byte data region. -/
theorem writeU64_frame_inside_quota (s : SvmState) (base off value : UInt64)
    (quotaFits : base.toNat + 72 ≤ 2 ^ 64)
    (fieldFits : off.toNat + 8 ≤ 72) :
    memEqOutside s.mem (s.writeU64 (base + off) value).mem (inSpan base 72) := by
  intro addr outside
  have offNoWrap : base.toNat + off.toNat < 2 ^ 64 := by omega
  have addrEq : (base + off).toNat = base.toNat + off.toNat :=
    u64_add_toNat_noWrap offNoWrap
  have writeFits : (base + off).toNat + 8 ≤ 2 ^ 64 := by rw [addrEq]; omega
  have outsideField : ¬ inSpan (base + off) 8 addr := by
    intro inside
    exact outside (inSpan_sub_offset offNoWrap (by simpa using fieldFits) inside)
  exact (mem_writeU64_outside_span s (base + off) addr value writeFits outsideField).symm

/-- A public-key copy wholly contained in quota data preserves all bytes outside it. -/
theorem writePubkey_frame_inside_quota (s : SvmState) (base off : UInt64) (key : Pubkey)
    (quotaFits : base.toNat + 72 ≤ 2 ^ 64)
    (fieldFits : off.toNat + 32 ≤ 72) :
    memEqOutside s.mem (writePubkey s (base + off) key).mem (inSpan base 72) := by
  intro addr outside
  have offNoWrap : base.toNat + off.toNat < 2 ^ 64 := by omega
  have addrEq : (base + off).toNat = base.toNat + off.toNat :=
    u64_add_toNat_noWrap offNoWrap
  have writeFits : (base + off).toNat + 32 ≤ 2 ^ 64 := by rw [addrEq]; omega
  have outsideField : ¬ inSpan (base + off) 32 addr := by
    intro inside
    exact outside (inSpan_sub_offset offNoWrap (by simpa using fieldFits) inside)
  exact (mem_writePubkey_outside_span s (base + off) addr key writeFits outsideField).symm


/-- Sequential quota-field stores compose: every byte outside the quota remains unchanged. -/
theorem writeU64_frame_chain (s : SvmState) (base off₁ off₂ value₁ value₂ : UInt64)
    (quotaFits : base.toNat + 72 ≤ 2 ^ 64)
    (field₁Fits : off₁.toNat + 8 ≤ 72)
    (field₂Fits : off₂.toNat + 8 ≤ 72) :
    memEqOutside s.mem
      ((s.writeU64 (base + off₁) value₁).writeU64 (base + off₂) value₂).mem
      (inSpan base 72) := by
  exact memEqOutside_trans
    (writeU64_frame_inside_quota s base off₁ value₁ quotaFits field₁Fits)
    (writeU64_frame_inside_quota (s.writeU64 (base + off₁) value₁)
      base off₂ value₂ quotaFits field₂Fits)

/-- A public-key copy followed by a quota-field store also preserves the outer frame. -/
theorem writePubkey_then_writeU64_frame (s : SvmState) (base off keyOff : UInt64)
    (key : Pubkey) (value : UInt64)
    (quotaFits : base.toNat + 72 ≤ 2 ^ 64)
    (keyFieldFits : off.toNat + 32 ≤ 72)
    (valueFieldFits : keyOff.toNat + 8 ≤ 72) :
    memEqOutside s.mem
      ((writePubkey s (base + off) key).writeU64 (base + keyOff) value).mem
      (inSpan base 72) := by
  exact memEqOutside_trans
    (writePubkey_frame_inside_quota s base off key quotaFits keyFieldFits)
    (writeU64_frame_inside_quota (writePubkey s (base + off) key)
      base keyOff value quotaFits valueFieldFits)



/-- Complete successful initialization write sequence is confined to quota data. -/
theorem initializeQuota_writes_frame (s : SvmState) (base : UInt64)
    (key : Pubkey) (budget cap : UInt64)
    (quotaFits : base.toNat + 72 ≤ 2 ^ 64) :
    memEqOutside s.mem
      (let s₁ := writePubkey s (base + 8) key
       let s₂ := s₁.writeU64 (base + 40) budget
       let s₃ := s₂.writeU64 (base + 48) cap
       let s₄ := s₃.writeU64 (base + 56) 0
       let s₅ := s₄.writeU64 (base + 64) 1
       (s₅.writeU64 (base + 0) 1).mem)
      (inSpan base 72) := by
  let s₁ := writePubkey s (base + 8) key
  let s₂ := s₁.writeU64 (base + 40) budget
  let s₃ := s₂.writeU64 (base + 48) cap
  let s₄ := s₃.writeU64 (base + 56) 0
  let s₅ := s₄.writeU64 (base + 64) 1
  change memEqOutside s.mem (s₅.writeU64 (base + 0) 1).mem (inSpan base 72)
  have h₁ := writePubkey_frame_inside_quota s base 8 key quotaFits (by decide)
  have h₂ := writeU64_frame_inside_quota s₁ base 40 budget quotaFits (by decide)
  have h₃ := writeU64_frame_inside_quota s₂ base 48 cap quotaFits (by decide)
  have h₄ := writeU64_frame_inside_quota s₃ base 56 0 quotaFits (by decide)
  have h₅ := writeU64_frame_inside_quota s₄ base 64 1 quotaFits (by decide)
  have h₆ := writeU64_frame_inside_quota s₅ base 0 1 quotaFits (by decide)
  exact memEqOutside_trans h₁
    (memEqOutside_trans h₂
      (memEqOutside_trans h₃
        (memEqOutside_trans h₄
          (memEqOutside_trans h₅ h₆))))

/-- Complete successful reservation write sequence is confined to quota data. -/
theorem reserveQuota_writes_frame (s : SvmState) (base total following : UInt64)
    (quotaFits : base.toNat + 72 ≤ 2 ^ 64) :
    memEqOutside s.mem
      ((s.writeU64 (base + 56) total).writeU64 (base + 64) following).mem
      (inSpan base 72) :=
  writeU64_frame_chain s base 56 64 total following quotaFits (by decide) (by decide)


/-- Expose the operational semantics of reserveQuota for the frame proof. -/
private theorem reserveQuotaStep_frame (quota authority : AccountView) (sequence amount : UInt64)
    (state : SvmState) :
    let base := AccountView.dataPtr quota
    reserveQuota quota authority sequence amount state =
      if state.readU64 base ≠ 1 then .err Err.uninitializedAccount state
      else if readPubkey state (base + authorityOffset) ≠ readPubkey state (AccountView.keyPtr authority)
        then .err Err.incorrectProgramId state
      else match reserve (state.readU64 (base + budgetOffset))
          (state.readU64 (base + perRequestOffset)) (state.readU64 (base + reservedOffset))
          (state.readU64 (base + sequenceOffset)) sequence amount state with
        | .ok values next =>
          .ok () ((next.writeU64 (base + reservedOffset) values.1).writeU64 (base + sequenceOffset) values.2)
        | .err code next => .err code next := by
  let keyPtr := quota + ABI.accDataOffset + authorityOffset
  have keyCheck := (pubkeyEq_ok_iff keyPtr (AccountView.keyPtr authority)
    (decide (readPubkey state keyPtr = readPubkey state (AccountView.keyPtr authority)))
    state state).mpr ⟨rfl, rfl⟩
  by_cases initialized : state.readU64 (quota + ABI.accDataOffset) = 1
  · by_cases key : readPubkey state keyPtr = readPubkey state (AccountView.keyPtr authority)
    · simp [reserveQuota, requireKeyEq, AccountView.readDataU64, AccountView.writeDataU64, rawLoadU64,
        rawStoreU64, Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure, ← UInt64.add_assoc,
        AccountView.dataPtr, initialized,
        show pubkeyEq (quota + ABI.accDataOffset + authorityOffset) authority.keyPtr state = _ from keyCheck,
        key, show readPubkey state (quota + ABI.accDataOffset + authorityOffset) = _ from key]
      let base := quota + ABI.accDataOffset
      generalize reserve (state.readU64 (base + budgetOffset)) (state.readU64 (base + perRequestOffset))
        (state.readU64 (base + reservedOffset)) (state.readU64 (base + sequenceOffset)) sequence amount state = outcome
      cases outcome <;> rfl
    · simp [reserveQuota, requireKeyEq, AccountView.readDataU64, rawLoadU64, Bind.bind,
        SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail, AccountView.dataPtr, initialized,
        show pubkeyEq (quota + ABI.accDataOffset + authorityOffset) authority.keyPtr state = _ from keyCheck,
        key, show readPubkey state (quota + ABI.accDataOffset + authorityOffset) ≠ _ from key]
  · simp [reserveQuota, AccountView.readDataU64, rawLoadU64, Bind.bind, SolanaM.bind,
      SolanaM.require, SolanaM.fail, AccountView.dataPtr, initialized]

/-- Expose the operational semantics of initializeQuota for the frame proof. -/
private theorem initializeQuotaStep_frame (quota authority : AccountView) (budget perRequest : UInt64)
    (state : SvmState) :
    let base := AccountView.dataPtr quota
    initializeQuota quota authority budget perRequest state =
      if state.readU8 (quota + ABI.accIsSignerOffset) = 0 then .err Err.missingRequiredSignature state
      else if state.readU64 base ≠ 0 then .err Err.accountAlreadyInitialized state
      else if perRequest != 0 && perRequest <= budget then
        match pubkeyCopy (base + authorityOffset) (AccountView.keyPtr authority) state with
        | .ok _ copied =>
          let limits := (copied.writeU64 (base + budgetOffset) budget).writeU64 (base + perRequestOffset) perRequest
          let counters := (limits.writeU64 (base + reservedOffset) 0).writeU64 (base + sequenceOffset) 1
          .ok () (counters.writeU64 (base + 0) 1)
        | .err code next => .err code next
      else .err Err.invalidArgument state := by
  simp only [initializeQuota, AccountView.requireSigner, AccountView.isSigner, AccountView.readDataU64,
    AccountView.writeDataU64, AccountView.dataPtr, rawLoadU8, rawLoadU64, rawStoreU64, Bind.bind, Pure.pure,
    SolanaM.bind, SolanaM.require, SolanaM.pure, UInt64.add_assoc, UInt64.add_zero]
  by_cases unsigned : state.readU8 (quota + ABI.accIsSignerOffset) = 0
  · simp [unsigned, SolanaM.fail]
  by_cases fresh : state.readU64 (quota + ABI.accDataOffset) = 0
  · by_cases valid : (perRequest != 0 && perRequest <= budget) = true
    · simp [unsigned, fresh, valid, SolanaM.pure]
      cases pubkeyCopy (quota + (ABI.accDataOffset + authorityOffset)) (AccountView.keyPtr authority) state <;> rfl
    · simp [unsigned, fresh, valid, SolanaM.pure, SolanaM.fail]
  · simp [unsigned, fresh, SolanaM.pure, SolanaM.fail]


/-- A successful reserve computation itself is read-only; the wrapper's two stores
    are therefore the only memory changes made by reserveQuota. -/
theorem reserveQuota_success_writes_frame (quota authority : AccountView)
    (sequence amount : UInt64) (state result : SvmState)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64)
    (accepted : reserveQuota quota authority sequence amount state = .ok () result) :
    memEqOutside state.mem result.mem (inSpan (AccountView.dataPtr quota) 72) := by
  rw [reserveQuotaStep_frame] at accepted
  dsimp only at accepted
  by_cases initialized : state.readU64 (AccountView.dataPtr quota) = 1
  · simp only [initialized, ↓reduceIte] at accepted
    by_cases key : readPubkey state (AccountView.dataPtr quota + authorityOffset) =
        readPubkey state (AccountView.keyPtr authority)
    · simp only [key, ↓reduceIte] at accepted
      generalize reserve (state.readU64 (AccountView.dataPtr quota + budgetOffset))
        (state.readU64 (AccountView.dataPtr quota + perRequestOffset))
        (state.readU64 (AccountView.dataPtr quota + reservedOffset))
        (state.readU64 (AccountView.dataPtr quota + sequenceOffset)) sequence amount state = outcome at accepted
      cases outcome with
      | err code next => simp at accepted
      | ok values next =>
        obtain ⟨total, following⟩ := values
        simp only at accepted
        have hsuccess := successfulReservation
          (state.readU64 (AccountView.dataPtr quota + budgetOffset))
          (state.readU64 (AccountView.dataPtr quota + perRequestOffset))
          (state.readU64 (AccountView.dataPtr quota + reservedOffset))
          (state.readU64 (AccountView.dataPtr quota + sequenceOffset))
          sequence amount total following state next accepted
        rcases hsuccess with ⟨_, _, _, _, _, _, _, rfl⟩
        cases accepted
        exact reserveQuota_writes_frame state (AccountView.dataPtr quota) total following fits
    · simp [key] at accepted
  · simp [initialized] at accepted

end Foundra.SpendQuota.B013Proof
