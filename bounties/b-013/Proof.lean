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
      ((((((writePubkey s (base + 8) key).writeU64 (base + 40) budget)
          .writeU64 (base + 48) cap).writeU64 (base + 56) 0)
          .writeU64 (base + 64) 1).writeU64 (base + 0) 1).mem
      (inSpan base 72) := by
  apply memEqOutside_trans
    (writePubkey_frame_inside_quota s base 8 key quotaFits (by decide))
  apply memEqOutside_trans
    (writeU64_frame_inside_quota (writePubkey s (base + 8) key)
      base 40 budget quotaFits (by decide))
  apply memEqOutside_trans
    (writeU64_frame_inside_quota ((writePubkey s (base + 8) key).writeU64 (base + 40) budget)
      base 48 cap quotaFits (by decide))
  apply memEqOutside_trans
    (writeU64_frame_inside_quota
      ((writePubkey s (base + 8) key).writeU64 (base + 40) budget |>.writeU64 (base + 48) cap)
      base 56 0 quotaFits (by decide))
  apply memEqOutside_trans
    (writeU64_frame_inside_quota
      (((writePubkey s (base + 8) key).writeU64 (base + 40) budget)
        .writeU64 (base + 48) cap |>.writeU64 (base + 56) 0)
      base 64 1 quotaFits (by decide))
  exact writeU64_frame_inside_quota
    ((((writePubkey s (base + 8) key).writeU64 (base + 40) budget)
      .writeU64 (base + 48) cap).writeU64 (base + 56) 0)
    base 64 1 quotaFits (by decide)

/-- Complete successful reservation write sequence is confined to quota data. -/
theorem reserveQuota_writes_frame (s : SvmState) (base total following : UInt64)
    (quotaFits : base.toNat + 72 ≤ 2 ^ 64) :
    memEqOutside s.mem
      ((s.writeU64 (base + 56) total).writeU64 (base + 64) following).mem
      (inSpan base 72) :=
  writeU64_frame_chain s base 56 64 total following quotaFits (by decide) (by decide)

end Foundra.SpendQuota.B013Proof
