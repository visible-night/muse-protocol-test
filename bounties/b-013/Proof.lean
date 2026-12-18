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

end Foundra.SpendQuota.B013Proof
