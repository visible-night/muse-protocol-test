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

end Foundra.SpendQuota.B013Proof
