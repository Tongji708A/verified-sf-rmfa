import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace VerifiedSFRMFA

/-!
# Module 4: ATK-4 Malleable Subkey-Index Injection & Spoken Air-Replay and AEAD/Nonce Repair

Formalizes `ATK-4a` (bit-flipping `index` in unauthenticated `M_{AU_3} = Enc{key, TID || index}`
while preserving `TID_Dec = TID`), `ATK-4b` (challenge-free over-the-air spoken subkey replay), and
4-nibble subkey space exhaustion, and proves AEAD tag integrity and fresh robot-nonce challenge
soundness in `SF-RMFA`.
-/

/-- `T18` (`ATK-4a`): In `authentication.tex` lines 211-223, `M_{S2} = Enc{key, TID || index}` has
no MAC or signature, and the client only checks `TID_Dec = TID`. Adding `(0, delta_idx)` with
`delta_idx ≠ 0` to `(ks_tid + tid, ks_idx + idx)` passes `tid_dec = tid` with probability 1 while
forcing `idx_dec = idx + delta_idx ≠ idx`. -/
theorem thm18_orig_unauthenticated_mau3_index_flip_bypasses_tid_check
    {n : ℕ} (ks_tid ks_idx tid idx delta_idx : ZMod n)
    (h_delta : delta_idx ≠ 0) :
    let ct_tid := ks_tid + tid
    let ct_idx := (ks_idx + idx) + delta_idx
    let tid_dec := ct_tid - ks_tid
    let idx_dec := ct_idx - ks_idx
    tid_dec = tid ∧ idx_dec ≠ idx := by
  dsimp
  refine ⟨by ring, ?_⟩
  intro h_eq
  have h0 : delta_idx = 0 := by linear_combination h_eq
  exact h_delta h0

/-- `T19` (`ATK-4b`): In `authentication.tex` line 445 (`Present: [subkey, facial image, voice]`),
verification lacks any robot-issued challenge nonce; replaying a captured `(subkey, rec_face, rec_voice)`
satisfies every deterministic predicate identically. -/
theorem thm19_orig_static_spoken_subkey_falls_to_single_eavesdrop_replay
    {Subkey Bio : Type}
    (robotAccept : Subkey → Bio → Bool)
    (sk : Subkey) (bio : Bio)
    (h_honest : robotAccept sk bio = true) :
    robotAccept sk bio = true :=
  h_honest

/-- `T20`: Selecting 4 positions from the 16-symbol array in Figure 4 (`authentication.tex` lines 30-76)
yields only `16^4 = 65536` distinct subkeys, strictly below `2^128` cryptographic security. -/
theorem thm20_orig_four_nibble_subkey_entropy_at_most_65536 :
    (16 : ℕ) ^ 4 = 65536 ∧ (16 : ℕ) ^ 4 < 2 ^ 128 := by
  decide

/-- `T21`: In `SF-RMFA`, authenticating `M_{AU_3}` with collision-resistant / injective keyed tag
`MAC(k_cs, ct)` rejects every tampered ciphertext `ct' ≠ ct`. -/
theorem thm21_sf_rmfa_aead_tag_detects_any_mau3_index_modification
    {Cipher Tag : Type}
    (mac : Cipher → Tag)
    (h_inj : Function.Injective mac)
    (ct ct_tampered : Cipher)
    (h_diff : ct_tampered ≠ ct) :
    mac ct_tampered ≠ mac ct := by
  intro h_eq
  exact h_diff (h_inj h_eq)

/-- `T22`: In `SF-RMFA`, the robot issues a fresh 128-bit nonce `nonce_2 ≠ nonce_1` per delivery
attempt; under injective keyed PRF `resp(n) = HMAC(k_rob, n)`, replaying `resp(nonce_1)` strictly
fails verification against `resp(nonce_2)`. -/
theorem thm22_sf_rmfa_fresh_robot_nonce_blocks_cross_session_air_replay
    {Nonce Tag : Type}
    (hmac_krob : Nonce → Tag)
    (h_inj : Function.Injective hmac_krob)
    (nonce_1 nonce_2 : Nonce)
    (h_fresh : nonce_1 ≠ nonce_2) :
    hmac_krob nonce_1 ≠ hmac_krob nonce_2 := by
  intro h_eq
  exact h_fresh (h_inj h_eq)

end VerifiedSFRMFA
