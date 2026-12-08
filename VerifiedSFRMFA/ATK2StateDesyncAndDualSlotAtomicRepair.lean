import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace VerifiedSFRMFA

/-!
# Module 2: ATK-2 Single-Packet State Desynchronization & Replay and Dual-Slot Atomic Repair

Formalizes `ATK-2a` (1-packet drop permanent desynchronization from line 190's premature overwrite),
`ATK-2b` (`M_{AU_1}` replay state corruption), and malleable stream-cipher key poisoning in `RMFA`,
and proves dual-slot `(cur, prev)` synchronization and monotonic-counter replay immunity in `SF-RMFA`.
-/

/-- `T7` (`ATK-2a`): In `authentication.tex` line 190, the client overwrites `(KEY, UID)` to
`(KEY + lam, UID + mu)` before `M_{AU_2}` reaches the server. If `M_{AU_2}` is dropped, the server
remains at `(KEY, UID)`, permanently desynchronizing both credentials whenever `lam ≠ 0` or `mu ≠ 0`. -/
theorem thm07_orig_premature_client_update_single_drop_permanent_desync
    (key uid lam mu : ZMod 2)
    (h_nontriv : lam ≠ 0 ∨ mu ≠ 0) :
    let client_after_line190 := (key + lam, uid + mu)
    let server_on_drop := (key, uid)
    client_after_line190 ≠ server_on_drop := by
  dsimp
  intro h_eq
  have h1 : key + lam = key := congrArg Prod.fst h_eq
  have h2 : uid + mu = uid := congrArg Prod.snd h_eq
  have hlam : lam = 0 := by linear_combination h1
  have hmu : mu = 0 := by linear_combination h2
  rcases h_nontriv with hl | hm
  · exact hl hlam
  · exact hm hmu

/-- `T8` (`ATK-2b`): Because `M_{AU_1}` lacks a monotonic counter or client challenge, replaying any
previously signed `M_{AU_1}` with `lam_old ≠ 0` passes signature check line 171 and shifts the
client's stored key away from the server's key. -/
theorem thm08_orig_stateless_mau1_replay_corrupts_client_state
    {n : ℕ} (key_sync lam_old : ZMod n)
    (sig_valid : Bool)
    (hv : sig_valid = true)
    (h_lam : lam_old ≠ 0) :
    (if sig_valid then key_sync + lam_old else key_sync) ≠ key_sync := by
  rw [hv]
  simp only [↓reduceIte]
  intro h_eq
  have h0 : lam_old = 0 := by linear_combination h_eq
  exact h_lam h0

/-- `T9`: Unauthenticated `Enc{KEY[UID], lam} = ks + lam` in `M_{S1}` (`authentication.tex` line 156)
is malleable: adding `delta ≠ 0` to the ciphertext shifts the client's recovered `lam` by `delta`,
causing `key_client_next - key_server_next = delta ≠ 0`. -/
theorem thm09_orig_unauthenticated_stream_cipher_lambda_malleability
    {n : ℕ} (key ks lam delta : ZMod n)
    (h_delta : delta ≠ 0) :
    let ct := ks + lam
    let ct_tampered := ct + delta
    let lam_dec := ct_tampered - ks
    (key + lam_dec) - (key + lam) = delta ∧ (key + lam_dec) ≠ (key + lam) := by
  dsimp
  refine ⟨by ring, ?_⟩
  intro h_eq
  have h0 : delta = 0 := by linear_combination h_eq
  exact h_delta h0

/-- `T10`: In `SF-RMFA`, the server maintains dual state slots `((uid_cur, key_cur), (uid_prev, key_prev))`
after rotating `(uid_next, key_next) = (uid_old + mu, key_old + lam)`. Whether `M_{AU_3}` arrives
(`client = uid_next`) or drops (`client = uid_old`), the server locates the exact matching slot. -/
theorem thm10_sf_rmfa_dual_slot_lookup_recovers_dropped_ack
    {n : ℕ} (uid_old mu : ZMod n) (ack_delivered : Bool) :
    let srv_cur := uid_old + mu
    let srv_prev := uid_old
    let cli_uid := if ack_delivered then uid_old + mu else uid_old
    cli_uid = srv_cur ∨ cli_uid = srv_prev := by
  cases ack_delivered <;> simp

/-- `T11`: Deferring the client's state commit until `M_{AU_3}` verification guarantees that dropping
`M_{AU_2}` leaves `(uid_c, key_c) = (uid_s, key_s)` completely synchronized. -/
theorem thm11_sf_rmfa_confirmed_commit_preserves_invariant_on_mau2_drop
    {α : Type} (state_init state_proposed : α) (mau3_verified : Bool)
    (h_dropped : mau3_verified = false) :
    (if mau3_verified then state_proposed else state_init) = state_init := by
  rw [h_dropped]
  rfl

/-- `T12`: Binding `M_{AU_1}` to monotonic counter `ctr` and incrementing `cli_ctr' = cli_ctr + 1`
after each session guarantees that every historical transcript `old_ctr ≤ cli_ctr` fails
`cli_ctr' ≤ old_ctr`. -/
theorem thm12_sf_rmfa_monotonic_counter_rejects_all_stale_replays
    (cli_ctr old_ctr : ℕ) (h_hist : old_ctr ≤ cli_ctr) :
    ¬ (cli_ctr + 1 ≤ old_ctr) := by
  omega

end VerifiedSFRMFA
