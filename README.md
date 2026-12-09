# [Preliminary Work] `verified-sf-rmfa`: Formal Falsification and Anonymous Cancelable-BioHash Repair of Robotic Multi-Factor Delivery Authentication (`RMFA`)

> [!WARNING]
> **Status: unreviewed preliminary analysis.** This work has not been peer reviewed, and the original authors have not yet been contacted. The findings, attack models, and benchmark figures may contain errors or overstatements; the C11 baselines are mostly our own reimplementation of the original scheme, and the Lean proofs cover simplified algebraic models, not the full protocol. Corrections from the original authors and the community are welcome via GitHub issues.


> [!NOTE]
> **Preliminary Work, `"AS IS"` Disclaimer & Original Authors' Rights Notice**
> 1. **Preliminary Academic Research (`"AS IS"`)**: This repository contains an **unrefereed preliminary working draft** ([`paper/main.pdf`](paper/main.pdf)), standalone 256-bit `secp256k1` C11 evaluation code ([`experiments/sf_rmfa_eval.c`](experiments/sf_rmfa_eval.c)), and **28 zero-`sorry` Lean 4.31.0 theorems** ([`VerifiedSFRMFA/`](VerifiedSFRMFA/)). Everything in this repository is provided strictly **"AS IS"**, without warranty of any kind, solely for non-commercial academic verification and peer discussion.
> 2. **Original Authors' Rights**: All intellectual property, authorship, and academic credit for the external **RMFA** scheme (*Privacy-preserving Robotic-based Multi-factor Authentication Scheme for Secure Automated Delivery System*, `arXiv:2411.18027v1`) belong exclusively to its original authors (**Yang Yang, Aryan Mohammadi Pasikhani, Prosanta Gope, and Biplab Sikdar**). This repository establishes an independent reference formal verification, empirical security audit, and preliminary repaired construction (**`SF-RMFA`**).

---

## Problems Uncovered in `RMFA` (`arXiv:2411.18027v1`) & How `SF-RMFA` Repairs Them

We audited every protocol message, state update, and security claim in Figures 2--4 and Sections III--VI of `arXiv:2411.18027v1` over 256-bit `secp256k1` ($p = 2^{256} - 2^{32} - 977$, prime subgroup order $q$). Across **1,000 Monte Carlo trials** ($N \in \{100, 250, 500, 1000\}$ registered clients, 128-D normalized multimodal embeddings) in standalone C11 (`Clang 22.1.0 -O3 -std=c11 -Wall -Wextra -Werror` on AMD Ryzen Threadripper 7960X), we uncovered five completeness, synchronization, privacy, and physical-capture breaks (`ATK-1` through `ATK-5`) and constructed **`SF-RMFA`** to eliminate all five while accelerating server lookup **`323x` (`59.10 ms → 0.183 ms` at $N = 1000$)** and shrinking outdoor robot biometric templates **`16x` (`512 B → 32 B`)**:

| ID | Vulnerability in `RMFA` (`arXiv:2411.18027v1`) | Empirical Break Rate (`RMFA` / `RMFA*`) | How `SF-RMFA` Repairs It | Empirical Rate (`SF-RMFA`) |
| :--- | :--- | :---: | :--- | :---: |
| **`ATK-1a/b`** | **Verbatim Registration & Authentication Completeness Collapse** (Refutes Fig. 3--4 & §IV-B/C): Fig. 3 (`client_regis.tex` line 114) verifies the client's `M_{RC_3}` signature under the **server's own public key `pk_s` instead of `pk_c`**, while every ECDSA formula (`lines 44, 79, 108, 162, 187`) reduces scalars modulo field prime $p$ instead of subgroup order $q \neq p$ (`ATK-1a`). Fig. 4 (`authentication.tex` line 174) evaluates $\mathrm{KDF}(d_c Q_s)$ four lines before sampling $d_c$ (`line 178`) and mismatches client $\mathrm{KDF}(d_c Q_s)$ against raw server $d_s Q_c$ (`line 202`, `ATK-1b`). | **`0 / 1000` (`0%` verbatim completion)** | Exact $\mathbb{Z}_q$ subgroup signature verification under `pk_c`, well-ordered ephemeral sampling, and symmetric HKDF/HMAC session derivation. | **`1000 / 1000` (`100%` honest delivery)** |
| **`ATK-2a/b`** | **Single-Packet Drop & `M_{AU_1}` Replay Permanent Account Desynchronization**: Fig. 4 (`line 190`) overwrites `(KEY[UID], UID)` on the client **before** sending `M_{AU_2}` or receiving `M_{AU_3}`, with no backup slot; dropping one `M_{AU_2}` packet permanently locks out the account (`ATK-2a`). Worse, `M_{S1}` carries no client challenge, counter, or `UID` binding inside $\sigma_{s1}$, so replaying any past `M_{AU_1}` forces the client to XOR stale $\lambda_{\mathrm{old}}$ into `KEY[UID]` (`ATK-2b`). | **`1000 / 1000` (`100%` 1-drop & replay lockout)** | **Dual-Slot `(cur, prev)` Server State + Confirmed Client Commit**: Server retains previous slot until next confirmed session; client rotates state only after verifying AEAD-authenticated `M_{AU_3}` under monotonic `ctr`. | **`0 / 1000` drop or replay desync** |
| **`ATK-3`** | **100% Public-Channel Tracking & $O(N)$ Server Identification Paradox** (Refutes §III-C3 line 460 Strong Anonymity & Unlinkability): Every `M_{AU_2}` broadcasts a cleartext ECDSA signature $\sigma_{c1}$ under static `pk_c`. Line 196 verifies $\sigma_{c1}$ *before* decrypting `UID` (`line 205`), forcing $O(N)$ server ECDSA trial checks (`59.10 ms` at $N = 1000$) and letting passive Type-1 observers link `100%` of client deliveries. | **`1000 / 1000` (`Adv = 1.000` tracking)** | Encrypts client signature $\sigma_c$ **inside** the AEAD ciphertext under ephemeral ECDH key $K_{\mathrm{CS}}$ while routing in $O(1)$ via rotating one-time pseudonym `UID_cur`. | **`488 / 1000` (`Adv = 0.024`) & `0.183 ms` $O(1)$** |
| **`ATK-4a/b`** | **Malleable `M_{AU_3}` Subkey-Index Bit-Flipping & Spoken Subkey Air Replay**: `M_{AU_3} = Enc{key, TID \|\| index}` (`line 211`) has zero MAC or signature while `TID` was sent in cleartext (`line 181`), allowing bit-flips in `index` to pass `TID_Dec == TID` (`line 223`, `ATK-4a`). Doorstep verification (`line 445`) checks 4-nibble spoken subkeys ($16^4 = 65{,}536$) with zero robot challenge nonce (`ATK-4b`). | **`1000 / 1000` index tamper & `1000 / 1000` air replay** | Encrypt-then-MAC AEAD tag on `M_{AU_3}` plus fresh 128-bit robot challenge `nonce_rob` answered via $\mathrm{HMAC}_{K_{\mathrm{rob}}}(\mathsf{nonce}_{\mathrm{rob}})$. | **`0 / 1000` tamper & `0 / 1000` air replay** |
| **`ATK-5a/b`** | **Physical Robot Capture Leaks Session Key & Permanent Biometric Template** (Refutes §VI-B4 line 1039 & `DP3`): Step $C_5^{\mathrm{Crypto}}$ (`main.tex` line 686) loads `M_{AU_4} = {key, index, raw Embedding}` directly onto the unaccompanied outdoor robot. Physical capture exposes the Client--Server session `key` (`ATK-5a`) and steals the unrevokable static face/voice template $X_o$ across all past and future sessions (`ATK-5b`). | **`1000 / 1000` session-key & permanent biometric theft** | **Domain-Separated `K_rob` + One-Time 256-Bit Cancelable BioHash**: Robot stores only `32 B` $h_{\mathrm{ref}} = \mathrm{sign}(R(S_{\mathrm{bio}}) x_o)$ under per-order seed $S_{\mathrm{bio}}$ and scoped $K_{\mathrm{rob}}$ (`0` raw embedding, `0` $K_{\mathrm{CS}}$). | **`0 / 1000` key leak, `0 / 1000` cross-order bio link & `0` FAR** |

---

## What We Accomplished & 28-Theorem Lean 4.31.0 Verification Map

All **28 exported theorems** across five modular Lean 4.31.0 files compile from scratch with `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true` and pass `#print axioms` audit (`VerifiedSFRMFA/Audit/Axioms.lean`) with **zero `sorry`**, **zero custom `axiom`**, and only standard Lean 4 foundational axioms (`propext`, `Classical.choice`, `Quot.sound`).

| ID | Lean 4.31.0 Declaration | Module | Formalized Mathematical Result |
| :---: | :--- | :--- | :--- |
| `T1` | `thm01_orig_reg_wrong_pk_verification_rejects` | `ATK1CompletenessAndSubgroupOrderRepair.lean` | `ATK-1a`: Verifying client signature under `pk_s != pk_c` (`line 114`) strictly misses `k` |
| `T2` | `thm02_orig_ecdsa_mod_p_vs_mod_q_wraparound_mismatch` | `ATK1CompletenessAndSubgroupOrderRepair.lean` | `ATK-1a`: Reducing ECDSA scalars modulo $p \neq q$ disagrees with $\mathbb{Z}_q$ inversion |
| `T3` | `thm03_orig_auth_uninitialized_dc_and_raw_vs_kdf_mismatch` | `ATK1CompletenessAndSubgroupOrderRepair.lean` | `ATK-1b`: Stale `d_c` (`line 174` before `line 178`) and raw DH vs KDF break key agreement |
| `T4` | `thm04_sf_rmfa_mod_q_ecdsa_verification_completeness` | `ATK1CompletenessAndSubgroupOrderRepair.lean` | Exact $\mathbb{Z}_q$ ECDSA verification completeness under true signer key `pk_c` |
| `T5` | `thm05_sf_rmfa_ephemeral_ecdh_commutativity_and_kdf_agreement` | `ATK1CompletenessAndSubgroupOrderRepair.lean` | Well-ordered ephemeral ECDH commutativity and symmetric KDF session-key agreement |
| `T6` | `thm06_sf_rmfa_ephemeral_zeroization_forward_secrecy_bijection` | `ATK1CompletenessAndSubgroupOrderRepair.lean` | Zeroizing $(d_c, d_s)$ yields a uniform PFS bijection on `ZMod q` |
| `T7` | `thm07_orig_premature_client_update_single_drop_permanent_desync` | `ATK2StateDesyncAndDualSlotAtomicRepair.lean` | `ATK-2a`: Premature `line 190` overwrite + 1 packet drop permanently desynchronizes `(KEY, UID)` |
| `T8` | `thm08_orig_stateless_mau1_replay_corrupts_client_state` | `ATK2StateDesyncAndDualSlotAtomicRepair.lean` | `ATK-2b`: Counter-free `M_{AU_1}` replay passes signature check and corrupts client key |
| `T9` | `thm09_orig_unauthenticated_stream_cipher_lambda_malleability` | `ATK2StateDesyncAndDualSlotAtomicRepair.lean` | Unauthenticated `Enc{KEY, lambda}` shift $\Delta \neq 0$ forces key divergence $\Delta$ |
| `T10` | `thm10_sf_rmfa_dual_slot_lookup_recovers_dropped_ack` | `ATK2StateDesyncAndDualSlotAtomicRepair.lean` | Dual server slots `(cur, prev)` match client state whether `M_{AU_3}` arrives or drops |
| `T11` | `thm11_sf_rmfa_confirmed_commit_preserves_invariant_on_mau2_drop` | `ATK2StateDesyncAndDualSlotAtomicRepair.lean` | Deferred client commit preserves exact state equality when `M_{AU_2}` drops |
| `T12` | `thm12_sf_rmfa_monotonic_counter_rejects_all_stale_replays` | `ATK2StateDesyncAndDualSlotAtomicRepair.lean` | Monotonic counter increment `cli_ctr + 1` rejects all historical replays `old_ctr <= cli_ctr` |
| `T13` | `thm13_orig_public_static_ecdsa_breaks_unlinkability_prob_one` | `ATK3PublicTrackingAndAnonymousRoutingRepair.lean` | `ATK-3`: Public static-key ECDSA signature breaks Type-1 unlinkability with probability 1 |
| `T14` | `thm14_orig_chicken_and_egg_identification_requires_linear_scan` | `ATK3PublicTrackingAndAnonymousRoutingRepair.lean` | Pre-decryption signature check (`line 196`) forces up to $N$ ECDSA checks |
| `T15` | `thm15_sf_rmfa_ephemeral_point_and_pseudonym_bijection_unlinkability` | `ATK3PublicTrackingAndAnonymousRoutingRepair.lean` | Ephemeral point $d_c G$ and rotated pseudonym $\mathsf{UID} \oplus \mu$ form uniform bijections |
| `T16` | `thm16_sf_rmfa_inner_aead_signature_hides_signer_and_prevents_forgery` | `ATK3PublicTrackingAndAnonymousRoutingRepair.lean` | Encrypting $\sigma_c$ inside AEAD hides signer identity via keystream bijection |
| `T17` | `thm17_sf_rmfa_constant_time_server_routing_speedup_over_linear` | `ATK3PublicTrackingAndAnonymousRoutingRepair.lean` | $O(1)$ pseudonym lookup eliminates $\ge 999$ worst-case curve verifications at $N \ge 1000$ |
| `T18` | `thm18_orig_unauthenticated_mau3_index_flip_bypasses_tid_check` | `ATK4MalleableSubkeyAndChallengeResponseRepair.lean` | `ATK-4a`: Suffix bit-flip on `M_{AU_3}` preserves `TID_Dec = TID` while mutating `index` |
| `T19` | `thm19_orig_static_spoken_subkey_falls_to_single_eavesdrop_replay` | `ATK4MalleableSubkeyAndChallengeResponseRepair.lean` | `ATK-4b`: Challenge-free spoken doorstep presentation accepts replayed capture verbatim |
| `T20` | `thm20_orig_four_nibble_subkey_entropy_at_most_65536` | `ATK4MalleableSubkeyAndChallengeResponseRepair.lean` | 4-slot subkey space $16^4 = 65{,}536 \ll 2^{128}$ |
| `T21` | `thm21_sf_rmfa_aead_tag_detects_any_mau3_index_modification` | `ATK4MalleableSubkeyAndChallengeResponseRepair.lean` | Keyed MAC tag over `M_{AU_3}` detects any ciphertext modification |
| `T22` | `thm22_sf_rmfa_fresh_robot_nonce_blocks_cross_session_air_replay` | `ATK4MalleableSubkeyAndChallengeResponseRepair.lean` | Fresh robot challenge `nonce_2 != nonce_1` invalidates captured `HMAC(k_rob, nonce_1)` |
| `T23` | `thm23_orig_mau4_robot_capture_exposes_session_key_and_raw_biometric` | `ATK5RobotCaptureBioLeakAndCancelableBioHash.lean` | `ATK-5a/b`: `M_{AU_4}` (`line 686`) exposes raw session `key` and permanent `Embedding` |
| `T24` | `thm24_orig_static_biometric_template_links_all_past_and_future_sessions` | `ATK5RobotCaptureBioLeakAndCancelableBioHash.lean` | Unmasked static embedding links all historical and future deliveries upon 1 robot capture |
| `T25` | `thm25_sf_rmfa_key_separation_isolates_client_server_key_from_robot` | `ATK5RobotCaptureBioLeakAndCancelableBioHash.lean` | Domain-separated PRF derivation isolates `K_CS` from scoped robot verifier key `K_rob` |
| `T26` | `thm26_sf_rmfa_cancelable_biohash_independent_across_reissued_seeds` | `ATK5RobotCaptureBioLeakAndCancelableBioHash.lean` | Fresh per-delivery BioHash mask forms a uniform `ZMod 2` bijection per bit |
| `T27` | `thm27_sf_rmfa_robot_footprint_compression_and_security_bound` | `ATK5RobotCaptureBioLeakAndCancelableBioHash.lean` | `16x` template reduction (`512 B -> 32 B`), `548 B -> 64 B` secret reduction & RoR bound |
| `T28` | `thm28_sf_rmfa_end_to_end_capstone` | `ATK5RobotCaptureBioLeakAndCancelableBioHash.lean` | Unified completeness, PFS, dual-slot sync, unlinkability & cancelable-BioHash capstone |

---

## Same-Machine 256-Bit `secp256k1` C11 Microbenchmarks (AMD Ryzen Threadripper 7960X)

| Registered Clients $N$ (`Clang 22.1.0 -O3 -std=c11`) | `RMFA*` Server Lookup ($O(N)$ ECDSA) | `SF-RMFA` Server ($O(1)$) | `SF-RMFA` Client | `SF-RMFA` Offline Robot (`BioHash` + HMAC) | Server Speedup |
| :---: | :---: | :---: | :---: | :---: | :---: |
| **`N = 100`** | `6.117 ms` | **`0.184 ms`** | `0.293 ms` | **`0.224 ms`** | **`33.3x`** |
| **`N = 250`** | `14.867 ms` | **`0.184 ms`** | `0.294 ms` | **`0.224 ms`** | **`80.8x`** |
| **`N = 500`** | `29.618 ms` | **`0.186 ms`** | `0.294 ms` | **`0.226 ms`** | **`159.2x`** |
| **`N = 1000`** | `59.104 ms` | **`0.183 ms`** | `0.294 ms` | **`0.224 ms`** | **`323.0x`** |

---

## Open Problems Encountered During Verification & Our Solutions

1. **Verifying Multimodal Biometrics Offline on an Unaccompanied Outdoor Robot Without Exposing Permanent Templates Upon Robot Capture**:
   - *Open Problem*: Offline doorstep verification requires the robot to hold a biometric reference (`line 204`), yet loading raw ArcFace/ECAPA-TDNN embeddings (`main.tex` line 686) permanently compromises the user's irrevocable biometrics if an outdoor robot is physically captured (`ATK-5b`).
   - *Our Solution*: For each parcel order, the dispatch server derives a one-time projection seed $S_{\mathrm{bio}} = \mathrm{HMAC}_{K_{\mathrm{CS}}}(\texttt{"BIO-PROJ"})$ and loads only the 32-byte quantized sign sketch $h_{\mathrm{ref}} = \mathrm{sign}(R(S_{\mathrm{bio}}) x_o) \in \{0,1\}^{256}$ (`16x` smaller than a 512-byte float32 embedding) plus scoped key $K_{\mathrm{rob}}$ (`T25–T27`). Genuine deliveries preserve angular similarity (`1000/1000` TAR, `0/1000` FAR at $\tau_H = 185/256$), while captured $h_{\mathrm{ref}}$ has coin-flip correlation (`0/1000` cross-order matches) with past or reissued deliveries!
2. **Eliminating Both Public-Channel Client Tracking AND $O(N)$ Server ECDSA Scanning (`ATK-3`) Without Losing Desynchronization Recovery (`ATK-2`)**:
   - *Open Problem*: Signing `M_{AU_2}` in cleartext with static `pk_c` breaks anonymity and forces $O(N)$ server key scanning, whereas rotating a single shared pseudonym `(UID, KEY)` suffers permanent lockout on a single dropped packet.
   - *Our Solution*: We move client signature $\sigma_c$ inside the ECDH-derived AEAD ciphertext (`T15–T16`) while indexing accounts on the server via $O(1)$ dual slots `(cur, prev)` with confirmed client commit (`T10–T12`), achieving `323x` faster lookup at $N = 1000$ and `0/1000` packet-drop desynchronization.

---

## Repository Structure & Reproducibility

```text
verified-sf-rmfa/
├── VerifiedSFRMFA.lean                                             # Root Lean 4.31.0 library import
├── VerifiedSFRMFA/
│   ├── ATK1CompletenessAndSubgroupOrderRepair.lean                 # T1-T6: Wrong-pk_s/mod-p/KDF bugs & Z_q ECDH PFS repair
│   ├── ATK2StateDesyncAndDualSlotAtomicRepair.lean                 # T7-T12: 1-drop/replay lockout & dual-slot atomic ratchet
│   ├── ATK3PublicTrackingAndAnonymousRoutingRepair.lean            # T13-T17: Static-sig tracking, O(N) scan & O(1) AEAD hiding
│   ├── ATK4MalleableSubkeyAndChallengeResponseRepair.lean          # T18-T22: M_AU3 index flip, air replay & MAC/nonce fix
│   ├── ATK5RobotCaptureBioLeakAndCancelableBioHash.lean            # T23-T28: Robot capture bio leak, 16x BioHash & capstone
│   └── Audit/Axioms.lean                                           # #print axioms zero-sorry audit across all 28 theorems
├── paper/
│   ├── main.pdf                                                    # 4-page IEEEtran preliminary working paper
│   ├── main.tex                                                    # IEEEtran LaTeX manuscript source
│   ├── refs.bib                                                    # Bibliography
│   └── figures/fig_rmfa_evaluation.pdf                             # 3-panel C11 secp256k1 evaluation figure
└── experiments/
    ├── sf_rmfa_eval.c                                              # Standalone C11 256-bit secp256k1 falsification & benchmark suite
    ├── build_c11.bat                                               # Portable Clang -O3 -Wall -Wextra -Werror build script
    ├── benchmark_results.json                                      # 1,000-trial raw JSON results (AMD Ryzen Threadripper 7960X)
    └── plot_rmfa_figures.py                                        # Figure generator
```

---

## Author & Contact

- **Hao Xu** — College of Electronic and Information Engineering, Tongji University (`hxu@tongji.edu.cn`)
