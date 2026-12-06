# Verified Threshold Raccoon in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-threshold-raccoon/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-threshold-raccoon/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Threshold Raccoon: Practical Threshold Signatures from Standard Lattice Assumptions* by Rafael del Pino, Shuichi Katsumata, Mary Maller, Fabrice Mouhartem, Thomas Prest, and Markku-Juhani O. Saarinen (EUROCRYPT 2024, [IACR ePrint 2024/184](https://eprint.iacr.org/2024/184)), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

## What is formalized

- Exact cancellation of antisymmetric pairwise PRF share masks over arbitrary Signing committees in any additive abelian group, alongside `(t - 1)`-corruption one-time-pad share privacy.
- Cleared-denominator Lagrange reconstruction identities avoiding uninvertible denominators in cyclotomic rings, and partial-response aggregation consistency.
- Shifted `dropBits` rounding error bounds, non-commutativity of rounding prior to modular share aggregation, and relaxed verification triangle-inequality bounds.
- 2-special-soundness relaxed Module-SIS extraction and secret-exposure vulnerability under ephemeral randomness state reuse.

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Pairwise skew-symmetric PRF share masks, exact cancellation, and pad bijection | `pairwiseMask_diag`, `pairwiseMask_skew`, `pairwiseMask_of_symm`, `pairwiseMask_neg`, `pairwiseMask_add`, `pairwiseMask_sum_zero`, `rowMask_sum_skew`, `masked_share_sum_exact`, `maskedShare_apply`, `maskedShare_sum_exact`, `one_time_pad_leftInverse`, `one_time_pad_rightInverse`, `one_time_pad_bijective` | [`ZeroSumMasking.lean`](VerifiedThresholdRaccoon/ZeroSumMasking.lean) |
| Cleared-denominator Shamir reconstruction & partial response aggregation | `linearShare_apply`, `quadraticShare_apply`, `threePointDelta_apply`, `linearShare_at_zero`, `quadraticShare_at_zero`, `two_party_cleared_lagrange`, `three_party_cleared_lagrange`, `scaled_secret_recovery_of_unit`, `scaled_combination_mul`, `sum_const_mul`, `threshold_partial_response_sum`, `threshold_partial_response_sum_delta` | [`ClearedLagrange.lean`](VerifiedThresholdRaccoon/ClearedLagrange.lean) |
| Centered `dropBits` rounding error bounds & verification norm slack | `roundShift_apply`, `roundErr_apply`, `roundShift_decomp`, `roundErr_eq_emod_sub`, `roundErr_centered_bounds`, `roundErr_abs_le`, `roundShift_seventeen`, `roundShift_sum_seventeen`, `aggregate_before_round_noncommutative`, `verification_slack_triangle` | [`RoundingVerification.lean`](VerifiedThresholdRaccoon/RoundingVerification.lean) |
| 2-challenge relaxed Module-SIS extraction & ephemeral state-freshness necessity | `traccoonModulus_apply`, `traccoon_modulus_properties`, `relaxed_sis_two_challenge_extract`, `extracted_sis_shortness`, `response_diff_factors`, `ephemeral_reuse_key_leak` | [`SpecialSoundness.lean`](VerifiedThresholdRaccoon/SpecialSoundness.lean) |

Total machine-checked declarations audited: **41** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Scope

This repository mechanizes the algebraic masking invariants, cleared-denominator threshold reconstruction, rounding error bounds, and 2-special-soundness Module-SIS extraction of Threshold Raccoon. Rényi-divergence flooding bounds, PRF pseudorandomness, and QROM/ROM unforgeability reductions remain analytical assumptions outside this formalization.

## Axiom audit

[`VerifiedThresholdRaccoon/Audit/Axioms.lean`](VerifiedThresholdRaccoon/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedThresholdRaccoon/Audit/Axioms.lean
```

## Attribution & License

- **Lean 4 Formalization**: Hao Xu (Tongji University, 708A Lab), released under the [MIT License](LICENSE).
- **Original Protocol & Paper**: *Threshold Raccoon: Practical Threshold Signatures from Standard Lattice Assumptions* by Rafael del Pino, Shuichi Katsumata, Mary Maller, Fabrice Mouhartem, Thomas Prest, and Markku-Juhani O. Saarinen (EUROCRYPT 2024, [IACR ePrint 2024/184](https://eprint.iacr.org/2024/184)) (all credit for the cryptographic design belongs to the original paper authors; this repository is an independent mechanized verification artifact).
