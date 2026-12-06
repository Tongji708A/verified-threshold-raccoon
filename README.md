# Verified Threshold Raccoon in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-threshold-raccoon/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-threshold-raccoon/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Threshold Raccoon: Practical Threshold Signatures from Standard Lattice Assumptions* by Rafael del Pino, Shuichi Katsumata, Mary Maller, Fabrice Mouhartem, Thomas Prest, and Markku-Juhani O. Saarinen (EUROCRYPT 2024, [IACR ePrint 2024/184](https://eprint.iacr.org/2024/184)), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the algebraic masking, threshold reconstruction, rounding, and extraction core of **Threshold Raccoon** (41 machine-checked declarations across 4 modules, kernel trust level 0):

- **Zero-Sum Pairwise Masking (`ZeroSumMasking.lean`)**: Skew-symmetric PRF share masking, exact committee-wide cancellation, and `(t - 1)`-corruption one-time-pad share privacy bijection.
- **Cleared-Denominator Shamir Aggregation (`ClearedLagrange.lean`)**: Vandermonde-scaled Lagrange identities and partial-response sum consistency without ring division.
- **Centered `dropBits` Rounding (`RoundingVerification.lean`)**: Shifted Euclidean rounding decomposition, residual bounds, and triangle-inequality verification slack.
- **2-Special-Soundness Extraction (`SpecialSoundness.lean`)**: Relaxed Module-SIS witness extraction and ephemeral state-freshness necessity.

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Pairwise skew-symmetric PRF share masks, exact cancellation, and pad bijection | `pairwiseMask_diag`, `pairwiseMask_skew`, `pairwiseMask_of_symm`, `pairwiseMask_neg`, `pairwiseMask_add`, `pairwiseMask_sum_zero`, `rowMask_sum_skew`, `masked_share_sum_exact`, `maskedShare_apply`, `maskedShare_sum_exact`, `one_time_pad_leftInverse`, `one_time_pad_rightInverse`, `one_time_pad_bijective` | [`ZeroSumMasking.lean`](VerifiedThresholdRaccoon/ZeroSumMasking.lean) |
| Cleared-denominator Shamir reconstruction & partial response aggregation | `linearShare_apply`, `quadraticShare_apply`, `threePointDelta_apply`, `linearShare_at_zero`, `quadraticShare_at_zero`, `two_party_cleared_lagrange`, `three_party_cleared_lagrange`, `scaled_secret_recovery_of_unit`, `scaled_combination_mul`, `sum_const_mul`, `threshold_partial_response_sum`, `threshold_partial_response_sum_delta` | [`ClearedLagrange.lean`](VerifiedThresholdRaccoon/ClearedLagrange.lean) |
| Centered `dropBits` rounding error bounds & verification norm slack | `roundShift_apply`, `roundErr_apply`, `roundShift_decomp`, `roundErr_eq_emod_sub`, `roundErr_centered_bounds`, `roundErr_abs_le`, `roundShift_seventeen`, `roundShift_sum_seventeen`, `aggregate_before_round_noncommutative`, `verification_slack_triangle` | [`RoundingVerification.lean`](VerifiedThresholdRaccoon/RoundingVerification.lean) |
| 2-challenge relaxed Module-SIS extraction & ephemeral state-freshness necessity | `traccoonModulus_apply`, `traccoon_modulus_properties`, `relaxed_sis_two_challenge_extract`, `extracted_sis_shortness`, `response_diff_factors`, `ephemeral_reuse_key_leak` | [`SpecialSoundness.lean`](VerifiedThresholdRaccoon/SpecialSoundness.lean) |

Total machine-checked declarations audited: **41** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Specification Nuances Found & Formalization Refinements

During mechanization, three subtle gaps in informal proofs were identified and resolved:

1. **2-torsion assumption & diagonal side-conditions in zero-sum masking (`ZeroSumMasking.lean`)**: Standard informal arguments deduce `∑_{i,j ∈ S} m_{i,j} = 0` from `m_{i,j} = -m_{j,i}` via `2 Σ = 0 => Σ = 0` (implicitly assuming `2` is not a zero divisor) and separately require `m_{i,i} = 0`.
   - **Our refinement**: We construct `pairwiseMask prf i j := prf i j - prf j i` over an *arbitrary* additive abelian group `AddCommGroup M` and prove `pairwiseMask_sum_zero` purely via `Finset.sum_sub_distrib` and index transposition (`Finset.sum_comm`), removing all characteristic/2-torsion assumptions and discharging `m_{i,i} = 0` automatically (`pairwiseMask_diag`).
2. **Half-open tie-breaking asymmetry & non-commutativity of `dropBits` (`RoundingVerification.lean`)**: Informal bounds write symmetric intervals `[-2^(ν-1), 2^(ν-1)]` and treat rounding loosely alongside summation.
   - **Our refinement**: We prove the exact half-open interval `-H ≤ roundErr x H ∧ roundErr x H < H` (`roundErr_centered_bounds`, `H = 2^(ν-1)`) induced by upward midpoint tie-breaking, and formally prove non-commutativity with addition (`aggregate_before_round_noncommutative`), enforcing that modular share aggregation strictly precedes `dropBits`.
3. **Uninvertible Lagrange denominators in cyclotomic rings (`ClearedLagrange.lean`)**: Because node-index differences need not be units in general polynomial rings `R_q`, we formalize cleared-denominator Vandermonde-scaled reconstruction (`two_party_cleared_lagrange`, `three_party_cleared_lagrange`, `threshold_partial_response_sum_delta`) and isolate invertibility into a single explicit unit witness (`scaled_secret_recovery_of_unit`).

## Scope

This repository mechanizes the algebraic masking invariants, cleared-denominator threshold reconstruction, rounding error bounds, and 2-special-soundness Module-SIS extraction of Threshold Raccoon. Rényi-divergence flooding bounds, PRF pseudorandomness, and QROM/ROM unforgeability reductions remain analytical assumptions outside this formalization.

## Axiom Audit

[`VerifiedThresholdRaccoon/Audit/Axioms.lean`](VerifiedThresholdRaccoon/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedThresholdRaccoon/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_traccoon,
  author       = {Xu, Hao},
  title        = {{Verified Threshold Raccoon}: A {Lean~4} Formalization of Zero-Sum Masking, Rounding, and Extraction for {Threshold Raccoon}},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-threshold-raccoon}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Threshold Raccoon: Practical Threshold Signatures from Standard Lattice Assumptions* by Rafael del Pino, Shuichi Katsumata, Mary Maller, Fabrice Mouhartem, Thomas Prest, and Markku-Juhani O. Saarinen (EUROCRYPT 2024, [IACR ePrint 2024/184](https://eprint.iacr.org/2024/184)). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
