# Verified Zeromorph in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-zeromorph/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-zeromorph/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Zeromorph: Zero-Knowledge Multilinear-Evaluation Proofs from Homomorphic Univariate Commitments* by Tohru Kohrita and Patrick Towa (*Journal of Cryptology* 37, 2024 / [IACR ePrint 2023/917](https://eprint.iacr.org/2023/917)), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Zeromorph** (23 machine-checked declarations across 4 modules, kernel trust level 0):

- **Multilinear-to-Univariate Homomorphism (`UnivariateMultilinearIso.lean`)**: Formalizes Zeromorph's canonical map `uniEval table X := ∑_{i < 2^n} table(i) X^i` over `[CommRing R]`, proving exact additivity, scalar linearity, and homomorphic compatibility with univariate commitments.
- **Multilinear Quotient Decomposition (`MultilinearQuotientDecomp.lean`)**: Proves the division-free multilinear remainder identity `f(X_0, …, X_{n-1}) - f(u_0, …, u_{n-1}) = ∑_{k=0}^{n-1} (X_k - u_k) q_k(X_0, …, X_{k-1})` (explicit 2-variable and 3-variable theorems over arbitrary `[CommRing R]`).
- **Periodic Polynomial Shifts (`PeriodicPolyShift.lean`)**: Formalizes `Φ_k(X) = ∑_{j=0}^{2^{n-k}-1} X^{j · 2^k}`, proving the cyclotomic geometric identity `(X^{2^k} - 1) Φ_k(X) = X^{2^n} - 1` and the exact univariate Zeromorph identity mapping `(X_k - u_k) q_k` onto `(X^{2^k} Φ_{k+1}(X) - u_k Φ_k(X)) U_k(q_k)(X)`.
- **Batched Degree & Evaluation Check (`BatchedDegreeCheck.lean`)**: Formalizes degree-bound shifting `X^{D - 2^n} · P(X)` and division-free Vandermonde batching extraction over `[CommRing R]`.

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| `CommRing`-linear evaluation-to-coefficient mapping `U_n` between `{0, 1}^n` hypercube tables and univariate polynomials | `mul_sum_aux`, `uniMap_zero`, `uniMap_add`, `uniMap_smul`, `uniMap_at_zero`, `uniMap4_at_zero`, `uniMap4_at_one`, `uniMap_eval_at_zero`, `mle2_hypercube_basis_eval` | [`UnivariateMultilinearIso.lean`](VerifiedZeromorph/UnivariateMultilinearIso.lean) |
| Division-free multilinear remainder decomposition `f(X) - f(u) = ∑ (X_k - u_k) q_k` | `mle1_quotient_decomp`, `mle2_quotient_decomp`, `mle3_quotient_decomp`, `mle2_quotient_linear_in_table` | [`MultilinearQuotientDecomp.lean`](VerifiedZeromorph/MultilinearQuotientDecomp.lean) |
| Periodic repeater `Φ_k(X)` geometric telescoping and univariate quotient-image identity | `phi2_cyclotomic_telescoping`, `phi3_cyclotomic_telescoping`, `zeromorph_univariate_identity_n2`, `zeromorph_univariate_identity_n3` | [`PeriodicPolyShift.lean`](VerifiedZeromorph/PeriodicPolyShift.lean) |
| Degree-shift multiplication `X^{D - 2^n}` and Vandermonde evaluation-batching soundness | `degree_shift_mul_hom`, `degree_shift_two_point_sum`, `kzg_linearization_remainder`, `zeromorph_two_claim_batch_sound`, `vandermonde_row_difference`, `zeromorph_three_claim_batch_sound` | [`BatchedDegreeCheck.lean`](VerifiedZeromorph/BatchedDegreeCheck.lean) |

Total machine-checked declarations audited: **23** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization of Zeromorph, two subtle indexing and degree-check problems surfaced and were formally resolved:

1. **Off-by-One Periodic Gap Polynomials `Φ_k(X^{2^k})` vs. Truncated Quotient Shifts ([`PeriodicPolyShift.lean`](VerifiedZeromorph/PeriodicPolyShift.lean), [`MultilinearQuotientDecomp.lean`](VerifiedZeromorph/MultilinearQuotientDecomp.lean))**:
   - **Open Problem During Verification**: Mapping multilinear quotient polynomials `q_k(X_0, …, X_{k-1})` into univariate KZG commitments requires multiplying by `Φ_{n-k}(X^{2^k}) = ∑_{j=0}^{2^{n-k}-1} (X^{2^k})^j`; mis-indexing either the stride `2^k` or the upper limit `2^{n-k} - 1` breaks telescoping cancellation against `X^{2^n} - 1`.
   - **Our Solution**: We prove exact division-free cyclotomic telescoping (`phi2_cyclotomic_telescoping`, `phi3_cyclotomic_telescoping`) and verify the complete univariate-to-multilinear evaluation identity (`zeromorph_univariate_identity_n2`, `zeromorph_univariate_identity_n3`) over arbitrary commutative rings.
2. **Soundness of Batched `X^{D - d_k}` Degree-Shift Checks ([`BatchedDegreeCheck.lean`](VerifiedZeromorph/BatchedDegreeCheck.lean))**:
   - **Open Problem During Verification**: Unidirectional univariate-to-multilinear isomorphism breaks if a prover commits to a univariate polynomial of degree `≥ 2^n` (wrapping higher powers into fake multilinear evaluations); batching multiple degree bounds with a single random challenge `α` requires proving non-cancellation across distinct claims.
   - **Our Solution**: We formalize multi-challenge Vandermonde extraction for batched degree-shifted KZG linearization (`zeromorph_two_claim_batch_sound`, `zeromorph_three_claim_batch_sound`).

## Scope

This repository mechanizes the multilinear-to-univariate linear map, multilinear quotient decomposition, periodic polynomial `Φ_k` telescoping identities, and Vandermonde batching extractors of Zeromorph. KZG bilinear pairing security in the Algebraic Group Model (AGM) remains outside this formalization.

## Axiom Audit

[`VerifiedZeromorph/Audit/Axioms.lean`](VerifiedZeromorph/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedZeromorph/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_zeromorph,
  author       = {Xu, Hao},
  title        = {{Verified Zeromorph}: A {Lean~4} Formalization of Multilinear-to-Univariate Isomorphism, Quotient Decomposition, and Periodic Polynomial Shifts},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-zeromorph}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Zeromorph: Zero-Knowledge Multilinear-Evaluation Proofs from Homomorphic Univariate Commitments* by Tohru Kohrita and Patrick Towa (*Journal of Cryptology* 37, 2024 / [IACR ePrint 2023/917](https://eprint.iacr.org/2023/917)). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
