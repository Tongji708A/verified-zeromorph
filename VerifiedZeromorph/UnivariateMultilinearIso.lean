import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring

open Finset BigOperators

namespace VerifiedZeromorph.UnivariateMultilinearIso

/-!
Zeromorph's canonical map sends a length-`N` table to `∑ i, table i * X ^ i`.
At `0` only the constant term remains; at `1` the value is the sum of the table.
-/

variable {R : Type*} [CommRing R]

theorem mul_sum_aux {ι : Type*} [DecidableEq ι] (s : Finset ι) (c : R) (f : ι → R) :
    ∑ i ∈ s, c * f i = c * ∑ i ∈ s, f i := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, mul_add]

/-- Canonical linear map from a finite coefficient table to a univariate value. -/
def uniMap {N : ℕ} (table : Fin N → R) (X : R) : R :=
  ∑ i : Fin N, table i * X ^ (i : ℕ)

/-- Explicit degree-`< 4` polynomial, the length-`4` case of `uniMap`. -/
def uniMap4 (a0 a1 a2 a3 X : R) : R :=
  a0 + a1 * X + a2 * X ^ 2 + a3 * X ^ 3

theorem uniMap_zero {N : ℕ} (X : R) :
    uniMap (fun _ : Fin N => (0 : R)) X = 0 := by
  unfold uniMap
  simp

theorem uniMap_add {N : ℕ} (t1 t2 : Fin N → R) (X : R) :
    uniMap (fun i => t1 i + t2 i) X = uniMap t1 X + uniMap t2 X := by
  unfold uniMap
  simp [add_mul, Finset.sum_add_distrib]

theorem uniMap_smul {N : ℕ} (c : R) (t : Fin N → R) (X : R) :
    uniMap (fun i => c * t i) X = c * uniMap t X := by
  unfold uniMap
  have hpow : ∀ i : Fin N, c * t i * X ^ (i : ℕ) = c * (t i * X ^ (i : ℕ)) := by
    intro i
    rw [mul_assoc]
  simp_rw [hpow]
  exact mul_sum_aux univ c fun i => t i * X ^ (i : ℕ)

theorem uniMap_at_zero {N : ℕ} (hN : 0 < N) (table : Fin N → R) :
    uniMap table 0 = table ⟨0, hN⟩ := by
  unfold uniMap
  rw [Finset.sum_eq_single (⟨0, hN⟩ : Fin N)]
  · simp [pow_zero]
  · intro b _ hb
    have hb0 : (b : ℕ) ≠ 0 := by
      intro h
      apply hb
      exact Fin.ext h
    simp [zero_pow hb0]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

theorem uniMap4_at_zero (a0 a1 a2 a3 : R) : uniMap4 a0 a1 a2 a3 0 = a0 := by
  unfold uniMap4
  simp

theorem uniMap4_at_one (a0 a1 a2 a3 : R) :
    uniMap4 a0 a1 a2 a3 1 = a0 + a1 + a2 + a3 := by
  unfold uniMap4
  simp

/-- Positive length: `uniMap` at `0` is the constant term. For `N = 4`,
`uniMap4` at `0` is `a0` and at `1` is the hypercube sum `a0 + a1 + a2 + a3`. -/
theorem uniMap_eval_at_zero :
    (∀ {N : ℕ} (hN : 0 < N) (table : Fin N → R), uniMap table 0 = table ⟨0, hN⟩) ∧
      (∀ a0 a1 a2 a3 : R,
        uniMap4 a0 a1 a2 a3 0 = a0 ∧ uniMap4 a0 a1 a2 a3 1 = a0 + a1 + a2 + a3) :=
  ⟨uniMap_at_zero, fun a0 a1 a2 a3 => ⟨uniMap4_at_zero a0 a1 a2 a3, uniMap4_at_one a0 a1 a2 a3⟩⟩

/-- Multilinear extension of four hypercube evaluations in two variables. -/
def mle2 (v00 v10 v01 v11 x0 x1 : R) : R :=
  v00 * (1 - x0) * (1 - x1) + v10 * x0 * (1 - x1) +
    v01 * (1 - x0) * x1 + v11 * x0 * x1

theorem mle2_hypercube_basis_eval (v00 v10 v01 v11 : R) :
    mle2 v00 v10 v01 v11 0 0 = v00 ∧ mle2 v00 v10 v01 v11 1 0 = v10 ∧
      mle2 v00 v10 v01 v11 0 1 = v01 ∧ mle2 v00 v10 v01 v11 1 1 = v11 := by
  unfold mle2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp

end VerifiedZeromorph.UnivariateMultilinearIso
