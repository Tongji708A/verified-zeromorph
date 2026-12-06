import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

open Finset BigOperators

namespace VerifiedZeromorph.BatchedDegreeCheck

/-!
Univariate degree-bound shift and Vandermonde evaluation batching for Zeromorph
(ePrint 2023/917). A common power of `X` distributes over a linear combination,
a KZG opening linearizes to the claimed evaluation, and two or three claims
at distinct challenge points force every coefficient of a low-degree remainder
to vanish.
-/

variable {R : Type*} [CommRing R]

/-- Multiplying by `X ^ shift` is a ring homomorphism on a two-term combination. -/
theorem degree_shift_mul_hom (X α : R) (shift : ℕ) (P1 P2 : R → R) :
    X ^ shift * (P1 X + α * P2 X) =
      X ^ shift * P1 X + α * (X ^ shift * P2 X) := by
  ring

/-- The same shift factors out of a two-point coefficient sum. -/
theorem degree_shift_two_point_sum (X : R) (shift : ℕ) (c0 c1 : R) :
    X ^ shift * ∑ i ∈ ({0, 1} : Finset ℕ), (if i = 0 then c0 else c1) * X ^ i =
      ∑ i ∈ ({0, 1} : Finset ℕ), (if i = 0 then c0 else c1) * X ^ (shift + i) := by
  have hne : (0 : ℕ) ≠ 1 := by decide
  rw [Finset.sum_pair hne, Finset.sum_pair hne]
  simp
  ring

/-- Subtracting the linearization witness recovers the opened evaluation. -/
theorem kzg_linearization_remainder (Z_x y x z W : R)
    (h : Z_x - y = (x - z) * W) :
    Z_x - (x - z) * W = y := by
  calc
    Z_x - (x - z) * W = Z_x - (Z_x - y) := by rw [← h]
    _ = y := by ring

/-- A unit difference of two challenge points kills a degree-`< 2` combination. -/
theorem zeromorph_two_claim_batch_sound
    (c0 c1 α1 α2 inv : R)
    (h1 : c0 + α1 * c1 = 0)
    (h2 : c0 + α2 * c1 = 0)
    (hinv : inv * (α1 - α2) = 1) :
    c1 = 0 ∧ c0 = 0 := by
  have hc1 : c1 = 0 := by
    calc
      c1 = inv * ((α1 - α2) * c1) := by rw [← mul_assoc, hinv, one_mul]
      _ = inv * ((c0 + α1 * c1) - (c0 + α2 * c1)) := by ring
      _ = inv * (0 - 0) := by rw [h1, h2]
      _ = 0 := by ring
  refine ⟨hc1, ?_⟩
  calc
    c0 = (c0 + α1 * c1) - α1 * c1 := by ring
    _ = 0 - α1 * 0 := by rw [h1, hc1]
    _ = 0 := by ring

/-- First divided difference of two quadratic claims. -/
theorem vandermonde_row_difference
    (c0 c1 c2 α β u : R)
    (hα : c0 + α * c1 + α ^ 2 * c2 = 0)
    (hβ : c0 + β * c1 + β ^ 2 * c2 = 0)
    (hu : u * (β - α) = 1) :
    c1 + (α + β) * c2 = 0 := by
  calc
    c1 + (α + β) * c2
        = u * ((β - α) * (c1 + (α + β) * c2)) := by
          rw [← mul_assoc, hu, one_mul]
    _ = u * ((c0 + β * c1 + β ^ 2 * c2) - (c0 + α * c1 + α ^ 2 * c2)) := by ring
    _ = u * (0 - 0) := by rw [hβ, hα]
    _ = 0 := by ring

/-- Three distinct challenges extract every coefficient of a quadratic claim. -/
theorem zeromorph_three_claim_batch_sound
    (c0 c1 c2 α0 α1 α2 u01 u02 u12 : R)
    (h0 : c0 + α0 * c1 + α0 ^ 2 * c2 = 0)
    (h1 : c0 + α1 * c1 + α1 ^ 2 * c2 = 0)
    (h2 : c0 + α2 * c1 + α2 ^ 2 * c2 = 0)
    (hu01 : u01 * (α1 - α0) = 1)
    (hu02 : u02 * (α2 - α0) = 1)
    (hu12 : u12 * (α2 - α1) = 1) :
    c2 = 0 ∧ c1 = 0 ∧ c0 = 0 := by
  have d01 := vandermonde_row_difference c0 c1 c2 α0 α1 u01 h0 h1 hu01
  have d02 := vandermonde_row_difference c0 c1 c2 α0 α2 u02 h0 h2 hu02
  have hc2 : c2 = 0 := by
    calc
      c2 = u12 * ((α2 - α1) * c2) := by rw [← mul_assoc, hu12, one_mul]
      _ = u12 * ((c1 + (α0 + α2) * c2) - (c1 + (α0 + α1) * c2)) := by ring
      _ = u12 * (0 - 0) := by rw [d02, d01]
      _ = 0 := by ring
  have hc1 : c1 = 0 := by
    calc
      c1 = (c1 + (α0 + α1) * c2) - (α0 + α1) * c2 := by ring
      _ = 0 - (α0 + α1) * 0 := by rw [d01, hc2]
      _ = 0 := by ring
  refine ⟨hc2, hc1, ?_⟩
  calc
    c0 = (c0 + α0 * c1 + α0 ^ 2 * c2) - α0 * c1 - α0 ^ 2 * c2 := by ring
    _ = 0 - α0 * 0 - α0 ^ 2 * 0 := by rw [h0, hc1, hc2]
    _ = 0 := by ring

end VerifiedZeromorph.BatchedDegreeCheck
