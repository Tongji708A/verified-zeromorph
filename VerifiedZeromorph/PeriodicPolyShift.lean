import Mathlib.Tactic.Ring

namespace VerifiedZeromorph.PeriodicPolyShift

/-! Periodic polynomials `Φ_k` (ePrint 2023/917, Section 3) and the univariate identity. -/

variable {R : Type*} [CommRing R]

/-- `Φ_0` for `n = 2`: `1 + X + X^2 + X^3`. -/
def phi2_0 (X : R) : R :=
  1 + X + X ^ 2 + X ^ 3

/-- `Φ_1` for `n = 2`: `1 + X^2`. -/
def phi2_1 (X : R) : R :=
  1 + X ^ 2

/-- `Φ_2` for `n = 2`: the constant `1`. -/
def phi2_2 (_X : R) : R :=
  1

/-- `Φ_0` for `n = 3`: sum of `X^i` for `i < 8`. -/
def phi3_0 (X : R) : R :=
  1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7

/-- `Φ_1` for `n = 3`: `1 + X^2 + X^4 + X^6`. -/
def phi3_1 (X : R) : R :=
  1 + X ^ 2 + X ^ 4 + X ^ 6

/-- `Φ_2` for `n = 3`: `1 + X^4`. -/
def phi3_2 (X : R) : R :=
  1 + X ^ 4

/-- `Φ_3` for `n = 3`: the constant `1`. -/
def phi3_3 (_X : R) : R :=
  1

/-- `(X - 1) * Φ_0 = (X^2 - 1) * Φ_1 = X^4 - 1` when `n = 2`. -/
theorem phi2_cyclotomic_telescoping (X : R) :
    (X - 1) * phi2_0 X = X ^ 4 - 1 ∧ (X ^ 2 - 1) * phi2_1 X = X ^ 4 - 1 := by
  unfold phi2_0 phi2_1
  constructor <;> ring

/-- `(X^{2^k} - 1) * Φ_k(X) = X^8 - 1` for `k = 0, 1, 2` when `n = 3`. -/
theorem phi3_cyclotomic_telescoping (X : R) :
    (X - 1) * phi3_0 X = X ^ 8 - 1 ∧
      (X ^ 2 - 1) * phi3_1 X = X ^ 8 - 1 ∧
        (X ^ 4 - 1) * phi3_2 X = X ^ 8 - 1 := by
  unfold phi3_0 phi3_1 phi3_2
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- Univariate encoding of a length-4 hypercube table, little-endian in the bits. -/
def Uf2 (v00 v10 v01 v11 X : R) : R :=
  v00 + v10 * X + v01 * X ^ 2 + v11 * X ^ 3

/-- Multilinear evaluation of the length-4 table at `(u0, u1)`. -/
def vEval2 (v00 v10 v01 v11 u0 u1 : R) : R :=
  v00 * (1 - u0) * (1 - u1) + v10 * u0 * (1 - u1) +
    v01 * (1 - u0) * u1 + v11 * u0 * u1

/-- Degree-`< 1` encoding of the first Zeromorph quotient (`n = 2`). -/
def Uq2_0 (v00 v10 v01 v11 u1 : R) : R :=
  (v10 - v00) * (1 - u1) + (v11 - v01) * u1

/-- Degree-`< 2` encoding of the second Zeromorph quotient (`n = 2`). -/
def Uq2_1 (v00 v10 v01 v11 X : R) : R :=
  (v01 - v00) + (v11 - v10) * X

/-- Zeromorph univariate identity for `n = 2` (`2^2 = 4`). -/
theorem zeromorph_univariate_identity_n2
    (v00 v10 v01 v11 u0 u1 X : R) :
    Uf2 v00 v10 v01 v11 X - vEval2 v00 v10 v01 v11 u0 u1 * phi2_0 X =
      (X * phi2_1 X - u0 * phi2_0 X) * Uq2_0 v00 v10 v01 v11 u1 +
        (X ^ 2 * phi2_2 X - u1 * phi2_1 X) * Uq2_1 v00 v10 v01 v11 X := by
  unfold Uf2 vEval2 Uq2_0 Uq2_1 phi2_0 phi2_1 phi2_2
  ring

/-- Univariate encoding of a length-8 hypercube table. Bit `i` has weight `2^i`. -/
def Uf3 (v000 v100 v010 v110 v001 v101 v011 v111 X : R) : R :=
  v000 + v100 * X + v010 * X ^ 2 + v110 * X ^ 3 +
    v001 * X ^ 4 + v101 * X ^ 5 + v011 * X ^ 6 + v111 * X ^ 7

/-- Multilinear evaluation of the length-8 table at `(u0, u1, u2)`. -/
def vEval3 (v000 v100 v010 v110 v001 v101 v011 v111 u0 u1 u2 : R) : R :=
  v000 * (1 - u0) * (1 - u1) * (1 - u2) + v100 * u0 * (1 - u1) * (1 - u2) +
    v010 * (1 - u0) * u1 * (1 - u2) + v110 * u0 * u1 * (1 - u2) +
    v001 * (1 - u0) * (1 - u1) * u2 + v101 * u0 * (1 - u1) * u2 +
    v011 * (1 - u0) * u1 * u2 + v111 * u0 * u1 * u2

/-- Degree-`< 1` quotient: fold bits 1 and 2 onto the challenge point. -/
def Uq3_0 (v000 v100 v010 v110 v001 v101 v011 v111 u1 u2 : R) : R :=
  let w00 := v000 * (1 - u2) + v001 * u2
  let w10 := v100 * (1 - u2) + v101 * u2
  let w01 := v010 * (1 - u2) + v011 * u2
  let w11 := v110 * (1 - u2) + v111 * u2
  (w10 - w00) * (1 - u1) + (w11 - w01) * u1

/-- Degree-`< 2` quotient: fold bit 2, then difference along bit 1. -/
def Uq3_1 (v000 v100 v010 v110 v001 v101 v011 v111 u2 X : R) : R :=
  let w00 := v000 * (1 - u2) + v001 * u2
  let w10 := v100 * (1 - u2) + v101 * u2
  let w01 := v010 * (1 - u2) + v011 * u2
  let w11 := v110 * (1 - u2) + v111 * u2
  (w01 - w00) + (w11 - w10) * X

/-- Degree-`< 4` quotient: difference table along bit 2. -/
def Uq3_2 (v000 v100 v010 v110 v001 v101 v011 v111 X : R) : R :=
  (v001 - v000) + (v101 - v100) * X + (v011 - v010) * X ^ 2 + (v111 - v110) * X ^ 3

/-- Zeromorph univariate identity for `n = 3` (`2^3 = 8`). -/
theorem zeromorph_univariate_identity_n3
    (v000 v100 v010 v110 v001 v101 v011 v111 u0 u1 u2 X : R) :
    Uf3 v000 v100 v010 v110 v001 v101 v011 v111 X -
        vEval3 v000 v100 v010 v110 v001 v101 v011 v111 u0 u1 u2 * phi3_0 X =
      (X * phi3_1 X - u0 * phi3_0 X) *
          Uq3_0 v000 v100 v010 v110 v001 v101 v011 v111 u1 u2 +
        (X ^ 2 * phi3_2 X - u1 * phi3_1 X) *
          Uq3_1 v000 v100 v010 v110 v001 v101 v011 v111 u2 X +
        (X ^ 4 * phi3_3 X - u2 * phi3_2 X) *
          Uq3_2 v000 v100 v010 v110 v001 v101 v011 v111 X := by
  unfold Uf3 vEval3 Uq3_0 Uq3_1 Uq3_2 phi3_0 phi3_1 phi3_2 phi3_3
  ring

end VerifiedZeromorph.PeriodicPolyShift
