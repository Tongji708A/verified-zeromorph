import Mathlib.Tactic.Ring

namespace VerifiedZeromorph.MultilinearQuotientDecomp

/-!
Zeromorph Lemma 2.3: the multilinear extension over a commutative ring splits
the evaluation difference `f(x) - f(u)` into a sum of terms `(xᵢ - uᵢ) * qᵢ`,
where `qᵢ` is multilinear in the earlier `x`'s and the later `u`'s.
-/

variable {R : Type*} [CommRing R]

/-- Degree-1 multilinear extension of a two-point table. -/
def f1 (v0 v1 x0 : R) : R :=
  v0 * (1 - x0) + v1 * x0

/-- Quotient for `f1`: constant `v1 - v0`. -/
def f1Q0 (v0 v1 : R) : R :=
  v1 - v0

theorem mle1_quotient_decomp (v0 v1 x0 u0 : R) :
    f1 v0 v1 x0 - f1 v0 v1 u0 = (x0 - u0) * f1Q0 v0 v1 := by
  unfold f1 f1Q0
  ring

/-- Degree-2 multilinear extension on the square. -/
def mle2 (v00 v10 v01 v11 x0 x1 : R) : R :=
  v00 * (1 - x0) * (1 - x1) + v10 * x0 * (1 - x1) +
    v01 * (1 - x0) * x1 + v11 * x0 * x1

/-- Last-variable quotient. It depends only on `x0`. -/
def mle2Q1 (v00 v10 v01 v11 x0 : R) : R :=
  (v01 - v00) * (1 - x0) + (v11 - v10) * x0

/-- First-variable quotient at `x1 = u1` (a constant in `R`). -/
def mle2Q0 (v00 v10 v01 v11 u1 : R) : R :=
  (v10 - v00) * (1 - u1) + (v11 - v01) * u1

theorem mle2_quotient_decomp (v00 v10 v01 v11 x0 x1 u0 u1 : R) :
    mle2 v00 v10 v01 v11 x0 x1 - mle2 v00 v10 v01 v11 u0 u1 =
      (x0 - u0) * mle2Q0 v00 v10 v01 v11 u1 +
        (x1 - u1) * mle2Q1 v00 v10 v01 v11 x0 := by
  unfold mle2 mle2Q0 mle2Q1
  ring

/-- Degree-3 multilinear extension. Boolean arguments are coordinates in `{0,1}`. -/
def mle3 (v : Bool → Bool → Bool → R) (x0 x1 x2 : R) : R :=
  v false false false * (1 - x0) * (1 - x1) * (1 - x2) +
    v true false false * x0 * (1 - x1) * (1 - x2) +
    v false true false * (1 - x0) * x1 * (1 - x2) +
    v true true false * x0 * x1 * (1 - x2) +
    v false false true * (1 - x0) * (1 - x1) * x2 +
    v true false true * x0 * (1 - x1) * x2 +
    v false true true * (1 - x0) * x1 * x2 +
    v true true true * x0 * x1 * x2

/-- Quotient in `x2`. It depends only on `x0` and `x1`. -/
def mle3Q2 (v : Bool → Bool → Bool → R) (x0 x1 : R) : R :=
  (v false false true - v false false false) * (1 - x0) * (1 - x1) +
    (v true false true - v true false false) * x0 * (1 - x1) +
    (v false true true - v false true false) * (1 - x0) * x1 +
    (v true true true - v true true false) * x0 * x1

/-- Quotient in `x1`, with the last coordinate fixed at `x2 = u2`. -/
def mle3Q1 (v : Bool → Bool → Bool → R) (u2 x0 : R) : R :=
  let w (b0 b1 : Bool) : R := v b0 b1 false * (1 - u2) + v b0 b1 true * u2
  (w false true - w false false) * (1 - x0) + (w true true - w true false) * x0

/-- Quotient in `x0`, with `x1 = u1` and `x2 = u2`. -/
def mle3Q0 (v : Bool → Bool → Bool → R) (u1 u2 : R) : R :=
  let w (b0 b1 : Bool) : R := v b0 b1 false * (1 - u2) + v b0 b1 true * u2
  (w true false - w false false) * (1 - u1) + (w true true - w false true) * u1

theorem mle3_quotient_decomp (v : Bool → Bool → Bool → R) (x0 x1 x2 u0 u1 u2 : R) :
    mle3 v x0 x1 x2 - mle3 v u0 u1 u2 =
      (x0 - u0) * mle3Q0 v u1 u2 + (x1 - u1) * mle3Q1 v u2 x0 +
        (x2 - u2) * mle3Q2 v x0 x1 := by
  unfold mle3 mle3Q0 mle3Q1 mle3Q2
  ring

/-- Both degree-2 quotients are additive and `R`-homogeneous in the table. -/
theorem mle2_quotient_linear_in_table
    (c : R) (v00 v10 v01 v11 w00 w10 w01 w11 x0 u1 : R) :
    mle2Q1 (v00 + w00) (v10 + w10) (v01 + w01) (v11 + w11) x0 =
        mle2Q1 v00 v10 v01 v11 x0 + mle2Q1 w00 w10 w01 w11 x0 ∧
      mle2Q1 (c * v00) (c * v10) (c * v01) (c * v11) x0 =
        c * mle2Q1 v00 v10 v01 v11 x0 ∧
      mle2Q0 (v00 + w00) (v10 + w10) (v01 + w01) (v11 + w11) u1 =
        mle2Q0 v00 v10 v01 v11 u1 + mle2Q0 w00 w10 w01 w11 u1 ∧
      mle2Q0 (c * v00) (c * v10) (c * v01) (c * v11) u1 =
        c * mle2Q0 v00 v10 v01 v11 u1 := by
  unfold mle2Q0 mle2Q1
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

end VerifiedZeromorph.MultilinearQuotientDecomp
