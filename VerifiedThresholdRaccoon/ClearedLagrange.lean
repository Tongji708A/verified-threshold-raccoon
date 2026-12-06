import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Ring.Prod
import Mathlib.Tactic.Ring

open Finset BigOperators

namespace VerifiedThresholdRaccoon

variable {ι R : Type*} [CommRing R]

/-- Degree-one Shamir share `f x = s + a1 * x`. -/
def linearShare (s a1 x : R) : R :=
  s + a1 * x

/-- Degree-two Shamir share `f x = s + a1 * x + a2 * x ^ 2`. -/
def quadraticShare (s a1 a2 x : R) : R :=
  s + a1 * x + a2 * x ^ 2

/-- Cleared three-point denominator
`Δ = (x1 - x0) * (x2 - x0) * (x2 - x1)`. -/
def threePointDelta (x0 x1 x2 : R) : R :=
  (x1 - x0) * (x2 - x0) * (x2 - x1)

theorem linearShare_apply (s a1 x : R) :
    linearShare s a1 x = s + a1 * x :=
  rfl

theorem quadraticShare_apply (s a1 a2 x : R) :
    quadraticShare s a1 a2 x = s + a1 * x + a2 * x ^ 2 :=
  rfl

theorem threePointDelta_apply (x0 x1 x2 : R) :
    threePointDelta x0 x1 x2 = (x1 - x0) * (x2 - x0) * (x2 - x1) :=
  rfl

/-- Evaluation at zero returns the secret for a degree-one share. -/
theorem linearShare_at_zero (s a1 : R) :
    linearShare s a1 0 = s := by
  rw [linearShare_apply, mul_zero, add_zero]

/-- Evaluation at zero returns the secret for a degree-two share. -/
theorem quadraticShare_at_zero (s a1 a2 : R) :
    quadraticShare s a1 a2 0 = s := by
  rw [quadraticShare_apply, mul_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, add_zero]

/-- Two-party cleared Lagrange identity. The linear coefficient cancels, and the
secret is scaled by the point difference `x2 - x1`. -/
theorem two_party_cleared_lagrange (s a1 x1 x2 : R) :
    x2 * linearShare s a1 x1 - x1 * linearShare s a1 x2 = (x2 - x1) * s := by
  simp only [linearShare_apply]
  ring

/-- Three-party cleared Lagrange identity. Both higher coefficients cancel, and
the secret is scaled by `Δ = (x1 - x0) * (x2 - x0) * (x2 - x1)`. -/
theorem three_party_cleared_lagrange (s a1 a2 x0 x1 x2 : R) :
    x1 * x2 * (x2 - x1) * quadraticShare s a1 a2 x0
      - x0 * x2 * (x2 - x0) * quadraticShare s a1 a2 x1
      + x0 * x1 * (x1 - x0) * quadraticShare s a1 a2 x2
      = threePointDelta x0 x1 x2 * s := by
  simp only [quadraticShare_apply, threePointDelta_apply]
  ring

/-- A left inverse of the cleared denominator recovers the secret from `Δ * s`. -/
theorem scaled_secret_recovery_of_unit {inv Δ s comb : R}
    (hinv : inv * Δ = 1) (hcomb : comb = Δ * s) :
    inv * comb = s := by
  rw [hcomb, ← mul_assoc, hinv, one_mul]

/-- Scaling a cleared combination by a public challenge. -/
theorem scaled_combination_mul (c Δ s : R) :
    c * (Δ * s) = (c * Δ) * s := by
  rw [mul_assoc]

/-- A constant factor passes through a finite sum in a commutative ring. -/
theorem sum_const_mul (S : Finset ι) (f : ι → R) (c : R) :
    ∑ i ∈ S, c * f i = c * ∑ i ∈ S, f i := by
  classical
  refine Finset.induction_on S ?_ ?_
  · simp [Finset.sum_empty]
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, mul_add]

/-- Sum of partial responses. Each `z i` is a mask plus a public multiple of a
weighted share. The mask sum matches `∑ w`, and the weighted shares sum to `Δ * s`. -/
theorem threshold_partial_response_sum
    (S : Finset ι) (z r w lam s_share : ι → R) (c Δ s : R)
    (hz : ∀ i ∈ S, z i = r i + c * (lam i * s_share i))
    (hw : ∑ i ∈ S, w i = ∑ i ∈ S, r i)
    (hlam : ∑ i ∈ S, lam i * s_share i = Δ * s) :
    ∑ i ∈ S, z i = (∑ i ∈ S, w i) + c * (Δ * s) := by
  have hzsum :
      ∑ i ∈ S, z i = ∑ i ∈ S, (r i + c * (lam i * s_share i)) :=
    Finset.sum_congr rfl hz
  rw [hzsum, Finset.sum_add_distrib, sum_const_mul, hlam, hw]

/-- The same identity after the cleared denominator is replaced by its definition. -/
theorem threshold_partial_response_sum_delta
    (S : Finset ι) (z r w lam s_share : ι → R) (c s x0 x1 x2 : R)
    (hz : ∀ i ∈ S, z i = r i + c * (lam i * s_share i))
    (hw : ∑ i ∈ S, w i = ∑ i ∈ S, r i)
    (hlam : ∑ i ∈ S, lam i * s_share i = threePointDelta x0 x1 x2 * s) :
    ∑ i ∈ S, z i = (∑ i ∈ S, w i) + c * (threePointDelta x0 x1 x2 * s) :=
  threshold_partial_response_sum S z r w lam s_share c (threePointDelta x0 x1 x2) s hz hw hlam

end VerifiedThresholdRaccoon
