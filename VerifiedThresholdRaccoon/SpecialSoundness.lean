import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Finset BigOperators

namespace VerifiedThresholdRaccoon

/-- Public Threshold Raccoon modulus.
This is the odd prime `q` used by the scheme parameters. -/
def traccoonModulus : ℕ := 549824583172097

theorem traccoonModulus_apply :
    traccoonModulus = 549824583172097 :=
  rfl

/-- `q` sits above `2^48` and is odd, so `2` is a unit modulo `q`. -/
theorem traccoon_modulus_properties :
    traccoonModulus > 2 ^ 48 ∧ traccoonModulus % 2 = 1 := by
  decide

/-- Subtracting two accepting transcripts cancels the scaled commitment `w_scaled`.
The resulting relation is a relaxed Module-SIS instance in the response difference
`z1 - z2`, the challenge difference `c1 - c2`, and the noise difference `e1 - e2`. -/
theorem relaxed_sis_two_challenge_extract {R : Type*} [CommRing R] {n : ℕ}
    (A z1 z2 : Fin n → R) (c1 c2 t w_scaled e1 e2 : R)
    (h1 : (∑ j : Fin n, A j * z1 j) - c1 * t = w_scaled + e1)
    (h2 : (∑ j : Fin n, A j * z2 j) - c2 * t = w_scaled + e2) :
    (∑ j : Fin n, A j * (z1 j - z2 j)) - (c1 - c2) * t = e1 - e2 := by
  have hmul :
      ∑ j : Fin n, A j * (z1 j - z2 j) =
        ∑ j : Fin n, (A j * z1 j - A j * z2 j) := by
    refine Finset.sum_congr rfl ?_
    intro j _
    ring
  have hsplit :=
    Finset.sum_sub_distrib (s := (Finset.univ : Finset (Fin n)))
      (f := fun j => A j * z1 j) (g := fun j => A j * z2 j)
  calc
    (∑ j : Fin n, A j * (z1 j - z2 j)) - (c1 - c2) * t
        = ((∑ j : Fin n, A j * z1 j) - ∑ j : Fin n, A j * z2 j) - (c1 * t - c2 * t) := by
            rw [hmul, hsplit]
            ring
    _ = ((∑ j : Fin n, A j * z1 j) - c1 * t) -
          ((∑ j : Fin n, A j * z2 j) - c2 * t) := by
            ring
    _ = (w_scaled + e1) - (w_scaled + e2) := by
            rw [h1, h2]
    _ = e1 - e2 := by
            ring

/-- Absolute bounds double when two short vectors are subtracted. -/
theorem extracted_sis_shortness (z1 z2 e1 e2 Bz Be : ℤ)
    (hz1 : |z1| ≤ Bz) (hz2 : |z2| ≤ Bz) (he1 : |e1| ≤ Be) (he2 : |e2| ≤ Be) :
    |z1 - z2| ≤ 2 * Bz ∧ |e1 - e2| ≤ 2 * Be := by
  constructor
  · have htri : |z1 + -z2| ≤ |z1| + |-z2| := abs_add_le z1 (-z2)
    have hsub : |z1 - z2| ≤ |z1| + |z2| := by
      simpa [sub_eq_add_neg, abs_neg] using htri
    linarith
  · have htri : |e1 + -e2| ≤ |e1| + |-e2| := abs_add_le e1 (-e2)
    have hsub : |e1 - e2| ≤ |e1| + |e2| := by
      simpa [sub_eq_add_neg, abs_neg] using htri
    linarith

/-- Reusing one ephemeral mask `r` across two challenges opens the secret. -/
theorem response_diff_factors {R : Type*} [CommRing R] (z1 z2 r c1 c2 s : R)
    (hz1 : z1 = r + c1 * s) (hz2 : z2 = r + c2 * s) :
    z1 - z2 = (c1 - c2) * s := by
  rw [hz1, hz2]
  ring

/-- If `c1 - c2` is multiplied by a two-sided inverse, the secret is the
scaled response gap `inv * (z1 - z2)`. -/
theorem ephemeral_reuse_key_leak {R : Type*} [CommRing R]
    (z1 z2 r c1 c2 s inv : R)
    (hz1 : z1 = r + c1 * s) (hz2 : z2 = r + c2 * s)
    (hinv : inv * (c1 - c2) = 1) :
    s = inv * (z1 - z2) := by
  have hdiff : z1 - z2 = (c1 - c2) * s := response_diff_factors z1 z2 r c1 c2 s hz1 hz2
  calc
    s = (inv * (c1 - c2)) * s := by
          rw [hinv, one_mul]
    _ = inv * ((c1 - c2) * s) := by
          rw [mul_assoc]
    _ = inv * (z1 - z2) := by
          rw [← hdiff]

end VerifiedThresholdRaccoon
