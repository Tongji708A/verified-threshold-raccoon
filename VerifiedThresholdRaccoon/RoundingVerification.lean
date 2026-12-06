import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace VerifiedThresholdRaccoon

/-- Nearest-integer shift for modulus `2 * H`.
`H` plays the role of `2^(ν - 1)`, so `2 * H` is the public power of two `2^ν`.
Ties fall on the upper side because the numerator is shifted by `+H` before
Euclidean division. -/
def roundShift (x : ℤ) (H : ℤ) : ℤ :=
  (x + H) / (2 * H)

/-- Signed discrepancy between `x` and the scaled rounded value. -/
def roundErr (x : ℤ) (H : ℤ) : ℤ :=
  x - (2 * H) * roundShift x H

theorem roundShift_apply (x H : ℤ) :
    roundShift x H = (x + H) / (2 * H) :=
  rfl

theorem roundErr_apply (x H : ℤ) :
    roundErr x H = x - (2 * H) * roundShift x H :=
  rfl

/-- Scaling the rounded quotient and adding the error reconstructs `x`. -/
theorem roundShift_decomp (x H : ℤ) :
    (2 * H) * roundShift x H + roundErr x H = x := by
  unfold roundErr
  ring

/-- For `H > 0` the centered error is the Euclidean residue of `x + H`, shifted by `-H`. -/
theorem roundErr_eq_emod_sub (x : ℤ) {H : ℤ} (hH : 0 < H) :
    roundErr x H = (x + H) % (2 * H) - H := by
  have hpos : 0 < 2 * H := by omega
  have hdiv :
      (2 * H) * ((x + H) / (2 * H)) + (x + H) % (2 * H) = x + H :=
    Int.mul_ediv_add_emod (x + H) (2 * H)
  unfold roundErr roundShift
  omega

/-- The rounding error lies in the half-open interval `[-H, H)`. -/
theorem roundErr_centered_bounds (x : ℤ) {H : ℤ} (hH : 0 < H) :
    -H ≤ roundErr x H ∧ roundErr x H < H := by
  have hpos : 0 < 2 * H := by omega
  have hnn : 0 ≤ (x + H) % (2 * H) :=
    Int.emod_nonneg (x + H) (ne_of_gt hpos)
  have hlt : (x + H) % (2 * H) < 2 * H :=
    Int.emod_lt_of_pos (x + H) hpos
  rw [roundErr_eq_emod_sub x hH]
  omega

/-- The same interval yields the absolute bound `|roundErr x H| ≤ H`. -/
theorem roundErr_abs_le (x : ℤ) {H : ℤ} (hH : 0 < H) :
    |roundErr x H| ≤ H := by
  have hb := roundErr_centered_bounds x hH
  rw [abs_le]
  refine ⟨hb.1, ?_⟩
  omega

theorem roundShift_seventeen :
    roundShift 17 32 = 0 := by
  decide

theorem roundShift_sum_seventeen :
    roundShift (17 + 17) 32 = 1 := by
  decide

/-- Rounding after addition differs from adding the rounded shares.
With `H = 32` both inputs sit strictly below the tie, so each rounds to `0`,
while their sum `34` crosses the threshold and rounds to `1`. -/
theorem aggregate_before_round_noncommutative :
    roundShift (17 + 17) 32 ≠ roundShift 17 32 + roundShift 17 32 := by
  decide

/-- Noise and rounding slack add under the absolute value.
If `Az - ct = w_scaled + e_round + e_noise`, the gap left after removing the
scaled witness is at most `Br + Bn`. -/
theorem verification_slack_triangle
    (Az ct w_scaled e_noise e_round Br Bn : ℤ)
    (h : Az - ct = w_scaled + e_round + e_noise)
    (hr : |e_round| ≤ Br)
    (hn : |e_noise| ≤ Bn) :
    |Az - ct - w_scaled| ≤ Br + Bn := by
  have hdiff : Az - ct - w_scaled = e_round + e_noise := by
    omega
  rw [hdiff]
  have hr' : -Br ≤ e_round ∧ e_round ≤ Br := abs_le.mp hr
  have hn' : -Bn ≤ e_noise ∧ e_noise ≤ Bn := abs_le.mp hn
  rw [abs_le]
  constructor
  · omega
  · omega

end VerifiedThresholdRaccoon
