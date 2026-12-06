import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset BigOperators

namespace VerifiedThresholdRaccoon

variable {ι M : Type*} [AddCommGroup M]

/-- Antisymmetric mask drawn from an arbitrary pairwise table `prf`. -/
def pairwiseMask (prf : ι → ι → M) (i j : ι) : M :=
  prf i j - prf j i

/-- Party `i`'s masked share: the raw share plus the sum of outgoing masks. -/
def maskedShare (prf : ι → ι → M) (r : ι → M) (S : Finset ι) (i : ι) : M :=
  r i + ∑ j ∈ S, pairwiseMask prf i j

theorem pairwiseMask_diag (prf : ι → ι → M) (i : ι) :
    pairwiseMask prf i i = 0 := by
  unfold pairwiseMask
  rw [sub_self]

theorem pairwiseMask_skew (prf : ι → ι → M) (i j : ι) :
    pairwiseMask prf i j = -pairwiseMask prf j i := by
  unfold pairwiseMask
  rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]

theorem pairwiseMask_of_symm {prf : ι → ι → M} {i j : ι}
    (h : prf i j = prf j i) : pairwiseMask prf i j = 0 := by
  unfold pairwiseMask
  rw [h, sub_self]

theorem pairwiseMask_neg (prf : ι → ι → M) (i j : ι) :
    pairwiseMask (fun a b => -prf a b) i j = -pairwiseMask prf i j := by
  unfold pairwiseMask
  rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]

theorem pairwiseMask_add (prf₁ prf₂ : ι → ι → M) (i j : ι) :
    pairwiseMask (fun a b => prf₁ a b + prf₂ a b) i j =
      pairwiseMask prf₁ i j + pairwiseMask prf₂ i j := by
  unfold pairwiseMask
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, add_assoc]
  conv_lhs =>
    arg 2
    rw [← add_assoc, add_comm (prf₂ i j), add_assoc]
  rw [← add_assoc]

/-- The double sum of an antisymmetric mask over a square index set vanishes.
The two summands agree after `Finset.sum_sub_distrib` and a `Finset.sum_comm` swap. -/
theorem pairwiseMask_sum_zero (prf : ι → ι → M) (S : Finset ι) :
    ∑ i ∈ S, ∑ j ∈ S, pairwiseMask prf i j = 0 := by
  simp only [pairwiseMask]
  have hinner (i : ι) :
      ∑ j ∈ S, (prf i j - prf j i) =
        (∑ j ∈ S, prf i j) - ∑ j ∈ S, prf j i := by
    rw [Finset.sum_sub_distrib]
  simp_rw [hinner]
  rw [Finset.sum_sub_distrib]
  have hswap :
      ∑ i ∈ S, ∑ j ∈ S, prf j i = ∑ i ∈ S, ∑ j ∈ S, prf i j := by
    rw [Finset.sum_comm]
  rw [hswap, sub_self]

theorem rowMask_sum_skew (prf : ι → ι → M) (S : Finset ι) (i : ι) :
    ∑ j ∈ S, pairwiseMask prf i j = -∑ j ∈ S, pairwiseMask prf j i := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _
  exact pairwiseMask_skew prf i j

theorem masked_share_sum_exact (prf : ι → ι → M) (r : ι → M) (S : Finset ι) :
    ∑ i ∈ S, (r i + ∑ j ∈ S, pairwiseMask prf i j) = ∑ i ∈ S, r i := by
  rw [Finset.sum_add_distrib, pairwiseMask_sum_zero, add_zero]

theorem maskedShare_apply (prf : ι → ι → M) (r : ι → M) (S : Finset ι) (i : ι) :
    maskedShare prf r S i = r i + ∑ j ∈ S, pairwiseMask prf i j :=
  rfl

theorem maskedShare_sum_exact (prf : ι → ι → M) (r : ι → M) (S : Finset ι) :
    ∑ i ∈ S, maskedShare prf r S i = ∑ i ∈ S, r i := by
  simp_rw [maskedShare_apply]
  exact masked_share_sum_exact prf r S

/-- Subtracting the secret undoes a one-time pad. -/
theorem one_time_pad_leftInverse (secret : M) :
    Function.LeftInverse (fun y : M => -secret + y) (fun pad : M => secret + pad) := by
  intro pad
  show -secret + (secret + pad) = pad
  rw [← add_assoc, neg_add_cancel, zero_add]

/-- Adding the secret undoes removal of a one-time pad. -/
theorem one_time_pad_rightInverse (secret : M) :
    Function.RightInverse (fun y : M => -secret + y) (fun pad : M => secret + pad) := by
  intro y
  show secret + (-secret + y) = y
  rw [← add_assoc, add_neg_cancel, zero_add]

theorem one_time_pad_bijective (secret : M) :
    Function.Bijective (fun pad : M => secret + pad) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨fun y => -secret + y,
      one_time_pad_leftInverse secret,
      one_time_pad_rightInverse secret⟩

end VerifiedThresholdRaccoon
