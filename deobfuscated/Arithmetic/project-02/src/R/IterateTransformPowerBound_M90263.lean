import Mathlib
import R.SchemeResolutionProperty_M25534
import R.OpenLePreimageTop_M26590
import R.MemOrderAtLeastLocus_M29553
import R.CompAppApply_M76352
import R.IterateIdealSheafAffine_M74765
import R.IdealOrderAtSmoothComap_M55916
import R.ExistsAffineOpenNeighborhood_M95754
import R.MemSupportComapOfMemSupport_M17658
import R.StableUnderBaseChangedEndomorphism_M91027
import R.OrderLocusSubsetOfPowLe_M14553

universe u

open AlgebraicGeometry CategoryTheory

namespace SchemeGeometry_7

section GoingUp

variable (k : Type u) [Field k] [CharZero k] {X S : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (ι : S ⟶ X) [AlgebraicGeometry.IsClosedImmersion ι]
    [AlgebraicGeometry.Smooth (ι ≫ p)]

theorem iterate_transform_power_bound
    (m : ℕ) (hm : 1 ≤ m) (A : X.IdealSheafData) (K : ℕ → X.IdealSheafData)
    (hdom : iterate_ideal_sheaf_1 k p (m - 1) A
      ≤ ⨆ l ≤ m - 1, iterate_ideal_sheaf k p ι.ker (m - 1 - l) (K l))
    (h_loc_19390 : ∀ l < m, K l ^ m ≤ A ^ (m - l))
    (y : S) (hy : y ∈ order_at_least_locus (A.comap ι) m) :
    ι.base y ∈ order_at_least_locus A m := by
  have hsupp : ι.base y ∈
      (⨆ l ≤ m - 1, iterate_ideal_sheaf k p ι.ker (m - 1 - l) (K l)).support := by
    refine mem_support_bounded_sup (m - 1)
      (fun l => iterate_ideal_sheaf k p ι.ker (m - 1 - l) (K l)) (ι.base y) ?_
    intro l hl
    have hlm : l < m := by omega
    have hml : 1 ≤ m - l := by omega
    apply (Scheme.IdealSheafData.mem_support_comap_of_mem_support).mp
    refine Scheme.IdealSheafData.support_antitone
      (closed_immersion_ideal_order k p ι (K l) (m - 1 - l)) ?_
    have ten_101 : ((K l).comap ι) ^ m ≤ (A.comap ι) ^ (m - l) := by
      have h1 : (K l ^ m).comap ι ≤ (A ^ (m - l)).comap ι :=
        Scheme.IdealSheafData.comap_mono ι (h_loc_19390 l hlm)
      rwa [Scheme.IdealSheafData.comap_pow, Scheme.IdealSheafData.comap_pow] at h1
    have hy2 : y ∈ order_at_least_locus ((K l).comap ι) (m - l) :=
      order_locus_subset_of_pow_le k (ι ≫ p) ((K l).comap ι) (A.comap ι) l m hlm ten_101 hy
    have exists_square_parameter_configuration := support_iterate_eq_order_locus k (ι ≫ p) ((K l).comap ι) hml
    rw [← exists_square_parameter_configuration] at hy2
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : m - 1 - l = m - l - 1 := by omega
    rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]
    exact hy2
  rw [← support_iterate_eq_order_locus k p A hm]
  exact Scheme.IdealSheafData.support_antitone hdom hsupp

end GoingUp

end SchemeGeometry_7
