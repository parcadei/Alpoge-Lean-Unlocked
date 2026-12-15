import Mathlib
import R.SchemeResolutionProperty_M25534
import R.IdealSheafPullbackEqComap_M66304
import R.SmoothCompOfCenterCondition_M40120
import R.LaurentCoefficientBound_M09965
import R.EtaleCoordinateChart_M97060
import R.ExistsAffineOpenSubset_M61815
import R.OpenLePreimageTop_M26590
import R.MemOrderAtLeastLocus_M29553
import R.IdealOrderAtSmoothComap_M55916
import R.ExistsAffineOpenNeighborhood_M95754
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemeGeometry_7

private theorem enat_le_iff_not_succ_le (a : ℕ∞) (m : ℕ) :
    a ≤ (m : ℕ∞) ↔ ¬ ((m + 1 : ℕ) : ℕ∞) ≤ a := by
  induction a using ENat.recTopCoe with
  | top =>
      refine iff_of_false ?_ ?_
      · intro h
        have h1 : ((m + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) := le_trans le_top h
        have h2 : m + 1 ≤ m := by exact_mod_cast h1
        omega
      · exact fun h => h le_top
  | coe n =>
      constructor
      · intro h h'
        have h1 : n ≤ m := by exact_mod_cast h
        have h2 : m + 1 ≤ n := by exact_mod_cast h'
        omega
      · intro h
        have h2 : n ≤ m := by
          by_contra hc
          exact h (by exact_mod_cast (by omega : m + 1 ≤ n))
        exact_mod_cast h2

theorem order_le_iff_not_mem_succ {X : Scheme.{u}} (I : X.IdealSheafData) (m : ℕ)
    (x : X) :
    ideal_order_at I x ≤ (m : ℕ∞) ↔ x ∉ order_at_least_locus I (m + 1) := by
  rw [mem_order_at_least_locus]
  exact enat_le_iff_not_succ_le (ideal_order_at I x) m

theorem not_mem_iterate_support_iff_order_le (k : Type u) [Field k] [CharZero k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (I : X.IdealSheafData) (m : ℕ) (x : X) :
    x ∉ (iterate_ideal_sheaf_1 k p m I).support ↔ ideal_order_at I x ≤ (m : ℕ∞) := by
  have h0 := support_iterate_eq_order_locus k p I (m := m + 1) (hm := by omega)
  rw [Nat.add_sub_cancel] at h0
  have hiff : x ∈ (iterate_ideal_sheaf_1 k p m I).support ↔ x ∈ order_at_least_locus I (m + 1) := by
    rw [← SetLike.mem_coe, h0]
  rw [order_le_iff_not_mem_succ, hiff]

theorem iterate_stalk_top_iff_order_le (k : Type u) [Field k] [CharZero k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (I : X.IdealSheafData) (m : ℕ) (x : X) :
    ideal_sheaf_stalk (iterate_ideal_sheaf_1 k p m I) x = ⊤ ↔ ideal_order_at I x ≤ (m : ℕ∞) := by
  rw [← not_mem_iterate_support_iff_order_le k p I m x,
    mem_support_iff_stalk_ne_top]
  simp

theorem blowup_boundary_transform (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (int_109 : boundary_resolution_condition p Z E) (hπ : ideal_morphism_condition π Z) (I : X.IdealSheafData) (m : ℕ)
    (hI : I ≤ Z ^ m) (z : X) (hz : ideal_order_at I z ≤ (m : ℕ∞)) (x₁ : X₁)
    (hx₁ : π.base x₁ = z) :
    ideal_order_at (controlled_transform π Z I m hπ hI) x₁ ≤ (m : ℕ∞) := by
  subst hx₁
  have eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth (π ≫ p) := smooth_comp_of_center_condition int_109 hπ
  have h1 : ideal_sheaf_stalk (iterate_ideal_sheaf_1 k p m I) (π.base x₁) = ⊤ :=
    (iterate_stalk_top_iff_order_le k p I m (π.base x₁)).2 hz
  have h2 : (iterate_ideal_sheaf_1 k p m I).comap π ≤
      pullback_ideal_sheaf π Z ^ (m - m) *
        iterate_ideal_sheaf_1 k (π ≫ p) m (controlled_transform π Z I m hπ hI) :=
    smooth_blowup_boundary k p π Z E int_109 hπ I m hI m le_rfl
  rw [Nat.sub_self, pow_zero, one_mul] at h2
  have h3 : ideal_sheaf_stalk ((iterate_ideal_sheaf_1 k p m I).comap π) x₁ = ⊤ := by
    rw [stalk_comap_eq_map, h1, Ideal.map_top]
  have h4 := ideal_sheaf_stalk_mono h2 x₁
  rw [h3, top_le_iff] at h4
  exact (iterate_stalk_top_iff_order_le k (π ≫ p)
    (controlled_transform π Z I m hπ hI) m x₁).1 h4

theorem boundary_transform_local (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (int_109 : boundary_resolution_condition p Z E) (hπ : ideal_morphism_condition π Z) (I : X.IdealSheafData) (m : ℕ)
    (hI : I ≤ Z ^ m) (x₁ : X₁) (hx₁ : ideal_order_at I (π.base x₁) ≤ (m : ℕ∞)) :
    ideal_order_at (controlled_transform π Z I m hπ hI) x₁ ≤ (m : ℕ∞) :=
  blowup_boundary_transform k p π Z E int_109 hπ I m hI (π.base x₁) hx₁ x₁ rfl

theorem boundary_transform_compatible (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (int_109 : boundary_resolution_condition p Z E) (hπ : ideal_morphism_condition π Z) (I : X.IdealSheafData) (m : ℕ)
    (hI : I ≤ Z ^ m) (z : X) (hz : ¬ (((m + 1 : ℕ) : ℕ∞) ≤ ideal_order_at I z)) (x₁ : X₁)
    (hx₁ : π.base x₁ = z) :
    ideal_order_at (controlled_transform π Z I m hπ hI) x₁ ≤ (m : ℕ∞) :=
  blowup_boundary_transform k p π Z E int_109 hπ I m hI z
    ((order_le_iff_not_mem_succ I m z).2 hz) x₁ hx₁

theorem noetherian_boundary_transform (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (int_109 : boundary_resolution_condition p Z E) (hπ : ideal_morphism_condition π Z) (I : X.IdealSheafData) (m : ℕ)
    (hI : I ≤ Z ^ m) (z : X) (hz : ∀ᶠ y in nhds z, ideal_order_at I y ≤ (m : ℕ∞)) (x₁ : X₁)
    (hx₁ : π.base x₁ = z) :
    ideal_order_at (controlled_transform π Z I m hπ hI) x₁ ≤ (m : ℕ∞) :=
  blowup_boundary_transform k p π Z E int_109 hπ I m hI z hz.self_of_nhds x₁ hx₁

theorem boundary_resolution_transform_1 (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (int_109 : boundary_resolution_condition p Z E) (hπ : ideal_morphism_condition π Z) (I : X.IdealSheafData) (m : ℕ)
    (hI : I ≤ Z ^ m) (h : ∀ x : X, ideal_order_at I x ≤ (m : ℕ∞)) (x₁ : X₁) :
    ideal_order_at (controlled_transform π Z I m hπ hI) x₁ ≤ (m : ℕ∞) :=
  blowup_boundary_transform k p π Z E int_109 hπ I m hI (π.base x₁) (h (π.base x₁)) x₁ rfl

theorem boundary_transform_filtration (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (int_109 : boundary_resolution_condition p Z E) (hπ : ideal_morphism_condition π Z) (I : X.IdealSheafData) (m : ℕ)
    (hI : I ≤ Z ^ m) :
    order_at_least_locus (controlled_transform π Z I m hπ hI) (m + 1) ⊆
      ⇑π.base ⁻¹' order_at_least_locus I (m + 1) := by
  intro x₁ hx₁
  by_contra hz
  rw [Set.mem_preimage, mem_order_at_least_locus] at hz
  have h := boundary_transform_compatible k p π Z E int_109 hπ I m hI
    (π.base x₁) hz x₁ rfl
  rw [mem_order_at_least_locus] at hx₁
  have hle : ((m + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) := le_trans hx₁ h
  have hcontra : m + 1 ≤ m := by exact_mod_cast hle
  omega

theorem boundary_transform_compatibility_1 (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (int_109 : boundary_resolution_condition p Z E) (hπ : ideal_morphism_condition π Z) (I : X.IdealSheafData) (m : ℕ)
    (hI : I ≤ Z ^ m) (h : order_at_least_locus I (m + 1) = (∅ : Set X)) :
    order_at_least_locus (controlled_transform π Z I m hπ hI) (m + 1) = (∅ : Set X₁) := by
  apply Set.eq_empty_of_subset_empty
  intro x₁ hx₁
  have hx' := boundary_transform_filtration k p π Z E int_109 hπ I m hI hx₁
  rw [h, Set.preimage_empty] at hx'
  exact hx'

end SchemeGeometry_7
