import Mathlib
import R.ExistsGeometricBoundOfGenerators_M86160
import R.EtaleCoordinateChart_M97060
import R.IsNoetherianOfAffineSections_M62918
import R.MemOrderAtLeastLocus_M29553
import R.MatrixMeasureMulLe_M80962
import R.ChartCoordinateConditionIff_M88869

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace SchemeGeometry_7

section finite_descent_of_polynomial_relations

variable (k : Type u) [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
  [LocallyOfFiniteType p]

def ideal_sheaf_order_condition_1 (A : X.IdealSheafData) (m : ℕ) (H : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧
    ((Disjoint (order_at_least_locus A m) (U : Set ↥X) ∧ restrict_ideal_sheaf H U = ⊤) ∨
      (∃ (n : ℕ) (c : EtaleCoordinateChart p U n) (j : Fin n),
        restrict_ideal_sheaf H U = c.coordinate_stratum_ideal_1 {j} ∧ etale_coordinate_condition k p A m c j))

theorem locally_top_or_coordinate (A : X.IdealSheafData) (m : ℕ) (H : X.IdealSheafData) :
    ideal_sheaf_order_condition_1 k p A m H ↔
      ∀ x : X, ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧
        ((Disjoint (order_at_least_locus A m) (U : Set ↥X) ∧ restrict_ideal_sheaf H U = ⊤) ∨
          (∃ (n : ℕ) (c : EtaleCoordinateChart p U n) (j : Fin n),
            restrict_ideal_sheaf H U = c.coordinate_stratum_ideal_1 {j} ∧ etale_coordinate_condition k p A m c j)) :=
  Iff.rfl

end finite_descent_of_polynomial_relations

section h_arg_1985

variable {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
  {p : X ⟶ Spec (CommRingCat.of k)} [LocallyOfFiniteType p] [AlgebraicGeometry.Smooth p]

theorem ideal_sheaf_order_condition_1.order_locus_subset_support {A : X.IdealSheafData} {m : ℕ}
    {H : X.IdealSheafData} (h : ideal_sheaf_order_condition_1 k p A m H) (hm : 1 ≤ m) :
    order_at_least_locus A m ⊆ (H.support : Set ↥X) := by
  intro x hx
  obtain ⟨U, hU, hxU, h_mem_2233⟩ := h x
  rcases h_mem_2233 with ⟨hdisj, -⟩ | ⟨n, c, j, hH, parabolic_automorphism_and_mul_inv⟩
  · exact absurd hxU (Set.disjoint_left.mp hdisj hx)
  · have hmem : c.exists_geometric_bound_of_generators j ∈ (ideal_sheaf_transform k p A m).ideal ⟨U, hU⟩ :=
      (chart_coordinate_condition_iff k p A m hU c j).mp parabolic_automorphism_and_mul_inv
    have h_loc_6394 :
        H.ideal ⟨U, hU⟩ = Ideal.span (c.exists_geometric_bound_of_generators '' (({j} : Finset (Fin n)) : Set (Fin n))) :=
      c.ideal_eq_span_coordinates hU H {j} hH
    have hle : H.ideal ⟨U, hU⟩ ≤ (ideal_sheaf_transform k p A m).ideal ⟨U, hU⟩ := by
      rw [h_loc_6394, Finset.coe_singleton, Set.image_singleton, Ideal.span_le,
        Set.singleton_subset_iff]
      exact hmem
    have hst : ideal_sheaf_stalk H x ≤ ideal_sheaf_stalk (ideal_sheaf_transform k p A m) x := by
      rw [stalk_ideal_eq_map_germ H x ⟨U, hU⟩ hxU,
        stalk_ideal_eq_map_germ (ideal_sheaf_transform k p A m) x ⟨U, hU⟩ hxU]
      exact Ideal.map_mono hle
    have hx' : x ∈ (ideal_sheaf_transform k p A m).support :=
      order_locus_subset_transform_support k p A hm hx
    rw [mem_support_iff_stalk_le_maximal_ideal] at hx'
    have hfin : x ∈ H.support := by
      rw [mem_support_iff_stalk_le_maximal_ideal]
      exact hst.trans hx'
    exact hfin

end h_arg_1985

section Center

theorem smooth_ideal_comparison_1 (k : Type u) [Field k] [CharZero k] {P : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (Z A H : P.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ)
    (h_loc_6603 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p))
    (h_mem_405 : (Z.support : Set ↥P) ⊆ order_at_least_locus A μ)
    (hH : ideal_sheaf_order_condition_1 k p A μ H) :
    H ≤ Z := by
  have hsupp : Z.support ≤ H.support := fun x hx =>
    (h_mem_405.trans (hH.order_locus_subset_support hμ)) hx
  have h3 : H ≤ Scheme.IdealSheafData.vanishingIdeal Z.support :=
    (Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal).mp hsupp
  rwa [vanishing_ideal_of_smooth_subscheme p Z h_loc_6603] at h3

end Center

end SchemeGeometry_7
