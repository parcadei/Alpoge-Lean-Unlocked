import Mathlib
import R.EtaleLocalizationProperty_M92840
import R.GermMemMaximalIdealIff_M28118
import R.CoordinateImageEqAlgebraMap_M14291
import R.ExistsGeometricBoundOfGenerators_M86160
import R.EtaleCoordinateChart_M97060
import R.MemOrderAtLeastLocus_M29553
import R.HolomorphicSubalgebraIsDomain_M17710

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

variable {X : Scheme.{u}} {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k))

private theorem enat_le_one_of_not_two_le {a : ℕ∞} (h : ¬ ((2 : ℕ) : ℕ∞) ≤ a) : a ≤ 1 := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · exact absurd le_top h
  · obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp ha
    have hm : ¬ (2 ≤ m) := fun hh => h (by exact_mod_cast hh)
    have hm1 : m ≤ 1 := by omega
    exact_mod_cast hm1

theorem coordinate_germ_not_mem_maximal {V : X.Opens} (hV : IsAffineOpen V) {n : ℕ}
    (c : EtaleCoordinateChart p V n) (j : Fin n) (y : X) (hy : y ∈ V)
    (hmem : c.exists_geometric_bound_of_generators j ∈ (hV.primeIdealOf ⟨y, hy⟩).asIdeal) :
    (X.presheaf.germ V y hy).hom (c.exists_geometric_bound_of_generators j) ∉
      IsLocalRing.maximalIdeal (X.presheaf.stalk y) ^ 2 := by
  classical
  let h_loc_1205 : Algebra (polynomial_space_1 k n) Γ(X, V) := c.algebra
  have h_loc_8578 : Algebra.Etale (polynomial_space_1 k n) Γ(X, V) :=
    EtaleCoordinateChart.chart_algebra_etale c hV
  let h_loc_15082 : Algebra Γ(X, V) (X.presheaf.stalk y) :=
    (X.presheaf.germ V y hy).hom.toAlgebra
  have hloc : IsLocalization (hV.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl
      (X.presheaf.stalk y) := hV.isLocalization_stalk ⟨y, hy⟩
  have hreg : IsRegularLocalRing (X.presheaf.stalk y) :=
    localization_is_regular k n Γ(X, V)
      (hV.primeIdealOf ⟨y, hy⟩).asIdeal (X.presheaf.stalk y)
  have h_loc_18213 : ∀ i : Fin n, coordinate_image_1 k n Γ(X, V) i = c.exists_geometric_bound_of_generators i := fun i =>
    EtaleCoordinateChart.chart_eval_variable c i
  have blo_104 : ∀ i ∈ ({j} : Finset (Fin n)),
      coordinate_image_1 k n Γ(X, V) i ∈ (hV.primeIdealOf ⟨y, hy⟩).asIdeal := by
    intro i hi
    have hij : i = j := Finset.mem_singleton.mp hi
    rw [hij, h_loc_18213 j]
    exact hmem
  have hme_112 : ∀ i ∈ ({j} : Finset (Fin n)),
      algebraMap Γ(X, V) (X.presheaf.stalk y) (coordinate_image_1 k n Γ(X, V) i)
        ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk y) := by
    intro i hi
    have hij : i = j := Finset.mem_singleton.mp hi
    rw [hij, h_loc_18213 j]
    exact (germ_mem_maximal_ideal_iff hV y hy (c.exists_geometric_bound_of_generators j)).mpr hmem
  have hli := etale_localization_property k n Γ(X, V)
    (hV.primeIdealOf ⟨y, hy⟩).asIdeal (X.presheaf.stalk y) ({j} : Finset (Fin n)) blo_104 hme_112
  have hnot := IsRegularLocalRing.cotangent_independent_parameters
    (fun i : {x : Fin n // x ∈ ({j} : Finset (Fin n))} =>
      algebraMap Γ(X, V) (X.presheaf.stalk y) (coordinate_image_1 k n Γ(X, V) (i : Fin n)))
    (fun i => hme_112 (i : Fin n) i.2) hli ⟨j, Finset.mem_singleton_self j⟩
  intro hcon
  have h2 : algebraMap Γ(X, V) (X.presheaf.stalk y) (coordinate_image_1 k n Γ(X, V) j)
      ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk y) ^ 2 := by
    rw [h_loc_18213 j]
    exact hcon
  exact hnot h2

private theorem order_coordinate_stratum_le_one {V : X.Opens} (hV : IsAffineOpen V) {n : ℕ}
    (c : EtaleCoordinateChart p V n) (S : Finset (Fin n)) (j : Fin n) (hj : j ∈ S) (D : X.IdealSheafData)
    (hD : restrict_ideal_sheaf D V = c.coordinate_stratum_ideal_1 S) (y : X) (hy : y ∈ V) :
    ideal_order_at D y ≤ 1 := by
  classical
  by_cases uniform_points_of_torsion_orbit_sum : y ∈ D.support
  · have h_loc_18476 : (X.presheaf.germ V y hy).hom (c.exists_geometric_bound_of_generators j) ∈ ideal_sheaf_stalk D y := by
      refine germ_mem_ideal_stalk D y ⟨V, hV⟩ hy ?_
      rw [EtaleCoordinateChart.ideal_eq_span_coordinates c hV D S hD]
      exact Ideal.subset_span ⟨j, Finset.mem_coe.mpr hj, rfl⟩
    have hmax : ideal_sheaf_stalk D y ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk y) :=
      (mem_support_iff_stalk_le_maximal_ideal D y).mp uniform_points_of_torsion_orbit_sum
    have hmem : c.exists_geometric_bound_of_generators j ∈ (hV.primeIdealOf ⟨y, hy⟩).asIdeal :=
      (germ_mem_maximal_ideal_iff hV y hy (c.exists_geometric_bound_of_generators j)).mp (hmax h_loc_18476)
    refine enat_le_one_of_not_two_le ?_
    intro h2
    rw [stalk_le_maximal_ideal_pow] at h2
    exact coordinate_germ_not_mem_maximal p hV c j y hy hmem (h2 h_loc_18476)
  · rw [(ideal_order_zero_iff_not_mem_support D y).mpr uniform_points_of_torsion_orbit_sum]
    exact zero_le_one

theorem ideal_order_le_one_of_coordinate {V : X.Opens}
    (hV : IsAffineOpen V) {n : ℕ} (c : EtaleCoordinateChart p V n) (j : Fin n) (D : X.IdealSheafData)
    (hD : restrict_ideal_sheaf D V = c.coordinate_stratum_ideal_1 {j}) (y : X) (hy : y ∈ V) :
    ideal_order_at D y ≤ 1 :=
  order_coordinate_stratum_le_one p hV c {j} j (Finset.mem_singleton_self j) D hD y hy

theorem coordinate_order_eq_one {V : X.Opens}
    (hV : IsAffineOpen V) {n : ℕ} (c : EtaleCoordinateChart p V n) (j : Fin n) (D : X.IdealSheafData)
    (hD : restrict_ideal_sheaf D V = c.coordinate_stratum_ideal_1 {j}) (y : X) (hy : y ∈ V) (uniform_points_of_torsion_orbit_sum : y ∈ D.support) :
    ideal_order_at D y = 1 :=
  le_antisymm (order_coordinate_stratum_le_one p hV c {j} j (Finset.mem_singleton_self j) D hD y hy)
    ((one_le_ideal_order_iff_mem_support D y).mpr uniform_points_of_torsion_orbit_sum)

theorem stratum_order_le_one {V : X.Opens}
    (hV : IsAffineOpen V) {n : ℕ} (c : EtaleCoordinateChart p V n) (S : Finset (Fin n)) (j : Fin n)
    (hj : j ∈ S) (D : X.IdealSheafData) (hD : restrict_ideal_sheaf D V = c.coordinate_stratum_ideal_1 S)
    (y : X) (hy : y ∈ V) :
    ideal_order_at D y ≤ 1 :=
  order_coordinate_stratum_le_one p hV c S j hj D hD y hy

theorem stratum_order_on_support {V : X.Opens}
    (hV : IsAffineOpen V) {n : ℕ} (c : EtaleCoordinateChart p V n) (S : Finset (Fin n)) (j : Fin n)
    (hj : j ∈ S) (D : X.IdealSheafData) (hD : restrict_ideal_sheaf D V = c.coordinate_stratum_ideal_1 S)
    (y : X) (hy : y ∈ V) (uniform_points_of_torsion_orbit_sum : y ∈ D.support) :
    ideal_order_at D y = 1 :=
  le_antisymm (order_coordinate_stratum_le_one p hV c S j hj D hD y hy)
    ((one_le_ideal_order_iff_mem_support D y).mpr uniform_points_of_torsion_orbit_sum)

end SchemeGeometry_7
