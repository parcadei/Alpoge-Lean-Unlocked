import Mathlib
import R.StableUnderBaseChangedEndomorphism_M91027
import R.SupportComapIso_M93611
import R.MarkedIdealReductionOfTwoLe_M44920
import R.EventuallySiegelFamilyEstimate_M44529
import R.SchemeTowerOver_M88987
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

namespace MarkedScheme

variable {k : Type u} [Field k]

def marked_scheme_locus (D : MarkedScheme.{u} k) : Set ↥D.embedding_comparison_of_general_type :=
  {x : ↥D.embedding_comparison_of_general_type | ∃ J ∈ D.boundary, x ∈ (↑J.support : Set ↥D.embedding_comparison_of_general_type)}

theorem mem_boundary_iff_exists (D : MarkedScheme.{u} k) (x : ↥D.embedding_comparison_of_general_type) :
    x ∈ D.marked_scheme_locus ↔ ∃ J ∈ D.boundary, x ∈ (↑J.support : Set ↥D.embedding_comparison_of_general_type) :=
  Iff.rfl

end MarkedScheme

theorem mem_comap_support_iff {X Y : Scheme.{u}} (f : X ⟶ Y)
    (J : Y.IdealSheafData) (x : ↥X) :
    x ∈ (J.comap f).support ↔ f.base x ∈ J.support := by
  simp only [Scheme.IdealSheafData.support_comap]
  exact Iff.rfl

namespace MarkedScheme

variable {k : Type u} [Field k]

theorem transport_locus (D : MarkedScheme.{u} k) {A : Scheme.{u}} (e : A ≅ D.embedding_comparison_of_general_type) :
    (D.eventually_siegel_family_estimate e).marked_scheme_locus = e.hom.base ⁻¹' D.marked_scheme_locus := by
  ext x
  constructor
  · rintro ⟨J, blo_104, hx⟩
    obtain ⟨K, hK, rfl⟩ := List.mem_map.1 blo_104
    exact ⟨K, hK, (mem_comap_support_iff e.hom K x).1 hx⟩
  · rintro ⟨K, hK, hx⟩
    exact ⟨K.comap e.hom, List.mem_map.2 ⟨K, hK, rfl⟩,
      (mem_comap_support_iff e.hom K x).2 hx⟩

end MarkedScheme

namespace IdealSheafTowerWithProjections

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

theorem stage_locus_eq_product_locus (s : IdealSheafTowerWithProjections p I m E) (i : ℕ) :
    (s.exp_bound_of_based_comparison i).marked_scheme_locus = s.boundary_tower_of_maximal.product_extension_locus i := by
  ext x
  refine Iff.trans (MarkedScheme.mem_boundary_iff_exists (s.exp_bound_of_based_comparison i) x) ?_
  exact (IdealBoundarySequence.mem_product_locus_iff_boundary_support s.boundary_tower_of_maximal i x).symm

end IdealSheafTowerWithProjections

structure AdmissibleNonemptyCenter {k : Type u} [Field k] (μ : ℕ) (D : MarkedScheme.{u} k) : Prop where
  center_nonempty : (↑D.center.support : Set ↥D.embedding_comparison_of_general_type).Nonempty
  cert : MarkedIdealTransform D.embedding_comparison_of_general_type D.structure_morphism_to_spec D.ideal μ D.marked_scheme_locus D.center

theorem admissible_nonempty_center_condition {k : Type u} [Field k] (hT : ideal_resolution_property_2.{u}) (μ : ℕ) :
    marked_scheme_property (fun D : MarkedScheme.{u} k => AdmissibleNonemptyCenter μ D) := by
  intro D A e hD
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx⟩ := hD.center_nonempty
    refine ⟨e.inv.base x, ?_⟩
    have key : e.hom.base (e.inv.base x) = x := by
      simp
    have hmem : e.hom.base (e.inv.base x) ∈ D.center.support := by
      rw [key]; exact hx
    exact (mem_comap_support_iff e.hom D.center (e.inv.base x)).2 hmem
  · have h_loc_16015 := MarkedIdealTransform.marked_ideal_transform_iso hT e hD.cert
    rw [MarkedScheme.transport_locus]
    exact h_loc_16015

namespace IdealSheafTowerWithProjections

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

theorem boundary_tower_centers_nonempty (s : IdealSheafTowerWithProjections p I m E) (μ : ℕ)
    (hs : ∀ i < s.toSchemeTowerOver.length, AdmissibleNonemptyCenter μ (s.exp_bound_of_based_comparison i)) :
    (∀ i < s.boundary_tower_of_maximal.length,
        (↑(s.boundary_tower_of_maximal.center i).support : Set ↥(s.boundary_tower_of_maximal.extend_by_product i)).Nonempty) ∧
      (∀ i < s.boundary_tower_of_maximal.length,
        MarkedIdealTransform (s.boundary_tower_of_maximal.extend_by_product i) (s.boundary_tower_of_maximal.boundary_structure_morphism i) (s.boundary_tower_of_maximal.ideal i) μ
          (s.boundary_tower_of_maximal.product_extension_locus i) (s.boundary_tower_of_maximal.center i)) := by
  constructor
  · intro i hi
    have hi' : i < s.toSchemeTowerOver.length := by
      rw [← s.induced_tower_length]; exact hi
    exact (hs i hi').center_nonempty
  · intro i hi
    have hi' : i < s.toSchemeTowerOver.length := by
      rw [← s.induced_tower_length]; exact hi
    have h := (hs i hi').cert
    rw [s.stage_locus_eq_product_locus i] at h
    rw [boundary_morphism_eq_proj_comp]
    exact h

end IdealSheafTowerWithProjections

end SchemeGeometry_7

end
