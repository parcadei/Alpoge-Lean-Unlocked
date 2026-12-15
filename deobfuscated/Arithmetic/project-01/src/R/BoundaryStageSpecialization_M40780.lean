import Mathlib
import R.SchemeResolutionProperty_M25534
import R.IdealSheafImageEqKernel_M61719
import R.IdealSheafPullbackEqComap_M66304
import R.EtaleCoordinateChart_M97060
import R.SmoothChartLift_M09307
import R.MemOrderAtLeastLocus_M29553
import R.DifferentialBasisOfUnitDet_M20108
import R.NonemptyOrderLocus_M10459
import R.StableUnderBaseChangedEndomorphism_M91027
import R.IdentityBoundaryCondition_M00602
import R.BoundaryOpennessCriterion_M48496
import R.ContDiffClmApplyOfContDiff_M10244
import R.RestrictIdealSheafMul_M85815
import R.SchemeReductionPrinciples_M51575
import R.BoundaryIdealsEq_M76172
import R.IdealSheafImageEqKer_M03029
import R.BoundaryResolutionKernel_M20737
import R.BoundaryConditionOfIntersectionBounds_M41112
import R.CubicSplittingHeightTransfer_M17238
import R.TowerAmbientEmbedding_M28606
import R.SchemeTowerOver_M88987
import R.SchemeIdealPrinciple_M07460
import R.SchemeTowerIdealConditions_M49967
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.SemilinearDegreeTransfer_M95436
import R.HomCongruenceOfTraceNondegenerate_M94005
import R.TowerTransformSucc_M45059
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

private theorem enat_succ_not_le (n : ℕ) : ¬ ((n : ℕ∞) + 1 ≤ (n : ℕ∞)) := by
  rw [ENat.add_one_le_iff (ENat.natCast_ne_top n)]
  exact lt_irrefl _

private def tower_total_transform {X : Scheme.{u}} (d : SchemeTowerOver X)
    (exists_preimage_of_mem_degree_zero : (d.obj 0).IdealSheafData) (t : ℕ) : (d.obj t).IdealSheafData :=
  Nat.rec (motive := fun n => (d.obj n).IdealSheafData) exists_preimage_of_mem_degree_zero
    (fun n ih => transform_ideal_sheaf (d.map n) (d.center n) ih) t

private theorem tower_ideal_succ {X : Scheme.{u}} (d : SchemeTowerOver X)
    (exists_preimage_of_mem_degree_zero : (d.obj 0).IdealSheafData) (t : ℕ) :
    tower_total_transform d exists_preimage_of_mem_degree_zero (t + 1) =
      transform_ideal_sheaf (d.map t) (d.center t) (tower_total_transform d exists_preimage_of_mem_degree_zero t) := rfl

private theorem boundary_length_le_stage_length {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (S : IdealBoundarySequence p I m E) (n : ℕ) :
    n ≤ S.length → E.length ≤ (S.boundary n).length := by
  induction n with
  | zero =>
    intro _
    simp [S.boundary_zero]
  | succ n ih =>
    intro hn
    have h1 := ih (by omega)
    have h2 : (S.boundary (n + 1)).length = (S.boundary n).length + 1 := by
      rw [S.local_index_lt n (by omega)]
      simp
    omega

private theorem boundary_zero_get {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (S : IdealBoundarySequence p I m E) (j : ℕ) (hj : j < E.length)
    (h : j < (S.boundary 0).length) :
    (S.boundary 0).get ⟨j, h⟩ = (E.get ⟨j, hj⟩).comap S.isoZero.hom := by
  have hb := S.boundary_zero
  rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_of_eq hb h, List.getElem_map]

private theorem boundary_index_step {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (S : IdealBoundarySequence p I m E) (j n : ℕ) (hn : n < S.length)
    (hjn : j < (S.boundary n).length) (h : j < (S.boundary (n + 1)).length) :
    (S.boundary (n + 1)).get ⟨j, h⟩ =
      transform_ideal_sheaf (S.transition_map n) (S.center n) ((S.boundary n).get ⟨j, hjn⟩) := by
  have hb := S.local_index_lt n hn
  have hlen : j < (List.map (transform_ideal_sheaf (S.transition_map n) (S.center n))
      (S.boundary n)).length := by
    rw [List.length_map]
    exact hjn
  rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_of_eq hb h]
  simp [List.getElem_append_left hlen]

private theorem boundary_ideal_factorization (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (j : ℕ)
    (hj : j < T.boundary.length) :
    SchemeGeometry.boundary_ideal_sheaf T j hj ^ T.mult * SchemeGeometry.boundary_ideal T j hj = T.ideal := by
  obtain ⟨J, blo_104⟩ := exists_boundary_power_factor T hV j hj
  have hex : pullback_ideal_sheaf (𝟙 T.scheme) (SchemeGeometry.boundary_ideal_sheaf T j hj)
      = SchemeGeometry.boundary_ideal_sheaf T j hj := by
    rw [ideal_sheaf_pullback_eq_comap, Scheme.IdealSheafData.comap_id]
  have hA : (T.ideal.comap (𝟙 T.scheme)).comap (𝟙 T.scheme) = T.ideal := by
    rw [Scheme.IdealSheafData.comap_id, Scheme.IdealSheafData.comap_id]
  have h1 : ∃ B, pullback_ideal_sheaf (𝟙 T.scheme) (SchemeGeometry.boundary_ideal_sheaf T j hj) ^ T.mult * B
      = (T.ideal.comap (𝟙 T.scheme)).comap (𝟙 T.scheme) := by
    refine ⟨J, ?_⟩
    rw [hex, hA]
    exact blo_104
  have h2 := pow_mul_quotient ((T.ideal.comap (𝟙 T.scheme)).comap (𝟙 T.scheme))
    (pullback_ideal_sheaf (𝟙 T.scheme) (SchemeGeometry.boundary_ideal_sheaf T j hj)) T.mult h1
  rw [hex, hA] at h2
  unfold SchemeGeometry.boundary_ideal
  rw [hex, hA]
  exact h2

theorem support_ideal_sheaf_image {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] (Z : S.IdealSheafData) :
    (↑(ideal_sheaf_image_1 ι Z).support : Set ↥X) = ⇑ι '' (↑Z.support : Set ↥S) :=
  support_ideal_image ι Z

namespace IdealSheafTower

theorem tower_transform_support {X : Scheme.{u}} (d : SchemeTowerOver X) (B : (d.obj 0).IdealSheafData)
    (t : ℕ) :
    (↑(tower_transform d B t).support : Set ↥(d.obj t)) =
      ⇑(d.proj t ≫ d.isoZero.inv) ⁻¹' (↑B.support : Set ↥(d.obj 0)) := by
  induction t with
  | zero =>
    have h0 : d.proj 0 ≫ d.isoZero.inv = 𝟙 (d.obj 0) := by
      rw [SchemeTowerOver.proj_zero_1]
      exact d.isoZero.hom_inv_id
    rw [tower_transform_zero, h0]
    ext x
    simp only [Set.mem_preimage, Scheme.Hom.id_base, TopCat.id_app]
  | succ t ih =>
    have hcomp : d.proj (t + 1) ≫ d.isoZero.inv
        = d.map t ≫ (d.proj t ≫ d.isoZero.inv) := by
      rw [SchemeTowerOver.proj_succ, Category.assoc]
    ext x
    rw [tower_transform_succ]
    have hmem : x ∈ (↑((tower_transform d B t).comap (d.map t)).support :
          Set ↥(d.obj (t + 1))) ↔
        d.map t x ∈ (↑(tower_transform d B t).support : Set ↥(d.obj t)) :=
      Scheme.IdealSheafData.mem_support_comap_of_mem_support
    rw [hmem, ih, hcomp]
    simp only [Set.mem_preimage, Scheme.Hom.comp_apply]

end IdealSheafTower

namespace SchemeGeometry

theorem boundary_support_relation (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing)
    (h_loc_11950 : ∀ x : ↥T.scheme, ideal_order_at T.ideal x ≤ (T.mult : ℕ∞))
    (j : ℕ) (hj : j < T.boundary.length) :
    Disjoint ((boundary_ideal T j hj).support : Set ↥T.scheme)
      ((boundary_ideal_sheaf T j hj).support : Set ↥T.scheme) := by
  have := hV.charZero
  have := hV.smooth
  rw [Set.disjoint_left]
  intro x hx1 hx2
  have hlo_102 := boundary_ideal_factorization T hV j hj
  have ha : 1 ≤ ideal_order_at (boundary_ideal_sheaf T j hj) x :=
    (one_le_ideal_order_iff_mem_support _ _).2 hx2
  have h_ne_zero_1195 : 1 ≤ ideal_order_at (boundary_ideal T j hj) x :=
    (one_le_ideal_order_iff_mem_support _ _).2 hx1
  have h3 : ideal_order_at T.ideal x
      = (T.mult : ℕ∞) * ideal_order_at (boundary_ideal_sheaf T j hj) x
        + ideal_order_at (boundary_ideal T j hj) x := by
    rw [← hlo_102, ideal_order_mul T.base T.structure_morphism_to_spec, ideal_order_pow T.base T.structure_morphism_to_spec]
  have hm : (T.mult : ℕ∞) ≤ (T.mult : ℕ∞) * ideal_order_at (boundary_ideal_sheaf T j hj) x := by
    calc (T.mult : ℕ∞) = (T.mult : ℕ∞) * 1 := (mul_one _).symm
      _ ≤ (T.mult : ℕ∞) * ideal_order_at (boundary_ideal_sheaf T j hj) x := by gcongr
  have h_le_4222 : (T.mult : ℕ∞) + 1 ≤ ideal_order_at T.ideal x := by
    rw [h3]
    exact add_le_add hm h_ne_zero_1195
  exact enat_succ_not_le T.mult (le_trans h_le_4222 (h_loc_11950 x))

private theorem replaced_boundary_tower_property (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower) :
    (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).isoZero.hom = 𝟙 T.scheme :=
  congrArg Iso.hom (closed_immersion_center_compatibility (T.boundary.get ⟨j, hj⟩).subschemeι
    (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver hres hno hpr)

private theorem replace_boundary_specialization (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower) :
    (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).isoZero.inv = 𝟙 T.scheme :=
  congrArg Iso.inv (closed_immersion_center_compatibility (T.boundary.get ⟨j, hj⟩).subschemeι
    (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver hres hno hpr)

private theorem replace_boundary_resolution (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower) :
    (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).proj 0 ≫ T.structure_morphism_to_spec = T.structure_morphism_to_spec := by
  have h1 : (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).proj 0 = 𝟙 T.scheme :=
    (SchemeTowerOver.proj_zero_1 _).trans (replaced_boundary_tower_property hres hno T j hj I₀ E₀ s hpr)
  rw [h1]
  exact Category.id_comp T.structure_morphism_to_spec

private theorem replace_boundary_tower_2 (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower) (n : ℕ) :
    (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).proj n ≫
        (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).isoZero.inv
      = (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).proj n := by
  rw [replace_boundary_specialization hres hno T j hj I₀ E₀ s hpr]
  exact Category.comp_id ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).proj n)

private theorem boundary_stage_specialization_1 (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : ideal_morphism_condition (𝟙 T.scheme) (boundary_ideal_sheaf T j hj))
    (s : (boundary_stage T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (uniform_intermediate_valuation_condition_1 : (SchemeTowerOver.extend_tower_map (boundary_ideal_sheaf T j hj) hb
        (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr)).SchemeTowerIdealConditions
      T.structure_morphism_to_spec T.ideal T.mult T.boundary) :
    (boundary_specialization hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1).length = s.length + 1 := by
  have h1 : (SchemeTowerOver.extend_tower_map (boundary_ideal_sheaf T j hj) hb
      (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr)).length
      = s.length + 1 := by
    rw [SchemeTowerOver.extend_tower_length,
      replace_boundary_sequence_1 hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr]
  exact h1

private theorem boundary_specialization_ideal (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : ideal_morphism_condition (𝟙 T.scheme) (boundary_ideal_sheaf T j hj))
    (s : (boundary_stage T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (uniform_intermediate_valuation_condition_1 : (SchemeTowerOver.extend_tower_map (boundary_ideal_sheaf T j hj) hb
        (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr)).SchemeTowerIdealConditions
      T.structure_morphism_to_spec T.ideal T.mult T.boundary) (n : ℕ) :
    (boundary_specialization hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1).transition_map n =
      (SchemeTowerOver.extend_tower_map (boundary_ideal_sheaf T j hj) hb
        (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr)).map n :=
  IdealSheafTowerWithProjections.boundary_tower_transition_eq
    ((SchemeTowerOver.extend_tower_map (boundary_ideal_sheaf T j hj) hb
      (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr)).ideal_sheaf_tower_of_centers
      T.structure_morphism_to_spec T.ideal T.mult T.boundary uniform_intermediate_valuation_condition_1) n

private theorem boundary_specialization_support (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : ideal_morphism_condition (𝟙 T.scheme) (boundary_ideal_sheaf T j hj))
    (s : (boundary_stage T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (uniform_intermediate_valuation_condition_1 : (SchemeTowerOver.extend_tower_map (boundary_ideal_sheaf T j hj) hb
        (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr)).SchemeTowerIdealConditions
      T.structure_morphism_to_spec T.ideal T.mult T.boundary) (n : ℕ) :
    (boundary_specialization hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1).center n =
      (SchemeTowerOver.extend_tower_map (boundary_ideal_sheaf T j hj) hb
        (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr)).center n :=
  IdealSheafTowerWithProjections.boundary_tower_center_eq
    ((SchemeTowerOver.extend_tower_map (boundary_ideal_sheaf T j hj) hb
      (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr)).ideal_sheaf_tower_of_centers
      T.structure_morphism_to_spec T.ideal T.mult T.boundary uniform_intermediate_valuation_condition_1) n

private theorem boundary_specialization_order (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : ideal_morphism_condition (𝟙 T.scheme) (boundary_ideal_sheaf T j hj))
    (s : (boundary_stage T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (uniform_intermediate_valuation_condition_1 : (SchemeTowerOver.extend_tower_map (boundary_ideal_sheaf T j hj) hb
        (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr)).SchemeTowerIdealConditions
      T.structure_morphism_to_spec T.ideal T.mult T.boundary) :
    (boundary_specialization hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1).transition_map 0 = 𝟙 T.scheme := by
  rw [boundary_specialization_ideal hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1 0, SchemeTowerOver.extend_tower_map_zero]
  exact replaced_boundary_tower_property hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr

private theorem boundary_stage_specialization_2 (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : ideal_morphism_condition (𝟙 T.scheme) (boundary_ideal_sheaf T j hj))
    (s : (boundary_stage T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (uniform_intermediate_valuation_condition_1 : (SchemeTowerOver.extend_tower_map (boundary_ideal_sheaf T j hj) hb
        (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr)).SchemeTowerIdealConditions
      T.structure_morphism_to_spec T.ideal T.mult T.boundary) (n : ℕ) :
    (boundary_specialization hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1).transition_map (n + 1) =
      (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr).map n :=
  (boundary_specialization_ideal hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1 (n + 1)).trans
    (SchemeTowerOver.extend_tower_map_succ (boundary_ideal_sheaf T j hj) hb
      (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr) n)

private theorem boundary_stage_center (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : ideal_morphism_condition (𝟙 T.scheme) (boundary_ideal_sheaf T j hj))
    (s : (boundary_stage T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (uniform_intermediate_valuation_condition_1 : (SchemeTowerOver.extend_tower_map (boundary_ideal_sheaf T j hj) hb
        (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr)).SchemeTowerIdealConditions
      T.structure_morphism_to_spec T.ideal T.mult T.boundary) :
    (boundary_specialization hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1).center 0 = boundary_ideal_sheaf T j hj :=
  (boundary_specialization_support hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1 0).trans
    (SchemeTowerOver.extend_center_zero (boundary_ideal_sheaf T j hj) hb
      (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr))

private theorem boundary_stage_transform_1 (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : ideal_morphism_condition (𝟙 T.scheme) (boundary_ideal_sheaf T j hj))
    (s : (boundary_stage T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (uniform_intermediate_valuation_condition_1 : (SchemeTowerOver.extend_tower_map (boundary_ideal_sheaf T j hj) hb
        (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr)).SchemeTowerIdealConditions
      T.structure_morphism_to_spec T.ideal T.mult T.boundary) (n : ℕ) :
    (boundary_specialization hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1).center (n + 1) =
      (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr).center n :=
  (boundary_specialization_support hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1 (n + 1)).trans
    (SchemeTowerOver.extend_center_succ (boundary_ideal_sheaf T j hj) hb
      (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr) n)

private theorem boundary_specialization_compatibility_1 (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : ideal_morphism_condition (𝟙 T.scheme) (boundary_ideal_sheaf T j hj))
    (s : (boundary_stage T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (uniform_intermediate_valuation_condition_1 : (SchemeTowerOver.extend_tower_map (boundary_ideal_sheaf T j hj) hb
        (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr)).SchemeTowerIdealConditions
      T.structure_morphism_to_spec T.ideal T.mult T.boundary) :
    (boundary_specialization hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1).isoZero.hom = 𝟙 T.scheme :=
  congrArg Iso.hom (SchemeTowerOver.extend_iso_zero_1 (boundary_ideal_sheaf T j hj) hb
    (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr))

private theorem boundary_stage_specialization (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : ideal_morphism_condition (𝟙 T.scheme) (boundary_ideal_sheaf T j hj))
    (s : (boundary_stage T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (uniform_intermediate_valuation_condition_1 : (SchemeTowerOver.extend_tower_map (boundary_ideal_sheaf T j hj) hb
        (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr)).SchemeTowerIdealConditions
      T.structure_morphism_to_spec T.ideal T.mult T.boundary) (n : ℕ) :
    (boundary_specialization hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1).boundary_structure_morphism (n + 1) =
      (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr).proj n ≫
        T.structure_morphism_to_spec := by
  have h1 := IdealSheafTowerWithProjections.boundary_morphism_eq_proj_comp
    ((SchemeTowerOver.extend_tower_map (boundary_ideal_sheaf T j hj) hb
      (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr)).ideal_sheaf_tower_of_centers
      T.structure_morphism_to_spec T.ideal T.mult T.boundary uniform_intermediate_valuation_condition_1) (n + 1)
  have h2 := SchemeTowerOver.extend_tower_proj_succ_1 (boundary_ideal_sheaf T j hj) hb
    (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr) n
  exact h1.trans (congrArg (fun f => f ≫ T.structure_morphism_to_spec) h2)

private theorem boundary_stage_resolution_1 (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : ideal_morphism_condition (𝟙 T.scheme) (boundary_ideal_sheaf T j hj))
    (s : (boundary_stage T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (uniform_intermediate_valuation_condition_1 : (SchemeTowerOver.extend_tower_map (boundary_ideal_sheaf T j hj) hb
        (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr)).SchemeTowerIdealConditions
      T.structure_morphism_to_spec T.ideal T.mult T.boundary) :
    AlgebraicGeometry.Scheme.Hom.ker
        (boundary_resolution_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr 0)
      = T.boundary.get ⟨j, hj⟩ := by
  have h2 := boundary_resolution_kernel hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1
  rw [boundary_specialization_compatibility_1 hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1,
    boundary_specialization_order hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1] at h2
  have h3 : ((T.boundary.get ⟨j, hj⟩).comap (𝟙 T.scheme)).comap (𝟙 T.scheme)
      = T.boundary.get ⟨j, hj⟩ := by
    rw [Scheme.IdealSheafData.comap_id, Scheme.IdealSheafData.comap_id]
  exact h2.trans h3

private theorem boundary_stage_ideal_condition (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.theta_value_entry_nonvanishing) (j : ℕ)
    (hj : j < T.boundary.length)
    (hb : ideal_morphism_condition (𝟙 T.scheme) (boundary_ideal_sheaf T j hj))
    (s : (boundary_stage T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (uniform_intermediate_valuation_condition_1 : (SchemeTowerOver.extend_tower_map (boundary_ideal_sheaf T j hj) hb
        (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr)).SchemeTowerIdealConditions
      T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (i : ℕ) (hi : i ≤ s.length + 1)
    (h : j < ((boundary_specialization hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1).boundary i).length) :
    ideal_sheaf_over_field_condition ((boundary_specialization hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1).boundary_structure_morphism i)
      (((boundary_specialization hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1).boundary i).get ⟨j, h⟩) := by
  have h_ne_zero_17 : (T.hom_congruence_of_trace_nondegenerate (boundary_specialization hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1) i).theta_value_entry_nonvanishing :=
    SchemeOverField.theta_value_entry_nonvanishing.hom_congruence_of_trace_nondegenerate scheme_ideal_principle hV
      (boundary_specialization hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1) i
      (by rw [boundary_stage_specialization_1 hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1]; omega)
  have h2 : j < (T.hom_congruence_of_trace_nondegenerate (boundary_specialization hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1) i).boundary.length := by
    rw [SchemeOverField.stage_boundary_1]
    exact h
  have h3 := boundary_member_over_field
    (T.hom_congruence_of_trace_nondegenerate (boundary_specialization hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1) i) h_ne_zero_17 j h2
  rw [SchemeOverField.stage_structure_morphism_2] at h3
  exact h3

private theorem boundary_stage_resolution_condition
    (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : ideal_morphism_condition (𝟙 T.scheme) (boundary_ideal_sheaf T j hj))
    (s : (boundary_stage T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (uniform_intermediate_valuation_condition_1 : (SchemeTowerOver.extend_tower_map (boundary_ideal_sheaf T j hj) hb
        (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr)).SchemeTowerIdealConditions
      T.structure_morphism_to_spec T.ideal T.mult T.boundary) :
    ∀ n, n ≤ s.length →
      ∀ h : j < ((boundary_specialization hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1).boundary (n + 1)).length,
        ((boundary_specialization hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1).boundary (n + 1)).get ⟨j, h⟩ =
          tower_total_transform
            (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr)
            (transform_ideal_sheaf (𝟙 T.scheme) (boundary_ideal_sheaf T j hj)
              ((T.boundary.get ⟨j, hj⟩).comap (𝟙 T.scheme))) n := by
  intro n
  induction n with
  | zero =>
    intro _ h
    have h_loc_8439 : j < ((boundary_specialization hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1).boundary 0).length :=
      lt_of_lt_of_le hj
        (boundary_length_le_stage_length (boundary_specialization hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1) 0 (Nat.zero_le _))
    rw [boundary_index_step (boundary_specialization hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1) j 0
        (by rw [boundary_stage_specialization_1 hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1]; omega) h_loc_8439 h,
      boundary_zero_get (boundary_specialization hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1) j hj h_loc_8439,
      boundary_specialization_compatibility_1 hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1,
      boundary_specialization_order hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1,
      boundary_stage_center hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1]
    rfl
  | succ n ih =>
    intro hn h
    have hn1 : j < ((boundary_specialization hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1).boundary (n + 1)).length :=
      lt_of_lt_of_le hj (boundary_length_le_stage_length (boundary_specialization hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1) (n + 1)
        (by rw [boundary_stage_specialization_1 hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1]; omega))
    rw [boundary_index_step (boundary_specialization hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1) j (n + 1)
        (by rw [boundary_stage_specialization_1 hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1]; omega) hn1 h,
      ih (by omega) hn1,
      boundary_stage_specialization_2 hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1 n,
      boundary_stage_transform_1 hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1 n]
    rfl

private theorem compatible_tower_support (T : SchemeOverField.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (s : (boundary_stage T j hj).UltrafilterSpecialization) :
    ∀ n, n ≤ s.length → ∀ y : ↥((IdealSheafTowerWithProjections.compatible_tower_of_centers s).obj n),
      y ∈ (↑((IdealSheafTowerWithProjections.compatible_tower_of_centers s).ideal n).support :
          Set ↥((IdealSheafTowerWithProjections.compatible_tower_of_centers s).obj n)) →
      (IdealSheafTowerWithProjections.compatible_tower_of_centers s).proj n y ∈
        (↑(boundary_stage T j hj).ideal.support : Set ↥(boundary_stage T j hj).scheme) := by
  intro n
  induction n with
  | zero =>
    intro _ y hy
    have h1 : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).ideal 0
        = (boundary_stage T j hj).ideal.comap (IdealSheafTowerWithProjections.compatible_tower_of_centers s).isoZero.hom :=
      (IdealSheafTowerWithProjections.compatible_tower_of_centers s).eq_zero_of_pderiv_closed
    rw [h1] at hy
    have h2 : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).isoZero.hom y ∈
        (↑(boundary_stage T j hj).ideal.support : Set ↥(boundary_stage T j hj).scheme) :=
      Scheme.IdealSheafData.mem_support_comap_of_mem_support.mp hy
    have h3 : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).proj 0
        = (IdealSheafTowerWithProjections.compatible_tower_of_centers s).isoZero.hom :=
      (IdealSheafTowerWithProjections.compatible_tower_of_centers s).proj_zero
    rw [h3]
    exact h2
  | succ n ih =>
    intro hn y hy
    have hn' : n < (IdealSheafTowerWithProjections.compatible_tower_of_centers s).length := by
      rw [IdealSheafTowerWithProjections.compatible_tower_length]
      omega
    have h2 := (IdealSheafTowerWithProjections.compatible_tower_of_centers s).boundary_index_lt_1 n hn'
    have h1 : (1 : ℕ∞) ≤ ideal_order_at ((IdealSheafTowerWithProjections.compatible_tower_of_centers s).ideal (n + 1)) y :=
      (one_le_ideal_order_iff_mem_support _ _).2 hy
    have h5 : ideal_order_at (pullback_ideal_sheaf ((IdealSheafTowerWithProjections.compatible_tower_of_centers s).map n)
            ((IdealSheafTowerWithProjections.compatible_tower_of_centers s).center n) ^ (boundary_stage T j hj).mult) y
          + ideal_order_at ((IdealSheafTowerWithProjections.compatible_tower_of_centers s).ideal (n + 1)) y
        ≤ ideal_order_at (pullback_ideal_sheaf ((IdealSheafTowerWithProjections.compatible_tower_of_centers s).map n)
            ((IdealSheafTowerWithProjections.compatible_tower_of_centers s).center n) ^ (boundary_stage T j hj).mult
            * (IdealSheafTowerWithProjections.compatible_tower_of_centers s).ideal (n + 1)) y := by
      apply order_add_le_order_mul
    rw [h2] at h5
    have abv_100 : (1 : ℕ∞) ≤ ideal_order_at (((IdealSheafTowerWithProjections.compatible_tower_of_centers s).ideal n).comap
        ((IdealSheafTowerWithProjections.compatible_tower_of_centers s).map n)) y :=
      le_trans (le_trans h1 le_add_self) h5
    have h7 : y ∈ (↑(((IdealSheafTowerWithProjections.compatible_tower_of_centers s).ideal n).comap
        ((IdealSheafTowerWithProjections.compatible_tower_of_centers s).map n)).support :
          Set ↥((IdealSheafTowerWithProjections.compatible_tower_of_centers s).obj (n + 1))) :=
      (one_le_ideal_order_iff_mem_support _ _).1 abv_100
    have h_loc_9582 : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).map n y ∈
        (↑((IdealSheafTowerWithProjections.compatible_tower_of_centers s).ideal n).support :
          Set ↥((IdealSheafTowerWithProjections.compatible_tower_of_centers s).obj n)) :=
      Scheme.IdealSheafData.mem_support_comap_of_mem_support.mp h7
    have h_loc_102 := ih (by omega) _ h_loc_9582
    have hlo_156 : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).proj (n + 1)
        = (IdealSheafTowerWithProjections.compatible_tower_of_centers s).map n ≫ (IdealSheafTowerWithProjections.compatible_tower_of_centers s).proj n :=
      (IdealSheafTowerWithProjections.compatible_tower_of_centers s).proj_succ n
    rw [hlo_156]
    exact h_loc_102

private theorem resolution_of_bounded_order_1
    (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.theta_value_entry_nonvanishing)
    (h_loc_11950 : ∀ x : ↥T.scheme, ideal_order_at T.ideal x ≤ (T.mult : ℕ∞))
    (j : ℕ) (hj : j < T.boundary.length) (hei_109 : (boundary_stage T j hj).theta_value_entry_nonvanishing)
    (s : (boundary_stage T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (hcomp : ∀ t ≤ s.length,
      boundary_resolution_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr t ≫
          (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr).proj t =
        (IdealSheafTowerWithProjections.compatible_tower_of_centers s).proj t ≫ (T.boundary.get ⟨j, hj⟩).subschemeι)
    (n : ℕ) (hn : n < s.length) :
    Disjoint
      (↑((resolve_boundary_step hres hno T j hj (boundary_ideal T j hj)
          (boundary_at_index T j hj) s hpr).center n).support :
        Set ↥((resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr).obj n))
      (↑(IdealSheafTower.tower_transform
          (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr)
          (boundary_ideal_sheaf T j hj) n).support :
        Set ↥((resolve_boundary_step hres hno T j hj (boundary_ideal T j hj)
          (boundary_at_index T j hj) s hpr).obj n)) := by
  rw [Set.disjoint_left]
  intro y hy1 hy2
  rw [replace_boundary_tower_invariance hres hno T j hj (boundary_ideal T j hj)
    (boundary_at_index T j hj) s hpr n] at hy1
  obtain ⟨z, hz, rfl⟩ := hy1
  have hn' : n < (IdealSheafTowerWithProjections.compatible_tower_of_centers s).length := by
    rw [IdealSheafTowerWithProjections.compatible_tower_length]
    exact hn
  have h_loc_4327 := (IdealSheafTowerWithProjections.compatible_tower_of_centers s).invariant_boundary_lt_eq n hn' hz
  rw [mem_order_at_least_locus] at h_loc_4327
  have hz2 : (1 : ℕ∞) ≤ ideal_order_at ((IdealSheafTowerWithProjections.compatible_tower_of_centers s).ideal n) z :=
    le_trans (by exact_mod_cast hei_109.one_le_mult) h_loc_4327
  have hzs : z ∈ (↑((IdealSheafTowerWithProjections.compatible_tower_of_centers s).ideal n).support :
      Set ↥((IdealSheafTowerWithProjections.compatible_tower_of_centers s).obj n)) :=
    (one_le_ideal_order_iff_mem_support _ _).1 hz2
  have hw1 := compatible_tower_support T j hj s n (le_of_lt hn) z hzs
  have exists_norm_reduction : (T.boundary.get ⟨j, hj⟩).subschemeι ((IdealSheafTowerWithProjections.compatible_tower_of_centers s).proj n z)
      ∈ (↑(boundary_ideal T j hj).support : Set ↥T.scheme) :=
    Scheme.IdealSheafData.mem_support_comap_of_mem_support.mp hw1
  have hsupp := IdealSheafTower.tower_transform_support
      (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr)
      (boundary_ideal_sheaf T j hj) n
  rw [replace_boundary_tower_2 hres hno T j hj (boundary_ideal T j hj)
    (boundary_at_index T j hj) s hpr n] at hsupp
  rw [hsupp] at hy2
  have hz' : z ∈ ⇑(boundary_resolution_step hres hno T j hj (boundary_ideal T j hj)
        (boundary_at_index T j hj) s hpr n ≫
      (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr).proj n) ⁻¹'
      (↑(boundary_ideal_sheaf T j hj).support : Set ↥T.scheme) := hy2
  rw [hcomp n (le_of_lt hn)] at hz'
  exact (Set.disjoint_left.1
    (boundary_support_relation T hV h_loc_11950 j hj)) exists_norm_reduction hz'

theorem boundary_stage_of_order_bound (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (h_arg_8109 : ideal_order_comap_off_support.{u})
    (T : SchemeOverField.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.theta_value_entry_nonvanishing)
    (h_loc_11950 : ∀ x : ↥T.scheme, ideal_order_at T.ideal x ≤ (T.mult : ℕ∞))
    (j : ℕ) (hj : j < T.boundary.length)
    (hb : ideal_morphism_condition (𝟙 T.scheme) (boundary_ideal_sheaf T j hj))
    (hei_109 : (boundary_stage T j hj).theta_value_entry_nonvanishing)
    (s : (boundary_stage T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (uniform_intermediate_valuation_condition_1 : (SchemeTowerOver.extend_tower_map (boundary_ideal_sheaf T j hj) hb
        (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr)).SchemeTowerIdealConditions
      T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (hcomp : ∀ t ≤ s.length,
      boundary_resolution_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr t ≫
          (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr).proj t =
        (IdealSheafTowerWithProjections.compatible_tower_of_centers s).proj t ≫ (T.boundary.get ⟨j, hj⟩).subschemeι) :
    ∀ t ≤ s.length,
      ideal_sheaf_over_field_condition ((boundary_specialization hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1).boundary_structure_morphism (t + 1))
        (AlgebraicGeometry.Scheme.Hom.ker
          (boundary_resolution_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr t)) := by
  classical
  have := hV.charZero
  have := hV.smooth
  have hL : s.length ≤ (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj)
      (boundary_at_index T j hj) s hpr).length :=
    le_of_eq (replace_boundary_sequence_1 hres hno T j hj (boundary_ideal T j hj)
      (boundary_at_index T j hj) s hpr).symm
  have h_loc_7548 : ∀ t, t ≤ s.length → IsLocallyNoetherian
      ((resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr).obj t) := by
    intro t h_loc_16547
    have : AlgebraicGeometry.IsNoetherian
        ((resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr).obj t) :=
      tower_resolution_of_center_condition (T.boundary.get ⟨j, hj⟩).subschemeι
        (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver hres hno hpr t
        (le_of_le_of_eq h_loc_16547 (IdealSheafTowerWithProjections.compatible_tower_length s).symm)
    infer_instance
  have eval2_smul_of_is_homogeneous : ∀ t, t ≤ s.length → AlgebraicGeometry.Smooth
      ((resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr).proj t ≫
        T.structure_morphism_to_spec) := by
    intro t h_loc_16547
    have h1 := IdealBoundarySequence.smooth_boundary_morphism scheme_ideal_principle hV
      (boundary_specialization hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1) (t + 1)
      (by rw [boundary_stage_specialization_1 hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1]; omega)
    rw [boundary_stage_specialization hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1 t] at h1
    exact h1
  intro t ht
  rw [boundary_stage_specialization hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1 t]
  refine IdealSheafTower.tower_stage_conditions T.structure_morphism_to_spec
    (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr)
    s.length hL h_loc_7548 eval2_smul_of_is_homogeneous
    (fun n => AlgebraicGeometry.Scheme.Hom.ker
      (boundary_resolution_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr n))
    (tower_total_transform
      (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr)
      (transform_ideal_sheaf (𝟙 T.scheme) (boundary_ideal_sheaf T j hj)
        ((T.boundary.get ⟨j, hj⟩).comap (𝟙 T.scheme))))
    (boundary_ideal_sheaf T j hj) ?_ ?_ ?_ ?_ ?_ ?_ ?_ t ht
  · rw [boundary_stage_resolution_1 hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1]
    exact (SchemeGeometry_8.boundary_transform_mul T hV j hj).symm
  · exact SchemeGeometry_8.boundary_transform_support T hV j hj
  · intro n hn
    exact closed_immersion_tower_comparison (T.boundary.get ⟨j, hj⟩).subschemeι
      (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver hres hno hpr n
      (by rw [IdealSheafTowerWithProjections.compatible_tower_length]; exact hn)
  · intro n _
    exact tower_ideal_succ _ _ n
  · rw [replace_boundary_resolution hres hno T j hj (boundary_ideal T j hj)
      (boundary_at_index T j hj) s hpr]
    exact SchemeGeometry_8.boundary_ideal_adapted T hV j hj
  · intro n hn
    have hlt : j < ((boundary_specialization hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1).boundary (n + 1)).length :=
      lt_of_lt_of_le hj (boundary_length_le_stage_length (boundary_specialization hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1) (n + 1)
        (by rw [boundary_stage_specialization_1 hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1]; omega))
    have h1 := boundary_stage_ideal_condition hres hno T hV j hj hb s hpr uniform_intermediate_valuation_condition_1 (n + 1)
      (by omega) hlt
    rw [boundary_stage_resolution_condition hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1 n hn hlt,
      boundary_stage_specialization hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1 n] at h1
    exact h1
  · intro n hn
    exact resolution_of_bounded_order_1 hres hno T hV h_loc_11950 j hj
      hei_109 s hpr hcomp n hn

end SchemeGeometry

end SchemeGeometry_7

end
