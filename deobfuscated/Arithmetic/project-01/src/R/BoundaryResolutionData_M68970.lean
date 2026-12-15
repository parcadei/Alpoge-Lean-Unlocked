import Mathlib
import R.SchemeResolutionProperty_M25534
import R.IsNoetherianOfIdealMorphism_M73586
import R.IdealSheafImageEqKernel_M61719
import R.IdealSheafPullbackEqComap_M66304
import R.EtaleCoordinateChart_M97060
import R.IdealBoundaryOfSmoothCenter_M97966
import R.OpenLePreimageTop_M26590
import R.MemOrderAtLeastLocus_M29553
import R.IterateIdealSheafAffine_M74765
import R.MatrixMeasureMulLe_M80962
import R.StableUnderBaseChangedEndomorphism_M91027
import R.KerLeOfFactorization_M93728
import R.BoundaryStepMapEqComp_M40691
import R.ContDiffClmApplyOfContDiff_M10244
import R.SchemeReductionPrinciples_M51575
import R.OrderLocusSubsetOfPowLe_M14553
import R.BoundaryReplacementReduction_M95606
import R.IterateTransformPowerBound_M90263
import R.IdealSheafImageEqKer_M03029
import R.BoundarySublistEqConsErase_M96670
import R.FiniteBlowupSequenceOfRelation_M38357
import R.TowerAmbientEmbedding_M28606
import R.SchemeTowerOver_M88987
import R.SchemeIdealPrinciple_M07460
import R.SchemeTowerIdealConditions_M49967
import R.EventuallySiegelFamilyEstimate_M47355
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.IsNoetherianExtendByProduct_M45126
import R.SchemeOverField_M99152
import R.HomCongruenceOfTraceNondegenerate_M94005
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

def boundary_resolution_condition_2 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (P : Scheme.{u})
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (H : P.IdealSheafData) (N : List P.IdealSheafData),
    ideal_sheaves_over_field p (H :: N) →
    ∀ Z : H.subscheme.IdealSheafData,
      boundary_resolution_condition (H.subschemeι ≫ p) Z (N.map (fun D => D.comap H.subschemeι)) →
      boundary_resolution_condition p (ideal_sheaf_image_1 H.subschemeι Z) (H :: N)

theorem iterate_ideal_congr {k : Type u} [Field k] {Y : Scheme.{u}}
    (p q : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.LocallyOfFiniteType q]
    (h : p = q) (r : ℕ) (J : Y.IdealSheafData) :
    iterate_ideal_sheaf_1 k p r J = iterate_ideal_sheaf_1 k q r J := by
  subst h
  rfl

theorem ideal_transform_congr_base {k : Type u} [Field k] {Y : Scheme.{u}}
    (p q : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.LocallyOfFiniteType q]
    (h : p = q) (P : Y.IdealSheafData) (r : ℕ) (J : Y.IdealSheafData) :
    iterate_ideal_sheaf k p P r J = iterate_ideal_sheaf k q P r J := by
  subst h
  rfl

theorem ideal_image_iso {A B : Scheme.{u}} (e : A ≅ B) (J : A.IdealSheafData) :
    ideal_sheaf_image_1 e.hom J = J.comap e.inv := by
  rw [SchemeGeometry_7.ideal_image_iso_eq_comap_inv e.hom J,
    CategoryTheory.IsIso.Iso.inv_hom]

namespace SchemeGeometry

theorem replace_boundary_tower_conditions (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower) :
    boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr 0 = T.structure_morphism_to_spec := by
  have h0 : (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).proj 0 ≫ T.structure_morphism_to_spec = T.structure_morphism_to_spec := by
    rw [SchemeTowerOver.proj_zero_1]
    exact Category.id_comp T.structure_morphism_to_spec
  exact h0

private theorem boundary_comap_id {X : Scheme.{u}} (E : List X.IdealSheafData) :
    List.map (fun D : X.IdealSheafData => D.comap (CategoryTheory.CategoryStruct.id X)) E = E := by
  simp

theorem replace_boundary_tower_compatibility_1 (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower) :
    (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ 0 = E₀ := by
  rw [SchemeTowerOver.transform_list_zero]
  show List.map (fun D : T.scheme.IdealSheafData =>
      D.comap (CategoryTheory.CategoryStruct.id T.scheme)) E₀ = E₀
  exact boundary_comap_id E₀

theorem replace_boundary_sequence_2 (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower) :
    Scheme.Hom.ker (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr 0) = T.boundary.get ⟨j, hj⟩ := by
  rw [boundary_resolution_zero hres hno T j hj I₀ E₀ s hpr]
  exact (Scheme.Hom.ker_comp_of_isIso s.isoZero.hom (T.boundary.get ⟨j, hj⟩).subschemeι).trans
    (Scheme.IdealSheafData.ker_subschemeι _)

private theorem boundary_replacement_condition
    (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower) (t : ℕ) :
    t ≤ s.length →
      AlgebraicGeometry.IsNoetherian ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).obj t) := by
  induction t with
  | zero =>
      intro _
      exact noetherian_of_iso (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).isoZero.symm
  | succ n ih =>
      intro ht
      have hn : n < s.length := ht
      have : AlgebraicGeometry.IsNoetherian ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).obj n) :=
        ih (le_of_lt hn)
      have hlen : n < (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).length := by
        rw [replace_boundary_sequence_1 hres hno T j hj I₀ E₀ s hpr]
        exact hn
      exact noetherian_of_ideal_morphism ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).boundary_lt_eq n hlen)

theorem boundary_replacement_tower (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (t : ℕ) (ht : t ≤ s.length) :
    AlgebraicGeometry.IsNoetherian ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).obj t) :=
  boundary_replacement_condition hres hno T j hj I₀ E₀ s hpr t ht

theorem replace_boundary_tower (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower) (t : ℕ) :
    Scheme.Hom.ker (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t) ≤
      (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t := by
  have key : Scheme.Hom.ker (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t) ≤
      Scheme.Hom.ker ((s.center t).subschemeι ≫
        boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t) := by
    apply Scheme.Hom.le_ker_comp
  have h2 := (ideal_sheaf_image_eq_ker
    (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t) (s.center t)).symm
  have h3 := (boundary_resolution_of_noetherian hres hno T j hj I₀ E₀ s hpr t).symm
  exact le_of_le_of_eq key (h2.trans h3)

theorem boundary_stage_resolution_2 (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structure_morphism_to_spec]
    [AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower) (l : ℕ) :
    resolved_boundary_ideal hres hno T j hj I₀ E₀ s hpr l 0 =
      iterate_ideal_sheaf_1 T.base T.structure_morphism_to_spec l I₀ := by
  unfold resolved_boundary_ideal
  rw [SchemeTowerOver.ideal_transform_tower_zero]
  show (iterate_ideal_sheaf_1 T.base T.structure_morphism_to_spec l I₀).comap
      (CategoryTheory.CategoryStruct.id T.scheme) =
    iterate_ideal_sheaf_1 T.base T.structure_morphism_to_spec l I₀
  simp

theorem resolved_boundary_ideal_zero_eq_transform (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structure_morphism_to_spec]
    [AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower) (t : ℕ) :
    resolved_boundary_ideal hres hno T j hj I₀ E₀ s hpr 0 t =
      (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).ideal_transform_tower I₀ T.mult t := by
  rfl

structure BoundaryResolutionData (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structure_morphism_to_spec]
    [AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower) (t : ℕ) : Prop where
  multiplicity_condition_1 : ∀ l ≤ T.mult, ∀ i < t,
    ∃ B : ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).obj (i + 1)).IdealSheafData,
      pullback_ideal_sheaf ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map i)
          ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center i) ^ (T.mult - l) * B =
        (resolved_boundary_ideal hres hno T j hj I₀ E₀ s hpr l i).comap
          ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map i)
  scheme_bound : j < ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ t).length
  valuation_bound_of_log_derivative : ∀ [h_arg_2696 : AlgebraicGeometry.Smooth
        (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t)]
      [h_arg_11608 : AlgebraicGeometry.LocallyOfFiniteType
        (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t)], ∀ n < T.mult,
      iterate_ideal_sheaf_1 T.base (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t) n
          ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).ideal_transform_tower I₀ T.mult t) ≤
        ⨆ l ≤ n, iterate_ideal_sheaf T.base
          (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t)
          (Scheme.Hom.ker (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t)) (n - l)
          (resolved_boundary_ideal hres hno T j hj I₀ E₀ s hpr l t)
  comap_boundary_ideals :
    List.map (fun D => D.comap (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t))
        (((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ t).eraseIdx j) = s.boundary t
  scheme_ideal_condition_1 : ideal_sheaves_over_field (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t)
      ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ t)
  resolved_boundary_entry_eq : ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ t)[j]'scheme_bound =
      Scheme.Hom.ker (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t)
  smooth_structure_morphism_1 :
    AlgebraicGeometry.Smooth (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t)

namespace BoundaryResolutionData

theorem boundary_resolution_of_smooth {hres : scheme_resolution_property_3.{u}}
    {hno : noetherian_of_ideal_morphism_condition.{u}} {T : SchemeOverField.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structure_morphism_to_spec]
    [AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization}
    {hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower} {t : ℕ}
    (h_loc_4811 : BoundaryResolutionData hres hno T j hj I₀ E₀ s hpr t) :
    ∀ i < t, ∃ B : ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).obj (i + 1)).IdealSheafData,
      pullback_ideal_sheaf ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map i)
          ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center i) ^ T.mult * B =
        ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).ideal_transform_tower I₀ T.mult i).comap
          ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map i) := by
  intro i hi
  obtain ⟨B, hB⟩ := h_loc_4811.multiplicity_condition_1 0 (Nat.zero_le T.mult) i hi
  refine ⟨B, ?_⟩
  rw [← resolved_boundary_ideal_zero_eq_transform hres hno T j hj I₀ E₀ s hpr i, ← hB, Nat.sub_zero]

theorem boundary_resolution_stage {hres : scheme_resolution_property_3.{u}}
    {hno : noetherian_of_ideal_morphism_condition.{u}} {T : SchemeOverField.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structure_morphism_to_spec]
    [AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization}
    {hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower} {t : ℕ}
    (h_loc_4811 : BoundaryResolutionData hres hno T j hj I₀ E₀ s hpr t) (ht : t ≤ s.length) :
    ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).ideal_transform_tower I₀ T.mult t).comap
        (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t) = s.ideal t :=
  SchemeGeometry_7.SchemeGeometry.boundary_step_transform_induction hres hno T j hj I₀ E₀ s hpr t ht h_loc_4811.boundary_resolution_of_smooth

private theorem smooth_of_composite {A B : Scheme.{u}} {f g : A ⟶ B} (h : f = g)
    (hg : AlgebraicGeometry.Smooth g) : AlgebraicGeometry.Smooth f := by
  rw [h]
  exact hg

theorem boundary_resolution_compatibility {hres : scheme_resolution_property_3.{u}}
    {hno : noetherian_of_ideal_morphism_condition.{u}} {T : SchemeOverField.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structure_morphism_to_spec]
    [AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization}
    {hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower} {t : ℕ}
    (h_loc_4811 : BoundaryResolutionData hres hno T j hj I₀ E₀ s hpr t)
    (h_loc_19390 : ideal_sheaf_order_condition T.base T.structure_morphism_to_spec I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (replace_boundary_data T j hj I₀ E₀).theta_value_entry_nonvanishing) (ht : t < s.length) :
    (↑((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t).support :
        Set ↥((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).obj t)) ⊆
      order_at_least_locus ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).ideal_transform_tower I₀ T.mult t) T.mult := by
  have h_loc_23108 : AlgebraicGeometry.Smooth (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t) :=
    h_loc_4811.smooth_structure_morphism_1
  have h_finite_101 : AlgebraicGeometry.LocallyOfFiniteType
      (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t) := inferInstance
  have h_loc_14307 : boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t ≫
        boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t
      = (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t ≫
          (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).proj t) ≫ T.structure_morphism_to_spec :=
    (Category.assoc _ _ _).symm
  have h_lt_1185 : (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t ≫
          (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).proj t) ≫ T.structure_morphism_to_spec
      = (s.structure_morphism_to_spec t ≫ replacement_morphism T j hj I₀ E₀) ≫ T.structure_morphism_to_spec :=
    congrArg (fun f : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).obj t ⟶ T.scheme => f ≫ T.structure_morphism_to_spec)
      (boundary_step_proj hres hno T j hj I₀ E₀ s hpr t)
  have h_loc_18256 : (s.structure_morphism_to_spec t ≫ replacement_morphism T j hj I₀ E₀) ≫ T.structure_morphism_to_spec = s.boundary_structure_morphism t :=
    (Category.assoc _ _ _).trans (IdealBoundarySequence.boundary_structure_map_eq s t).symm
  have hcomp := h_loc_14307.trans (h_lt_1185.trans h_loc_18256)
  have h_loc_13799 : AlgebraicGeometry.Smooth (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t ≫
      boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t) :=
    smooth_of_composite hcomp
      (IdealBoundarySequence.smooth_boundary_morphism scheme_ideal_principle hV s t (le_of_lt ht))
  have hdom := h_loc_4811.valuation_bound_of_log_derivative (T.mult - 1) (by omega)
  have h_loc_4733 : ∀ l < T.mult,
      resolved_boundary_ideal hres hno T j hj I₀ E₀ s hpr l t ^ T.mult ≤
        (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).ideal_transform_tower I₀ T.mult t ^ (T.mult - l) := by
    intro l hl
    exact boundary_replacement_reduction hres hno T j hj I₀ E₀ s hpr h_loc_19390 l hl t
      (le_of_lt ht) h_loc_4811.boundary_resolution_of_smooth (fun i hi => h_loc_4811.multiplicity_condition_1 l (le_of_lt hl) i hi)
  intro x hx
  rw [replace_boundary_tower_invariance hres hno T j hj I₀ E₀ s hpr t] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hy1 : y ∈ order_at_least_locus (s.ideal t) T.mult := by
    have co_mul_vec_eq_map_of_real_mul_vec := s.invariant_boundary_lt_eq t ht
    exact co_mul_vec_eq_map_of_real_mul_vec hy
  have hy2 : y ∈ order_at_least_locus
      (((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).ideal_transform_tower I₀ T.mult t).comap
        (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t)) T.mult := by
    rw [h_loc_4811.boundary_resolution_stage (le_of_lt ht)]
    exact hy1
  exact iterate_transform_power_bound T.base
    (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t)
    (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t) T.mult hm
    ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).ideal_transform_tower I₀ T.mult t)
    (fun l => resolved_boundary_ideal hres hno T j hj I₀ E₀ s hpr l t) hdom h_loc_4733 y hy2

private theorem exists_iso_kernel_subscheme_1 {S X : Scheme.{u}} (f : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion f] :
    ∃ e : S ≅ (Scheme.Hom.ker f).subscheme,
      e.hom ≫ (Scheme.Hom.ker f).subschemeι = f :=
  ⟨asIso f.toImage, f.toImage_imageι⟩

private theorem ideal_sheaf_image_comp {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (J : A.IdealSheafData) :
    ideal_sheaf_image_1 g (ideal_sheaf_image_1 f J) = ideal_sheaf_image_1 (f ≫ g) J :=
  (Scheme.IdealSheafData.map_comp J f g).symm

private theorem closed_immersion_over_spec {k : Type u} [Field k] [CharZero k]
    {P S : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (ι : S ⟶ P) [AlgebraicGeometry.IsClosedImmersion ι]
    (q : S ⟶ Spec (CommRingCat.of k)) (hq : ι ≫ p = q)
    (integral_matrix_candidates : S.IdealSheafData) (AnalyticParametrization : List S.IdealSheafData) (N : List P.IdealSheafData)
    (hN : List.map (fun D : P.IdealSheafData => D.comap ι) N = AnalyticParametrization)
    (h_loc_23664 : ideal_sheaves_over_field p (Scheme.Hom.ker ι :: N))
    (hei_109 : boundary_resolution_condition q integral_matrix_candidates AnalyticParametrization)
    (hlift : boundary_resolution_condition_2.{u}) :
    boundary_resolution_condition p (ideal_sheaf_image_1 ι integral_matrix_candidates) (Scheme.Hom.ker ι :: N) := by
  obtain ⟨e, he⟩ := exists_iso_kernel_subscheme_1 ι
  have hinv : e.inv ≫ ι = (Scheme.Hom.ker ι).subschemeι := by
    have h := congrArg (fun m => e.inv ≫ m) he.symm
    simpa using h
  have hq' : e.inv ≫ q = (Scheme.Hom.ker ι).subschemeι ≫ p := by
    rw [← hq, ← Category.assoc, hinv]
  have hlist : List.map (fun D : S.IdealSheafData => D.comap e.inv) AnalyticParametrization
      = List.map (fun D : P.IdealSheafData =>
          D.comap (Scheme.Hom.ker ι).subschemeι) N := by
    rw [← hN, List.map_map]
    refine List.map_congr_left ?_
    intro D _
    show (D.comap ι).comap e.inv = D.comap (Scheme.Hom.ker ι).subschemeι
    rw [← hinv]
    simp
  have int_109 : boundary_resolution_condition ((Scheme.Hom.ker ι).subschemeι ≫ p) (integral_matrix_candidates.comap e.inv)
      (List.map (fun D : P.IdealSheafData =>
        D.comap (Scheme.Hom.ker ι).subschemeι) N) := by
    have h := boundary_resolution_of_iso q e.symm integral_matrix_candidates AnalyticParametrization hei_109
    simp only [Iso.symm_hom] at h
    rw [hq', hlist] at h
    exact h
  have hfin := hlift k P p (Scheme.Hom.ker ι) N h_loc_23664 (integral_matrix_candidates.comap e.inv) int_109
  have h_loc_2541 : ideal_sheaf_image_1 (Scheme.Hom.ker ι).subschemeι (integral_matrix_candidates.comap e.inv)
      = ideal_sheaf_image_1 ι integral_matrix_candidates := by
    rw [← ideal_image_iso e integral_matrix_candidates, ideal_sheaf_image_comp e.hom _ integral_matrix_candidates, he]
  rwa [h_loc_2541] at hfin

theorem boundary_resolution_char_zero {hres : scheme_resolution_property_3.{u}}
    {hno : noetherian_of_ideal_morphism_condition.{u}} {T : SchemeOverField.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structure_morphism_to_spec]
    [AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization}
    {hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower} {t : ℕ}
    (h_loc_4811 : BoundaryResolutionData hres hno T j hj I₀ E₀ s hpr t)
    (hlift : boundary_resolution_condition_2.{u}) (ht : t < s.length) :
    boundary_resolution_condition (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t)
      ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t)
      (Scheme.Hom.ker (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t) ::
        ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ t).eraseIdx j) := by
  have hsmooth : AlgebraicGeometry.Smooth (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t) :=
    h_loc_4811.smooth_structure_morphism_1
  have h_loc_15854 : ideal_sheaves_over_field (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t)
      (Scheme.Hom.ker (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t) ::
        ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ t).eraseIdx j) := by
    have h1 := boundary_sublist_over_field (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t)
      ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ t) j h_loc_4811.scheme_bound h_loc_4811.scheme_ideal_condition_1
    rwa [boundary_sublist_eq_cons_erase _ _ h_loc_4811.scheme_bound, h_loc_4811.resolved_boundary_entry_eq] at h1
  have h_loc_14307 : boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t ≫
        boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t
      = (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t ≫
          (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).proj t) ≫ T.structure_morphism_to_spec :=
    (Category.assoc _ _ _).symm
  have h_lt_1185 : (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t ≫
          (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).proj t) ≫ T.structure_morphism_to_spec
      = (s.structure_morphism_to_spec t ≫ replacement_morphism T j hj I₀ E₀) ≫ T.structure_morphism_to_spec :=
    congrArg (fun f : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).obj t ⟶ T.scheme => f ≫ T.structure_morphism_to_spec)
      (boundary_step_proj hres hno T j hj I₀ E₀ s hpr t)
  have h_loc_18256 : (s.structure_morphism_to_spec t ≫ replacement_morphism T j hj I₀ E₀) ≫ T.structure_morphism_to_spec = s.boundary_structure_morphism t :=
    (Category.assoc _ _ _).trans (IdealBoundarySequence.boundary_structure_map_eq s t).symm
  have hq : boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t ≫
      boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t = s.boundary_structure_morphism t :=
    h_loc_14307.trans (h_lt_1185.trans h_loc_18256)
  have hei_109 : boundary_resolution_condition (s.boundary_structure_morphism t) (s.center t) (s.boundary t) := by
    rw [IdealBoundarySequence.boundary_structure_map_eq]
    exact s.boundary_open_subscheme_property t ht
  rw [boundary_resolution_of_noetherian hres hno T j hj I₀ E₀ s hpr t]
  exact closed_immersion_over_spec (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t)
    (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t) (s.boundary_structure_morphism t) hq (s.center t)
    (s.boundary t) (((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ t).eraseIdx j)
    h_loc_4811.comap_boundary_ideals h_loc_15854 hei_109 hlift

theorem boundary_component_resolution {hres : scheme_resolution_property_3.{u}}
    {hno : noetherian_of_ideal_morphism_condition.{u}} {T : SchemeOverField.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structure_morphism_to_spec]
    [AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization}
    {hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower} {t : ℕ}
    (h_loc_4811 : BoundaryResolutionData hres hno T j hj I₀ E₀ s hpr t)
    (hlift : boundary_resolution_condition_2.{u}) (ht : t < s.length) :
    boundary_resolution_condition (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t)
      ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t)
      ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ t) := by
  have hcons := boundary_resolution_char_zero h_loc_4811 hlift ht
  refine boundary_resolution_of_sublist (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t)
      ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t)
      ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ t) j h_loc_4811.scheme_bound ?_
  rw [boundary_sublist_eq_cons_erase _ j h_loc_4811.scheme_bound, h_loc_4811.resolved_boundary_entry_eq]
  exact hcons

theorem boundary_resolution_ideal
    {hres : scheme_resolution_property_3.{u}}
    {hno : noetherian_of_ideal_morphism_condition.{u}} {T : SchemeOverField.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structure_morphism_to_spec]
    [AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization}
    {hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower} {t : ℕ}
    (h_loc_4811 : BoundaryResolutionData hres hno T j hj I₀ E₀ s hpr t)
    (h_loc_19390 : ideal_sheaf_order_condition T.base T.structure_morphism_to_spec I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (replace_boundary_data T j hj I₀ E₀).theta_value_entry_nonvanishing) (hlift : boundary_resolution_condition_2.{u})
    (ht : t < s.length) (l : ℕ) (hl : l ≤ T.mult) :
    ∃ B : ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).obj (t + 1)).IdealSheafData,
      pullback_ideal_sheaf ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t)
          ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t) ^ (T.mult - l) * B =
        (resolved_boundary_ideal hres hno T j hj I₀ E₀ s hpr l t).comap
          ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t) := by
  rcases hl.lt_or_eq with hlt | h
  · have h_loc_7793 : AlgebraicGeometry.Smooth
        ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.structure_morphism_to_spec) := h_loc_4811.smooth_structure_morphism_1
    have h_loc_12189 : AlgebraicGeometry.IsNoetherian
        ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).obj (t + 1)) :=
      boundary_replacement_tower hres hno T j hj I₀ E₀ s hpr (t + 1) ht
    have ten_101 := boundary_replacement_reduction hres hno T j hj I₀ E₀ s hpr h_loc_19390 l hlt t
      (le_of_lt ht) h_loc_4811.boundary_resolution_of_smooth (h_loc_4811.multiplicity_condition_1 l hl)
    have hcos := order_locus_subset_of_pow_le T.base
      ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.structure_morphism_to_spec)
      (resolved_boundary_ideal hres hno T j hj I₀ E₀ s hpr l t)
      ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).ideal_transform_tower I₀ T.mult t) l T.mult hlt ten_101
    have h_loc_11950 := (boundary_resolution_compatibility h_loc_4811 h_loc_19390 hm hV ht).trans hcos
    have hlen : t < (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).length := by
      rw [replace_boundary_sequence_1 hres hno T j hj I₀ E₀ s hpr]
      exact ht
    exact SchemeTowerOver.tower_step_noetherian (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr)
      T.structure_morphism_to_spec (iterate_ideal_sheaf_1 T.base T.structure_morphism_to_spec l I₀) (T.mult - l) t hlen
      ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ t) (boundary_component_resolution h_loc_4811 hlift ht) h_loc_11950
  · refine ⟨(resolved_boundary_ideal hres hno T j hj I₀ E₀ s hpr l t).comap
      ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t), ?_⟩
    rw [h, Nat.sub_self, pow_zero, one_mul]

theorem boundary_stage_resolution_aux {hres : scheme_resolution_property_3.{u}}
    {hno : noetherian_of_ideal_morphism_condition.{u}} {T : SchemeOverField.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structure_morphism_to_spec]
    [AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization}
    {hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower} {t : ℕ}
    (h_loc_4811 : BoundaryResolutionData hres hno T j hj I₀ E₀ s hpr t)
    (h_loc_19390 : ideal_sheaf_order_condition T.base T.structure_morphism_to_spec I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (replace_boundary_data T j hj I₀ E₀).theta_value_entry_nonvanishing) (hlift : boundary_resolution_condition_2.{u})
    (ht : t < s.length) (l : ℕ) (hl : l ≤ T.mult) :
    resolved_boundary_ideal hres hno T j hj I₀ E₀ s hpr l t ≤
      (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t ^ (T.mult - l) := by
  rcases hl.lt_or_eq with hlt | h
  · have h_loc_7793 : AlgebraicGeometry.Smooth
        (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t) := h_loc_4811.smooth_structure_morphism_1
    have ten_101 := boundary_replacement_reduction hres hno T j hj I₀ E₀ s hpr h_loc_19390 l hlt t
      (le_of_lt ht) h_loc_4811.boundary_resolution_of_smooth (h_loc_4811.multiplicity_condition_1 l hl)
    have hcos := order_locus_subset_of_pow_le T.base
      (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t)
      (resolved_boundary_ideal hres hno T j hj I₀ E₀ s hpr l t)
      ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).ideal_transform_tower I₀ T.mult t) l T.mult hlt ten_101
    exact ideal_boundary_of_smooth_center (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t)
      ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t)
      (resolved_boundary_ideal hres hno T j hj I₀ E₀ s hpr l t)
      ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ t) (boundary_component_resolution h_loc_4811 hlift ht)
      (T.mult - l) ((boundary_resolution_compatibility h_loc_4811 h_loc_19390 hm hV ht).trans hcos)
  · rw [h, Nat.sub_self, pow_zero]
    exact le_top

end BoundaryResolutionData

private theorem boundary_comap_comp {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (L : List C.IdealSheafData) :
    List.map (fun D : B.IdealSheafData => D.comap f)
        (List.map (fun D : C.IdealSheafData => D.comap g) L)
      = List.map (fun D : C.IdealSheafData => D.comap (f ≫ g)) L := by
  rw [List.map_map]
  refine List.map_congr_left ?_
  intro D _
  simp

theorem smooth_boundary_index_condition (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structure_morphism_to_spec]
    [AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec] [CharZero T.base]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (h_loc_16118 : ideal_sheaves_over_field T.structure_morphism_to_spec E₀) (h_le_5530 : j < E₀.length)
    (h_loc_13102 : E₀[j]'h_le_5530 = T.boundary[j]'hj)
    (h_loc_22376 : (E₀.eraseIdx j).take (T.boundary.length - 1) = E₀.eraseIdx j) :
    BoundaryResolutionData hres hno T j hj I₀ E₀ s hpr 0 := by
  have noe_100 : (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ 0 = E₀ :=
    replace_boundary_tower_compatibility_1 hres hno T j hj I₀ E₀ s hpr
  have eval2_smul_of_is_homogeneous : boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr 0 = T.structure_morphism_to_spec :=
    replace_boundary_tower_conditions hres hno T j hj I₀ E₀ s hpr
  have : @AlgebraicGeometry.LocallyOfFiniteType
      ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).obj 0)
      (Spec (CommRingCat.of T.base)) T.structure_morphism_to_spec :=
    ‹AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec›
  have h_loc_13786 : (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).ideal_transform_tower I₀ T.mult 0 = I₀ := by
    rw [SchemeTowerOver.ideal_transform_tower_zero]
    show I₀.comap (CategoryTheory.CategoryStruct.id T.scheme) = I₀
    simp
  have h_loc_24493 : (replace_boundary_data T j hj I₀ E₀).boundary
      = List.map (fun D : T.scheme.IdealSheafData =>
          D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
          ((E₀.eraseIdx j).take (T.boundary.length - 1)) := rfl
  have hei_109 : (replace_boundary_data T j hj I₀ E₀).boundary
      = List.map (fun D : T.scheme.IdealSheafData =>
          D.comap (T.boundary.get ⟨j, hj⟩).subschemeι) (E₀.eraseIdx j) :=
    h_loc_24493.trans (congrArg (List.map (fun D : T.scheme.IdealSheafData =>
      D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)) h_loc_22376)
  have h_loc_15115 : List.map (fun D : (replace_boundary_data T j hj I₀ E₀).scheme.IdealSheafData =>
        D.comap s.isoZero.hom) (replace_boundary_data T j hj I₀ E₀).boundary
      = List.map (fun D : T.scheme.IdealSheafData =>
        D.comap (s.isoZero.hom ≫ (T.boundary.get ⟨j, hj⟩).subschemeι)) (E₀.eraseIdx j) :=
    (congrArg (List.map (fun D : (replace_boundary_data T j hj I₀ E₀).scheme.IdealSheafData =>
        D.comap s.isoZero.hom)) hei_109).trans
      (boundary_comap_comp s.isoZero.hom (T.boundary.get ⟨j, hj⟩).subschemeι (E₀.eraseIdx j))
  refine
    { multiplicity_condition_1 := ?_
      scheme_bound := by rw [noe_100]; exact h_le_5530
      valuation_bound_of_log_derivative := ?_
      comap_boundary_ideals := ?_
      scheme_ideal_condition_1 := ?_
      resolved_boundary_entry_eq := ?_
      smooth_structure_morphism_1 := ?_ }
  · intro l _ i hi
    exact absurd hi (Nat.not_lt_zero i)
  · intro _ _ n _
    have h1 : iterate_ideal_sheaf_1 T.base (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr 0) n
          ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).ideal_transform_tower I₀ T.mult 0)
        = iterate_ideal_sheaf_1 T.base T.structure_morphism_to_spec n
          ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).ideal_transform_tower I₀ T.mult 0) :=
      iterate_ideal_congr _ _ eval2_smul_of_is_homogeneous n _
    have h2 : iterate_ideal_sheaf_1 T.base T.structure_morphism_to_spec n
          ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).ideal_transform_tower I₀ T.mult 0)
        = iterate_ideal_sheaf_1 T.base T.structure_morphism_to_spec n I₀ := by
      rw [h_loc_13786]
    have h3 : iterate_ideal_sheaf_1 T.base T.structure_morphism_to_spec n I₀
        = resolved_boundary_ideal hres hno T j hj I₀ E₀ s hpr n 0 :=
      (boundary_stage_resolution_2 hres hno T j hj I₀ E₀ s hpr n).symm
    refine le_iSup₂_of_le n le_rfl ?_
    rw [Nat.sub_self, iterate_ideal_sheaf_zero]
    exact le_of_eq (h1.trans (h2.trans h3))
  · rw [noe_100, boundary_resolution_zero hres hno T j hj I₀ E₀ s hpr,
      IdealBoundarySequence.boundary_zero s]
    exact h_loc_15115.symm
  · rw [noe_100, eval2_smul_of_is_homogeneous]
    exact h_loc_16118
  · rw [replace_boundary_sequence_2 hres hno T j hj I₀ E₀ s hpr]
    simp only [noe_100]
    exact h_loc_13102
  · rw [eval2_smul_of_is_homogeneous]
    exact ‹AlgebraicGeometry.Smooth T.structure_morphism_to_spec›

end SchemeGeometry

end SchemeGeometry_7

end
