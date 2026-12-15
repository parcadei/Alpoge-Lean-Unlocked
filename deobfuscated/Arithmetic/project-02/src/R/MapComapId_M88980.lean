import Mathlib
import R.SchemeResolutionProperty_M25534
import R.IdealSheafPullbackEqComap_M66304
import R.TransformBoundaryLength_M82921
import R.EtaleCoordinateChart_M97060
import R.TransformListTopCons_M72361
import R.MemOrderAtLeastLocus_M29553
import R.MatrixMeasureMulLe_M80962
import R.StableUnderBaseChangedEndomorphism_M91027
import R.RestrictPullbackEqStratumIdeal_M20857
import R.BoundaryStepMapEqComp_M40691
import R.ContDiffClmApplyOfContDiff_M10244
import R.SchemeReductionPrinciples_M51575
import R.BoundaryIdealsEq_M76172
import R.EventuallySiegelFamilyEstimate_M65616
import R.OrderLocusSubsetOfPowLe_M14553
import R.ExistsPointOfPrimeIdeal_M67829
import R.BoundaryComponentResolution_M19742
import R.ResolutionStepOfSmooth_M71623
import R.BoundaryResolutionData_M68970
import R.LocalSqErrorCutoffEstimate_M53264
import R.IdealSheafImageEqKer_M03029
import R.TowerAmbientEmbedding_M28606
import R.SchemeTowerOver_M88987
import R.SchemeTowerIdealConditions_M49967
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.SemilinearDegreeTransfer_M95436
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

namespace SchemeGeometry

private theorem transform_ideal_list_append_top {X : Scheme.{u}} (L : List X.IdealSheafData)
    (D : X.IdealSheafData) (hD : D = ⊤) : transform_ideal_list (L ++ [D]) = transform_ideal_list L := by
  subst hD
  unfold transform_ideal_list
  simp [List.filter_append]

private theorem comap_of_eq_identity {X : Scheme.{u}} (I : X.IdealSheafData) (g : X ⟶ X)
    (hg : g = CategoryTheory.CategoryStruct.id X) : I.comap g = I := by
  subst hg
  exact Scheme.IdealSheafData.comap_id I

private theorem map_comap_id {X : Scheme.{u}} (L : List X.IdealSheafData) :
    List.map (fun D => D.comap (CategoryTheory.CategoryStruct.id X)) L = L := by
  induction L with
  | nil => rfl
  | cons a l ih =>
      rw [List.map_cons, ih]
      exact congrArg (fun D => D :: l) (Scheme.IdealSheafData.comap_id a)

private theorem comap_triple_comp {A B C E : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ E)
    (D : E.IdealSheafData) :
    D.comap (CategoryTheory.CategoryStruct.comp f (CategoryTheory.CategoryStruct.comp g h))
      = ((D.comap h).comap g).comap f := by
  rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]

private theorem map_comap_threefold {A B C E : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ E)
    (L : List E.IdealSheafData) :
    List.map (fun D => D.comap f)
        (List.map (fun D => D.comap g) (List.map (fun D => D.comap h) L))
      = List.map (fun D => ((D.comap h).comap g).comap f) L := by
  induction L with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, ih]

private theorem ker_restrict_comp_iso {A B C : Scheme.{u}} (e : A ≅ B) (V : B.Opens)
    (g : B ⟶ C) :
    Scheme.Hom.ker (CategoryTheory.CategoryStruct.comp (Scheme.Opens.ι (e.hom ⁻¹ᵁ V))
        (CategoryTheory.CategoryStruct.comp e.hom g))
      = Scheme.Hom.ker (CategoryTheory.CategoryStruct.comp (Scheme.Opens.ι V) g) := by
  have : IsIso (e.hom ∣_ V) := inferInstance
  have h1 : CategoryTheory.CategoryStruct.comp (Scheme.Opens.ι (e.hom ⁻¹ᵁ V))
      (CategoryTheory.CategoryStruct.comp e.hom g)
      = CategoryTheory.CategoryStruct.comp (e.hom ∣_ V)
        (CategoryTheory.CategoryStruct.comp (Scheme.Opens.ι V) g) := by
    rw [← CategoryTheory.Category.assoc (e.hom ∣_ V) (Scheme.Opens.ι V) g, morphismRestrict_ι,
      CategoryTheory.Category.assoc]
  rw [h1]
  exact Scheme.Hom.ker_comp_of_isIso ..

private theorem ker_subscheme_restrict_congr {X : Scheme.{u}} (Z J Z' J' : X.IdealSheafData)
    (int_109 : Z' = Z) (blo_104 : J' = J) :
    Scheme.Hom.ker (CategoryTheory.CategoryStruct.comp
        (Scheme.Opens.ι ((TopologicalSpace.Opens.map J'.subschemeι.base).obj Z'.support.compl))
        J'.subschemeι)
      = Scheme.Hom.ker (CategoryTheory.CategoryStruct.comp
        (Scheme.Opens.ι ((TopologicalSpace.Opens.map J.subschemeι.base).obj Z.support.compl))
        J.subschemeι) := by
  subst int_109
  subst blo_104
  rfl

private def boundary_stage_morphism (T : SchemeOverField.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    (boundary_stage T j hj).scheme ⟶ T.scheme :=
  (T.boundary.get ⟨j, hj⟩).subschemeι

private theorem boundary_comap_id_relation (T : SchemeOverField.{u}) (j : ℕ)
    (hj : j < T.boundary.length) :
    boundary_ideal T j hj =
      semilinear_degree_transfer ((T.ideal.comap (CategoryTheory.CategoryStruct.id T.scheme)).comap
          (CategoryTheory.CategoryStruct.id T.scheme))
        (pullback_ideal_sheaf (CategoryTheory.CategoryStruct.id T.scheme) (boundary_ideal_sheaf T j hj)) T.mult :=
  rfl

private theorem boundary_at_index_relation (T : SchemeOverField.{u}) (j : ℕ)
    (hj : j < T.boundary.length) :
    boundary_at_index T j hj =
      List.map (transform_ideal_sheaf (CategoryTheory.CategoryStruct.id T.scheme) (boundary_ideal_sheaf T j hj))
          (List.map (fun D => D.comap (CategoryTheory.CategoryStruct.id T.scheme)) T.boundary) ++
        [pullback_ideal_sheaf (CategoryTheory.CategoryStruct.id T.scheme) (boundary_ideal_sheaf T j hj)] :=
  rfl

private theorem boundary_erase_index_take (T : SchemeOverField.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    (boundary_stage T j hj).boundary =
      List.map (fun D => D.comap (boundary_stage_morphism T j hj))
        (List.take (T.boundary.length - 1) ((boundary_at_index T j hj).eraseIdx j)) :=
  rfl

private theorem pullback_center_pow_mul_of_section {X : Scheme.{u}} (I Z J : X.IdealSheafData)
    (m : ℕ) (blo_104 : Z ^ m * J = I) (f g : X ⟶ X)
    (hf : f = CategoryTheory.CategoryStruct.id X)
    (hg : g = CategoryTheory.CategoryStruct.id X) :
    pullback_ideal_sheaf f Z ^ m * J = (I.comap g).comap f := by
  have h1 : pullback_ideal_sheaf f Z = Z := by
    rw [ideal_sheaf_pullback_eq_comap]
    exact comap_of_eq_identity Z f hf
  have h2 : (I.comap g).comap f = I := by
    rw [comap_of_eq_identity I g hg]
    exact comap_of_eq_identity I f hf
  rw [h1, h2]
  exact blo_104

private theorem support_subset_order_locus_of_section {X : Scheme.{u}} (I Z : X.IdealSheafData)
    (m : ℕ) (h : ((Z.support : Set ↥X)) ⊆ order_at_least_locus I m) (g : X ⟶ X)
    (hg : g = CategoryTheory.CategoryStruct.id X) :
    ((Z.support : Set ↥X)) ⊆ order_at_least_locus (I.comap g) m := by
  rw [comap_of_eq_identity I g hg]
  exact h

private theorem boundary_ideal_eq_degree_transfer (T : SchemeOverField.{u}) (j : ℕ)
    (hj : j < T.boundary.length) :
    boundary_ideal T j hj = semilinear_degree_transfer T.ideal (boundary_ideal_sheaf T j hj) T.mult := by
  have h1 : (T.ideal.comap (CategoryTheory.CategoryStruct.id T.scheme)).comap
      (CategoryTheory.CategoryStruct.id T.scheme) = T.ideal := by
    rw [comap_of_eq_identity T.ideal (CategoryTheory.CategoryStruct.id T.scheme) rfl]
    exact comap_of_eq_identity T.ideal (CategoryTheory.CategoryStruct.id T.scheme) rfl
  have h2 : pullback_ideal_sheaf (CategoryTheory.CategoryStruct.id T.scheme) (boundary_ideal_sheaf T j hj)
      = boundary_ideal_sheaf T j hj := by
    rw [ideal_sheaf_pullback_eq_comap]
    exact comap_of_eq_identity (boundary_ideal_sheaf T j hj) (CategoryTheory.CategoryStruct.id T.scheme) rfl
  rw [boundary_comap_id_relation, h1, h2]

private theorem boundary_pow_mul_residual (T : SchemeOverField.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (hfac : ∃ J, boundary_ideal_sheaf T j hj ^ T.mult * J = T.ideal) :
    boundary_ideal_sheaf T j hj ^ T.mult * boundary_ideal T j hj = T.ideal := by
  rw [boundary_ideal_eq_degree_transfer]
  exact pow_mul_quotient T.ideal (boundary_ideal_sheaf T j hj) T.mult hfac

private theorem boundary_order_of_normalized_basis (T : SchemeOverField.{u})
    [AlgebraicGeometry.Smooth T.structure_morphism_to_spec] [AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec]
    (h_loc_11950 : ∀ x : ↥T.scheme, ideal_order_at T.ideal x ≤ (T.mult : ℕ∞))
    (h_loc_19390 : ideal_sheaf_order_condition T.base T.structure_morphism_to_spec T.ideal T.mult)
    (j : ℕ) (hj : j < T.boundary.length)
    (hfac : ∃ J, boundary_ideal_sheaf T j hj ^ T.mult * J = T.ideal) :
    ideal_sheaf_order_condition T.base T.structure_morphism_to_spec (boundary_ideal T j hj) T.mult :=
  order_bound_of_power_factorization T.base T.structure_morphism_to_spec (boundary_ideal_sheaf T j hj) T.ideal (boundary_ideal T j hj) T.mult
    (boundary_pow_mul_residual T j hj hfac).symm h_loc_11950 h_loc_19390

private theorem replace_boundary_tower_compatibility (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower) (t : ℕ) :
    boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t =
      CategoryTheory.CategoryStruct.comp ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).proj t)
        T.structure_morphism_to_spec :=
  rfl

private def boundary_stage_open (T : SchemeOverField.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    ((boundary_stage T j hj).scheme).Opens :=
  (TopologicalSpace.Opens.map (boundary_stage_morphism T j hj).base).obj (boundary_ideal_sheaf T j hj).support.compl

private def specialization_open (T : SchemeOverField.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (s : (boundary_stage T j hj).UltrafilterSpecialization) : (s.toBlowupSequence_1.extend_by_product 0).Opens :=
  s.isoZero.hom ⁻¹ᵁ boundary_stage_open T j hj

private theorem initial_specialization_mem_iff (T : SchemeOverField.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (s : (boundary_stage T j hj).UltrafilterSpecialization) (x : ↥(s.toBlowupSequence_1.extend_by_product 0)) :
    x ∈ (specialization_open T j hj s : Set ↥(s.toBlowupSequence_1.extend_by_product 0)) ↔
      (boundary_stage_morphism T j hj (s.isoZero.hom x)) ∉ ((boundary_ideal_sheaf T j hj).support : Set ↥T.scheme) :=
  Iff.rfl

private theorem is_closed_specialization_open (T : SchemeOverField.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (s : (boundary_stage T j hj).UltrafilterSpecialization)
    (hopen : IsOpen (⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹'
      ((boundary_ideal_sheaf T j hj).support : Set ↥T.scheme))) :
    IsClosed ((specialization_open T j hj s : Set ↥(s.toBlowupSequence_1.extend_by_product 0))) := by
  have h1 : ((specialization_open T j hj s : Set ↥(s.toBlowupSequence_1.extend_by_product 0)))
      = (⇑s.isoZero.hom ⁻¹' (⇑(boundary_stage_morphism T j hj) ⁻¹'
          ((boundary_ideal_sheaf T j hj).support : Set ↥T.scheme)))ᶜ := rfl
  rw [h1]
  exact (hopen.preimage (Scheme.Hom.continuous s.isoZero.hom)).isClosed_compl

private theorem initial_support_of_boundary_factor (T : SchemeOverField.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (s : (boundary_stage T j hj).UltrafilterSpecialization)
    (h_loc_11950 : ∀ x : ↥T.scheme, ideal_order_at T.ideal x ≤ (T.mult : ℕ∞))
    (hfac : ∃ J, boundary_ideal_sheaf T j hj ^ T.mult * J = T.ideal) :
    (((s.ideal 0).support : Set ↥(s.toBlowupSequence_1.extend_by_product 0))) ⊆
      ((specialization_open T j hj s : Set ↥(s.toBlowupSequence_1.extend_by_product 0))) := by
  intro x hx
  have h_loc_15822 : T.ideal = boundary_ideal_sheaf T j hj ^ T.mult * boundary_ideal T j hj :=
    (boundary_pow_mul_residual T j hj hfac).symm
  have h1 : s.ideal 0 = ((boundary_stage T j hj).ideal).comap s.isoZero.hom := s.eq_zero_of_pderiv_closed
  rw [h1] at hx
  have h2 : s.isoZero.hom x ∈ (((boundary_stage T j hj).ideal).support : Set _) :=
    (Scheme.IdealSheafData.mem_support_comap_of_mem_support ..).1 hx
  have h3 : boundary_stage_morphism T j hj (s.isoZero.hom x) ∈ ((boundary_ideal T j hj).support : Set _) :=
    (Scheme.IdealSheafData.mem_support_comap_of_mem_support ..).1 h2
  have hfin : (boundary_stage_morphism T j hj (s.isoZero.hom x))
      ∉ ((boundary_ideal_sheaf T j hj).support : Set ↥T.scheme) := by
    intro hmem
    exact not_mem_residual_support_of_order_bound (boundary_ideal_sheaf T j hj) T.ideal
      (boundary_ideal T j hj) T.mult h_loc_15822 h_loc_11950 hmem h3
  exact (initial_specialization_mem_iff T j hj s x).mpr hfin

private theorem boundary_transform_of_ideal_morphism (T : SchemeOverField.{u}) [AlgebraicGeometry.IsNoetherian T.scheme]
    (j : ℕ) (hj : j < T.boundary.length)
    (hb : ideal_morphism_condition (CategoryTheory.CategoryStruct.id T.scheme) (boundary_ideal_sheaf T j hj))
    (h_loc_14102 : ideal_sheaves_over_field T.structure_morphism_to_spec T.boundary)
    (h_loc_23664 : boundary_resolution_condition T.structure_morphism_to_spec (boundary_ideal_sheaf T j hj) T.boundary) :
    ideal_sheaves_over_field T.structure_morphism_to_spec (boundary_at_index T j hj) := by
  have hE : ideal_sheaves_over_field T.structure_morphism_to_spec
      (List.map (fun D => D.comap (CategoryTheory.CategoryStruct.id T.scheme)) T.boundary) := by
    rw [map_comap_id]
    exact h_loc_14102
  have h_loc_11651 : boundary_resolution_condition T.structure_morphism_to_spec (boundary_ideal_sheaf T j hj)
      (List.map (fun D => D.comap (CategoryTheory.CategoryStruct.id T.scheme)) T.boundary) := by
    rw [map_comap_id]
    exact h_loc_23664
  have h := boundary_resolution_blowup_step T.structure_morphism_to_spec
    (CategoryTheory.CategoryStruct.id T.scheme) (boundary_ideal_sheaf T j hj)
    (List.map (fun D => D.comap (CategoryTheory.CategoryStruct.id T.scheme)) T.boundary) hb hE h_loc_11651
  rw [CategoryTheory.Category.id_comp] at h
  rw [boundary_at_index_relation]
  exact h

private theorem lt_boundary_at_index_length (T : SchemeOverField.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    j < (boundary_at_index T j hj).length := by
  rw [boundary_at_index_relation, List.length_append, List.length_map, List.length_map,
    List.length_singleton]
  omega

private theorem boundary_transform_identity_list (T : SchemeOverField.{u}) (j : ℕ)
    (hj : j < T.boundary.length) :
    boundary_at_index T j hj =
      List.map (transform_ideal_sheaf (CategoryTheory.CategoryStruct.id T.scheme) (boundary_ideal_sheaf T j hj))
          T.boundary ++
        [pullback_ideal_sheaf (CategoryTheory.CategoryStruct.id T.scheme) (boundary_ideal_sheaf T j hj)] := by
  rw [boundary_at_index_relation, map_comap_id]

private theorem lt_transformed_boundary_length (T : SchemeOverField.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    j < (List.map (transform_ideal_sheaf (CategoryTheory.CategoryStruct.id T.scheme)
      (boundary_ideal_sheaf T j hj)) T.boundary).length := by
  rw [List.length_map]
  exact hj

private theorem compatible_tower_admissibility (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (boundary_stage T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower) :
    local_resolution_morphism T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hres hno hpr
        (specialization_open T j hj s) 0 =
      CategoryTheory.CategoryStruct.comp (Scheme.Opens.ι (specialization_open T j hj s))
        (CategoryTheory.CategoryStruct.comp s.isoZero.hom (boundary_stage_morphism T j hj)) := by
  have e0 := boundary_resolution_zero hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr
  rw [boundary_resolution_restriction]
  exact congrArg (fun g => CategoryTheory.CategoryStruct.comp
    (Scheme.Opens.ι (specialization_open T j hj s)) g) e0

private theorem resolution_tower_admissibility_1 (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (boundary_stage T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (D : T.scheme.IdealSheafData) :
    D.comap (local_resolution_morphism T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hres hno hpr
        (specialization_open T j hj s) 0) =
      ((D.comap (boundary_stage_morphism T j hj)).comap s.isoZero.hom).comap
        (Scheme.Opens.ι (specialization_open T j hj s)) := by
  refine Eq.trans (congrArg (fun f => D.comap f)
    (compatible_tower_admissibility hres hno T j hj s hpr)) ?_
  exact comap_triple_comp (Scheme.Opens.ι (specialization_open T j hj s)) s.isoZero.hom (boundary_stage_morphism T j hj) D

private theorem admissible_tower_boundary_transfer (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (boundary_stage T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower) :
    (boundary_at_index T j hj)[j]'(lt_boundary_at_index_length T j hj) =
      Scheme.Hom.ker (local_resolution_morphism T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hres hno
        hpr (specialization_open T j hj s) 0) := by
  have hL : (boundary_at_index T j hj)[j]'(lt_boundary_at_index_length T j hj)
      = transform_ideal_sheaf (CategoryTheory.CategoryStruct.id T.scheme) (boundary_ideal_sheaf T j hj)
          (T.boundary.get ⟨j, hj⟩) := by
    simp only [boundary_transform_identity_list T j hj, List.get_eq_getElem]
    rw [List.getElem_append_left (lt_transformed_boundary_length T j hj), List.getElem_map]
  have hA : transform_ideal_sheaf (CategoryTheory.CategoryStruct.id T.scheme) (boundary_ideal_sheaf T j hj)
        (T.boundary.get ⟨j, hj⟩)
      = Scheme.Hom.ker (CategoryTheory.CategoryStruct.comp
          (Scheme.Opens.ι (boundary_stage_open T j hj)) (boundary_stage_morphism T j hj)) := by
    rw [transform_eq_kernel, transform_inclusion_eq_comp, transform_open_eq_preimage]
    exact ker_subscheme_restrict_congr (boundary_ideal_sheaf T j hj) (T.boundary.get ⟨j, hj⟩)
      ((boundary_ideal_sheaf T j hj).comap (CategoryTheory.CategoryStruct.id T.scheme))
      ((T.boundary.get ⟨j, hj⟩).comap (CategoryTheory.CategoryStruct.id T.scheme))
      (Scheme.IdealSheafData.comap_id _) (Scheme.IdealSheafData.comap_id _)
  have exists_det_difference_representation : Scheme.Hom.ker (local_resolution_morphism T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s
        hres hno hpr (specialization_open T j hj s) 0)
      = Scheme.Hom.ker (CategoryTheory.CategoryStruct.comp
          (Scheme.Opens.ι (boundary_stage_open T j hj)) (boundary_stage_morphism T j hj)) := by
    refine Eq.trans (congrArg (fun f => Scheme.Hom.ker f)
      (compatible_tower_admissibility hres hno T j hj s hpr)) ?_
    exact ker_restrict_comp_iso s.isoZero (boundary_stage_open T j hj) (boundary_stage_morphism T j hj)
  rw [hL, hA]
  exact exists_det_difference_representation.symm

private theorem admissible_tower_ideal_transfer (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (boundary_stage T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower) :
    transform_ideal_list (List.map (fun D => D.comap (local_resolution_morphism T j hj (boundary_ideal T j hj)
          (boundary_at_index T j hj) s hres hno hpr (specialization_open T j hj s) 0))
        ((boundary_at_index T j hj).eraseIdx j)) =
      transform_ideal_list (List.map (fun D => D.comap (Scheme.Opens.ι (specialization_open T j hj s)))
        (s.boundary 0)) := by
  have hsplit : (boundary_at_index T j hj).eraseIdx j
      = (List.map (transform_ideal_sheaf (CategoryTheory.CategoryStruct.id T.scheme)
            (boundary_ideal_sheaf T j hj)) T.boundary).eraseIdx j ++
        [pullback_ideal_sheaf (CategoryTheory.CategoryStruct.id T.scheme) (boundary_ideal_sheaf T j hj)] := by
    rw [boundary_transform_identity_list T j hj,
      List.eraseIdx_append_of_lt_length (lt_transformed_boundary_length T j hj)]
  have hlen : ((List.map (transform_ideal_sheaf (CategoryTheory.CategoryStruct.id T.scheme)
      (boundary_ideal_sheaf T j hj)) T.boundary).eraseIdx j).length = T.boundary.length - 1 := by
    rw [List.length_eraseIdx_of_lt (lt_transformed_boundary_length T j hj), List.length_map]
  have h_loc_24431 : List.take (T.boundary.length - 1) ((boundary_at_index T j hj).eraseIdx j)
      = (List.map (transform_ideal_sheaf (CategoryTheory.CategoryStruct.id T.scheme)
          (boundary_ideal_sheaf T j hj)) T.boundary).eraseIdx j := by
    rw [hsplit]
    exact List.take_left' hlen
  have hb : (boundary_stage T j hj).boundary =
      List.map (fun D => D.comap (boundary_stage_morphism T j hj))
        ((List.map (transform_ideal_sheaf (CategoryTheory.CategoryStruct.id T.scheme)
          (boundary_ideal_sheaf T j hj)) T.boundary).eraseIdx j) := by
    rw [boundary_erase_index_take, h_loc_24431]
  have hB0 : s.boundary 0 = List.map (fun D => D.comap s.isoZero.hom)
      (List.map (fun D => D.comap (boundary_stage_morphism T j hj))
        ((List.map (transform_ideal_sheaf (CategoryTheory.CategoryStruct.id T.scheme)
          (boundary_ideal_sheaf T j hj)) T.boundary).eraseIdx j)) := by
    have h0 : s.boundary 0
        = List.map (fun D => D.comap s.isoZero.hom) (boundary_stage T j hj).boundary := s.boundary_zero
    rw [h0]
    exact congrArg (fun L => List.map (fun D => D.comap s.isoZero.hom) L) hb
  have h_ne_155 : List.map (fun D => D.comap (Scheme.Opens.ι (specialization_open T j hj s)))
        (s.boundary 0)
      = List.map (fun D : T.scheme.IdealSheafData =>
          ((D.comap (boundary_stage_morphism T j hj)).comap s.isoZero.hom).comap
            (Scheme.Opens.ι (specialization_open T j hj s)))
          ((List.map (transform_ideal_sheaf (CategoryTheory.CategoryStruct.id T.scheme)
            (boundary_ideal_sheaf T j hj)) T.boundary).eraseIdx j) := by
    rw [hB0]
    exact map_comap_threefold (Scheme.Opens.ι (specialization_open T j hj s)) s.isoZero.hom
      (boundary_stage_morphism T j hj) _
  have h_mem_1482 : (((pullback_ideal_sheaf (CategoryTheory.CategoryStruct.id T.scheme)
        (boundary_ideal_sheaf T j hj)).comap (boundary_stage_morphism T j hj)).comap s.isoZero.hom).comap
        (Scheme.Opens.ι (specialization_open T j hj s)) = ⊤ := by
    rw [ideal_sheaf_pullback_eq_comap, Scheme.IdealSheafData.comap_id]
    exact (SchemeGeometry_7.restrict_eq_top_iff_disjoint_support
      (((boundary_ideal_sheaf T j hj).comap (boundary_stage_morphism T j hj)).comap s.isoZero.hom)
      (specialization_open T j hj s)).mpr
      (fun x hx hmem => ((initial_specialization_mem_iff T j hj s x).mp hx)
        ((Scheme.IdealSheafData.mem_support_comap_of_mem_support ..).1
          ((Scheme.IdealSheafData.mem_support_comap_of_mem_support ..).1 hmem)))
  have h_loc_24996 : (fun D : T.scheme.IdealSheafData =>
        D.comap (local_resolution_morphism T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hres hno hpr
          (specialization_open T j hj s) 0))
      = (fun D : T.scheme.IdealSheafData =>
        ((D.comap (boundary_stage_morphism T j hj)).comap s.isoZero.hom).comap
          (Scheme.Opens.ι (specialization_open T j hj s))) :=
    funext (fun D => resolution_tower_admissibility_1 hres hno T j hj s hpr D)
  have key : transform_ideal_list (List.map (fun D : T.scheme.IdealSheafData =>
        ((D.comap (boundary_stage_morphism T j hj)).comap s.isoZero.hom).comap
          (Scheme.Opens.ι (specialization_open T j hj s)))
        ((boundary_at_index T j hj).eraseIdx j))
      = transform_ideal_list (List.map (fun D => D.comap (Scheme.Opens.ι (specialization_open T j hj s)))
          (s.boundary 0)) := by
    have h1 : List.map (fun D : T.scheme.IdealSheafData =>
          ((D.comap (boundary_stage_morphism T j hj)).comap s.isoZero.hom).comap
            (Scheme.Opens.ι (specialization_open T j hj s)))
          ((boundary_at_index T j hj).eraseIdx j)
        = List.map (fun D : T.scheme.IdealSheafData =>
            ((D.comap (boundary_stage_morphism T j hj)).comap s.isoZero.hom).comap
              (Scheme.Opens.ι (specialization_open T j hj s)))
            ((List.map (transform_ideal_sheaf (CategoryTheory.CategoryStruct.id T.scheme)
              (boundary_ideal_sheaf T j hj)) T.boundary).eraseIdx j)
          ++ [(((pullback_ideal_sheaf (CategoryTheory.CategoryStruct.id T.scheme)
              (boundary_ideal_sheaf T j hj)).comap (boundary_stage_morphism T j hj)).comap s.isoZero.hom).comap
              (Scheme.Opens.ι (specialization_open T j hj s))] := by
      simp only [hsplit, List.map_append, List.map_cons, List.map_nil]
    rw [h1, transform_ideal_list_append_top _ _ h_mem_1482]
    exact congrArg transform_ideal_list h_ne_155.symm
  refine Eq.trans (congrArg (fun f => transform_ideal_list
    (List.map f ((boundary_at_index T j hj).eraseIdx j))) h_loc_24996) ?_
  exact key

theorem resolution_of_boundary_index (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structure_morphism_to_spec]
    [AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec] [CharZero T.base]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (U₀ : (s.toBlowupSequence_1.extend_by_product 0).Opens)
    (h_loc_19390 : ideal_sheaf_order_condition T.base T.structure_morphism_to_spec I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (replace_boundary_data T j hj I₀ E₀).theta_value_entry_nonvanishing) (hlift : boundary_resolution_condition_2.{u})
    (hU : IsClosed ((U₀ : Set ↥(s.toBlowupSequence_1.extend_by_product 0))))
    (hsupp : (((s.ideal 0).support : Set ↥(s.toBlowupSequence_1.extend_by_product 0))) ⊆
      (U₀ : Set ↥(s.toBlowupSequence_1.extend_by_product 0)))
    (h_loc_16118 : ideal_sheaves_over_field T.structure_morphism_to_spec E₀) (h_le_5530 : j < E₀.length)
    (h_loc_13102 : E₀[j] = Scheme.Hom.ker (local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ 0))
    (hcmp : transform_ideal_list
        (List.map (fun D => D.comap (local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ 0))
          (E₀.eraseIdx j)) =
      transform_ideal_list (List.map (fun D => D.comap U₀.ι) (s.boundary 0)))
    (t : ℕ) (ht : t ≤ s.length) :
    BoundaryComponentResolution hres hno T j hj I₀ E₀ s hpr U₀ t := by
  induction t with
  | zero => exact boundary_resolution_in_char_zero hres hno T j hj I₀ E₀ s hpr U₀ h_loc_16118 h_le_5530 h_loc_13102 hcmp
  | succ n ih =>
      exact BoundaryComponentResolution.resolution_step_of_smooth (ih (Nat.le_of_succ_le ht)) h_loc_19390 hm hV hlift hU hsupp
        (Nat.lt_of_succ_le ht)

theorem resolution_of_bounded_order (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (hlift : boundary_resolution_condition_2.{u})
    (T : SchemeOverField.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.theta_value_entry_nonvanishing)
    (h_loc_11950 : ∀ x : ↥T.scheme, ideal_order_at T.ideal x ≤ (T.mult : ℕ∞))
    (h_loc_19390 : ∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec],
      ideal_sheaf_order_condition T.base T.structure_morphism_to_spec T.ideal T.mult)
    (j : ℕ) (hj : j < T.boundary.length)
    (h_arg_13124 : boundary_ideal_sheaf T j hj ≠ ⊤)
    (hb : ideal_morphism_condition (CategoryTheory.CategoryStruct.id T.scheme) (boundary_ideal_sheaf T j hj))
    (h_arg_5015 : (boundary_stage T j hj).theta_value_entry_nonvanishing)
    (s : (boundary_stage T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (h_arg_3176 : AlgebraicGeometry.Smooth
      (CategoryTheory.CategoryStruct.comp (boundary_ideal_sheaf T j hj).subschemeι T.structure_morphism_to_spec))
    (h_loc_23664 : boundary_resolution_condition T.structure_morphism_to_spec (boundary_ideal_sheaf T j hj) T.boundary)
    (h_arg_2725 : ((boundary_ideal_sheaf T j hj).support : Set ↥T.scheme) ⊆ order_at_least_locus T.ideal T.mult)
    (hfac : ∃ J, boundary_ideal_sheaf T j hj ^ T.mult * J = T.ideal)
    (hopen : IsOpen (⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹'
      ((boundary_ideal_sheaf T j hj).support : Set ↥T.scheme))) :
    ∃ U₀ : (s.toBlowupSequence_1.extend_by_product 0).Opens,
      IsClosed ((U₀ : Set ↥(s.toBlowupSequence_1.extend_by_product 0))) ∧
      (((s.ideal 0).support : Set ↥(s.toBlowupSequence_1.extend_by_product 0)) ⊆
        (U₀ : Set ↥(s.toBlowupSequence_1.extend_by_product 0))) ∧
      (∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec],
        ideal_sheaf_order_condition T.base T.structure_morphism_to_spec (boundary_ideal T j hj) T.mult) ∧
      (∀ [h_arg_2696 : AlgebraicGeometry.Smooth T.structure_morphism_to_spec]
         [h_arg_11608 : AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec]
         [h_arg_12714 : CharZero T.base],
        ∀ t ≤ s.length,
          BoundaryComponentResolution hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr U₀ t) := by
  obtain ⟨_, _, _, hm, _, h_loc_20336, h_loc_14102⟩ := id hV
  refine ⟨specialization_open T j hj s, is_closed_specialization_open T j hj s hopen,
    initial_support_of_boundary_factor T j hj s h_loc_11950 hfac, ?_, ?_⟩
  · intro h_arg_7758
    have : AlgebraicGeometry.Smooth T.structure_morphism_to_spec := h_loc_20336
    exact boundary_order_of_normalized_basis T h_loc_11950 h_loc_19390 j hj hfac
  · intro h_arg_5610 h_arg_7758 h_arg_3748 t ht
    have : AlgebraicGeometry.Smooth T.structure_morphism_to_spec := h_arg_5610
    have : AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec := h_arg_7758
    have : CharZero T.base := h_arg_3748
    exact resolution_of_boundary_index hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr
      (specialization_open T j hj s) (boundary_order_of_normalized_basis T h_loc_11950 h_loc_19390 j hj hfac) hm h_arg_5015 hlift
      (is_closed_specialization_open T j hj s hopen) (initial_support_of_boundary_factor T j hj s h_loc_11950 hfac)
      (boundary_transform_of_ideal_morphism T j hj hb h_loc_14102 h_loc_23664) (lt_boundary_at_index_length T j hj)
      (admissible_tower_boundary_transfer hres hno T j hj s hpr)
      (admissible_tower_ideal_transfer hres hno T j hj s hpr) t ht

theorem resolution_boundary_sequence (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : ideal_morphism_condition (CategoryTheory.CategoryStruct.id T.scheme) (boundary_ideal_sheaf T j hj))
    (s : (boundary_stage T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower) :
    (SchemeTowerOver.extend_tower_map (boundary_ideal_sheaf T j hj) hb
          (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr)).ideal_transform_tower
        T.ideal T.mult 1 =
      (boundary_ideal T j hj).comap
        (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj)
          s hpr).isoZero.hom := by
  rw [SchemeTowerOver.tower_transform_step, SchemeTowerOver.ideal_transform_tower_zero, SchemeTowerOver.extend_iso_zero_1,
    SchemeTowerOver.extend_tower_map_zero, SchemeTowerOver.extend_center_zero]
  exact (Scheme.IdealSheafData.comap_id (boundary_ideal T j hj)).symm

theorem boundary_identity_condition (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : ideal_morphism_condition (CategoryTheory.CategoryStruct.id T.scheme) (boundary_ideal_sheaf T j hj))
    (s : (boundary_stage T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower) :
    (SchemeTowerOver.extend_tower_map (boundary_ideal_sheaf T j hj) hb
          (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr)).transform_ideal_list_2
        T.boundary 1 =
      List.map
        (fun D => D.comap
          (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr).isoZero.hom)
        (boundary_at_index T j hj) := by
  rw [SchemeTowerOver.boundary_succ, SchemeTowerOver.transform_list_zero, SchemeTowerOver.extend_iso_zero_1,
    SchemeTowerOver.extend_tower_map_zero, SchemeTowerOver.extend_center_zero]
  exact (map_comap_id (boundary_at_index T j hj)).symm

theorem resolution_of_order_bound (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (hlift : boundary_resolution_condition_2.{u})
    (T : SchemeOverField.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.theta_value_entry_nonvanishing)
    (h_loc_11950 : ∀ x : ↥T.scheme, ideal_order_at T.ideal x ≤ (T.mult : ℕ∞))
    (h_loc_19390 : ∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec],
      ideal_sheaf_order_condition T.base T.structure_morphism_to_spec T.ideal T.mult)
    (j : ℕ) (hj : j < T.boundary.length)
    (int_109 : boundary_ideal_sheaf T j hj ≠ ⊤)
    (hb : ideal_morphism_condition (CategoryTheory.CategoryStruct.id T.scheme) (boundary_ideal_sheaf T j hj))
    (h_arg_5015 : (boundary_stage T j hj).theta_value_entry_nonvanishing)
    (s : (boundary_stage T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth
      (CategoryTheory.CategoryStruct.comp (boundary_ideal_sheaf T j hj).subschemeι T.structure_morphism_to_spec))
    (h_loc_23664 : boundary_resolution_condition T.structure_morphism_to_spec (boundary_ideal_sheaf T j hj) T.boundary)
    (hsup : ((boundary_ideal_sheaf T j hj).support : Set ↥T.scheme) ⊆ order_at_least_locus T.ideal T.mult)
    (hfac : ∃ J, boundary_ideal_sheaf T j hj ^ T.mult * J = T.ideal)
    (hopen : IsOpen (⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹'
      ((boundary_ideal_sheaf T j hj).support : Set ↥T.scheme))) :
    (SchemeTowerOver.extend_tower_map (boundary_ideal_sheaf T j hj) hb
        (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj)
          (boundary_at_index T j hj) s hpr)).SchemeTowerIdealConditions T.structure_morphism_to_spec T.ideal T.mult T.boundary := by
  obtain ⟨U₀, h_mem_692, h_loc_21142, h_arg_6903, hinv⟩ :=
    resolution_of_bounded_order hres hno hlift T hV h_loc_11950 h_loc_19390 j hj int_109 hb h_arg_5015 s hpr eval2_smul_of_is_homogeneous h_loc_23664
      hsup hfac hopen
  obtain ⟨hch, hft, _, hm, _, h_loc_20336, _⟩ := id hV
  have : CharZero T.base := hch
  have : AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec := hft
  have : AlgebraicGeometry.Smooth T.structure_morphism_to_spec := h_loc_20336
  obtain ⟨h_arg_5379, h_arg_12785⟩ := hfac
  have h_loc_1272 := resolution_boundary_sequence hres hno T j hj hb s hpr
  have h_loc_17115 := boundary_identity_condition hres hno T j hj hb s hpr
  have h0 : CategoryTheory.CategoryStruct.comp
      ((SchemeTowerOver.extend_tower_map (boundary_ideal_sheaf T j hj) hb
        (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr)).proj 0)
      T.structure_morphism_to_spec = T.structure_morphism_to_spec := by
    rw [SchemeTowerOver.extend_tower_proj_zero]
    exact CategoryTheory.Category.id_comp T.structure_morphism_to_spec
  have hlen : (SchemeTowerOver.extend_tower_map (boundary_ideal_sheaf T j hj) hb
      (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr)).length
      = s.length + 1 := by
    rw [SchemeTowerOver.extend_tower_length, replace_boundary_sequence_1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [hlen] at hi
    cases i with
    | zero =>
        refine ⟨h_arg_5379, ?_⟩
        rw [SchemeTowerOver.extend_tower_map_zero, SchemeTowerOver.extend_center_zero,
          SchemeTowerOver.ideal_transform_tower_zero, SchemeTowerOver.extend_iso_zero_1]
        exact pullback_center_pow_mul_of_section T.ideal (boundary_ideal_sheaf T j hj) h_arg_5379 T.mult h_arg_12785 _ _
          rfl rfl
    | succ n =>
        have hn : n < s.length := Nat.lt_of_succ_lt_succ hi
        rw [SchemeTowerOver.extend_tower_map_succ, SchemeTowerOver.extend_center_succ,
          SchemeTowerOver.extend_tower_transform_succ (boundary_ideal_sheaf T j hj) hb
            (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr)
            T.ideal (boundary_ideal T j hj) T.mult h_loc_1272 n]
        exact (hinv (n + 1) hn).boundary_resolution_of_smooth n (Nat.lt_succ_self n)
  · intro i hi
    rw [hlen] at hi
    cases i with
    | zero =>
        rw [SchemeTowerOver.extend_center_zero, SchemeTowerOver.ideal_transform_tower_zero,
          SchemeTowerOver.extend_iso_zero_1]
        exact support_subset_order_locus_of_section T.ideal (boundary_ideal_sheaf T j hj) T.mult hsup _ rfl
    | succ n =>
        have hn : n < s.length := Nat.lt_of_succ_lt_succ hi
        rw [SchemeTowerOver.extend_center_succ,
          SchemeTowerOver.extend_tower_transform_succ (boundary_ideal_sheaf T j hj) hb
            (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr)
            T.ideal (boundary_ideal T j hj) T.mult h_loc_1272 n]
        exact (hinv n (Nat.le_of_lt hn)).boundary_resolution_compatibility h_arg_6903 hm h_arg_5015 h_mem_692
          h_loc_21142 hn
  · intro i hi
    rw [hlen] at hi
    cases i with
    | zero =>
        rw [h0]
        exact eval2_smul_of_is_homogeneous
    | succ n =>
        have hn : n < s.length := Nat.lt_of_succ_lt_succ hi
        rw [SchemeTowerOver.extend_center_succ, SchemeTowerOver.extend_tower_proj_succ_1]
        exact replace_boundary_tower_compatibility_2 hres hno T j hj (boundary_ideal T j hj)
          (boundary_at_index T j hj) s hpr n hn
  · intro i hi
    rw [hlen] at hi
    cases i with
    | zero =>
        have analytic_polynomial_condition_of_special_linear : (SchemeTowerOver.extend_tower_map (boundary_ideal_sheaf T j hj) hb
            (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr)).transform_ideal_list_2
            T.boundary 0 = T.boundary := by
          rw [SchemeTowerOver.transform_list_zero, SchemeTowerOver.extend_iso_zero_1]
          exact map_comap_id T.boundary
        rw [h0, analytic_polynomial_condition_of_special_linear]
        exact h_loc_23664
    | succ n =>
        have hn : n < s.length := Nat.lt_of_succ_lt_succ hi
        have h4 := (hinv n (Nat.le_of_lt hn)).boundary_component_resolution hlift hm h_arg_5015 h_mem_692 h_loc_21142 hn
        rw [replace_boundary_tower_compatibility] at h4
        rw [SchemeTowerOver.extend_center_succ, SchemeTowerOver.extend_tower_proj_succ_1,
          SchemeTowerOver.extend_tower_boundary_one (boundary_ideal_sheaf T j hj) hb
            (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr)
            T.boundary (boundary_at_index T j hj) h_loc_17115 n]
        exact h4

theorem normalized_basis_order_condition_1 (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (hlift : boundary_resolution_condition_2.{u})
    (T : SchemeOverField.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.theta_value_entry_nonvanishing)
    (h_loc_11950 : ∀ x : ↥T.scheme, ideal_order_at T.ideal x ≤ (T.mult : ℕ∞))
    (h_loc_19390 : ∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec],
      ideal_sheaf_order_condition T.base T.structure_morphism_to_spec T.ideal T.mult)
    (j : ℕ) (hj : j < T.boundary.length)
    (int_109 : boundary_ideal_sheaf T j hj ≠ ⊤)
    (hb : ideal_morphism_condition (CategoryTheory.CategoryStruct.id T.scheme) (boundary_ideal_sheaf T j hj))
    (h_arg_5015 : (boundary_stage T j hj).theta_value_entry_nonvanishing)
    (s : (boundary_stage T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth
      (CategoryTheory.CategoryStruct.comp (boundary_ideal_sheaf T j hj).subschemeι T.structure_morphism_to_spec))
    (h_loc_23664 : boundary_resolution_condition T.structure_morphism_to_spec (boundary_ideal_sheaf T j hj) T.boundary)
    (hsup : ((boundary_ideal_sheaf T j hj).support : Set ↥T.scheme) ⊆ order_at_least_locus T.ideal T.mult)
    (hfac : ∃ J, boundary_ideal_sheaf T j hj ^ T.mult * J = T.ideal)
    (hopen : IsOpen (⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹'
      ((boundary_ideal_sheaf T j hj).support : Set ↥T.scheme)))
    (t : ℕ) (ht : t ≤ s.length) :
    ((SchemeTowerOver.extend_tower_map (boundary_ideal_sheaf T j hj) hb
            (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj)
              (boundary_at_index T j hj) s hpr)).ideal_transform_tower T.ideal T.mult (t + 1)).comap
        (boundary_resolution_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr t) =
      s.ideal t := by
  obtain ⟨_, _, _, _, hinv⟩ :=
    resolution_of_bounded_order hres hno hlift T hV h_loc_11950 h_loc_19390 j hj int_109 hb h_arg_5015 s hpr eval2_smul_of_is_homogeneous h_loc_23664
      hsup hfac hopen
  obtain ⟨hch, hft, _, _, _, h_loc_20336, _⟩ := id hV
  have : CharZero T.base := hch
  have : AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec := hft
  have : AlgebraicGeometry.Smooth T.structure_morphism_to_spec := h_loc_20336
  rw [SchemeTowerOver.extend_tower_transform_succ (boundary_ideal_sheaf T j hj) hb
      (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr)
      T.ideal (boundary_ideal T j hj) T.mult
      (resolution_boundary_sequence hres hno T j hj hb s hpr) t]
  exact (hinv t ht).boundary_resolution_stage ht

end SchemeGeometry

end SchemeGeometry_7

end
