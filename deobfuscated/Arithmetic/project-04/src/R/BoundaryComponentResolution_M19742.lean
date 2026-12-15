import Mathlib
import R.ExistsCommonNumberField_M94334
import R.SchemeResolutionProperty_M25534
import R.IdealSheafImageEqKernel_M61719
import R.QuasiCompactIdealInclusion_M43716
import R.IdealSheafPullbackEqComap_M66304
import R.LaurentCoefficientBound_M09965
import R.EtaleCoordinateChart_M97060
import R.TransformListTopCons_M72361
import R.IdealBoundaryOfSmoothCenter_M97966
import R.OpenLePreimageTop_M26590
import R.MemOrderAtLeastLocus_M29553
import R.IterateIdealSheafAffine_M74765
import R.MemSupportComapOfMemSupport_M17658
import R.MatrixMeasureMulLe_M80962
import R.StableUnderBaseChangedEndomorphism_M91027
import R.BoundaryStepMapEqComp_M40691
import R.ContDiffClmApplyOfContDiff_M10244
import R.SchemeReductionPrinciples_M51575
import R.OrderLocusSubsetOfPowLe_M14553
import R.BoundaryReplacementReduction_M95606
import R.IterateTransformPowerBound_M90263
import R.BoundaryResolutionData_M68970
import R.LocalSqErrorCutoffEstimate_M53264
import R.IdealSheafImageEqKer_M03029
import R.BoundarySublistEqConsErase_M96670
import R.TowerAmbientEmbedding_M28606
import R.SchemeTowerOver_M88987
import R.SchemeTowerIdealConditions_M49967
import R.EventuallySiegelFamilyEstimate_M47355
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

theorem comap_iso_eq_top_iff {X Y : Scheme.{u}} (e : X ≅ Y) (J : Y.IdealSheafData) :
    J.comap e.hom = ⊤ ↔ J = ⊤ := by
  constructor
  · intro h
    have h2 : J.comap (e.inv ≫ e.hom) = (J.comap e.hom).comap e.inv := by
      rw [Scheme.IdealSheafData.comap_comp]
    rw [e.inv_hom_id, Scheme.IdealSheafData.comap_id, h,
      Scheme.IdealSheafData.comap_top] at h2
    exact h2
  · rintro rfl
    exact Scheme.IdealSheafData.comap_top ..

private theorem transform_cons_of_eq_top {X : Scheme.{u}} {D : X.IdealSheafData}
    (h : D = ⊤) (E : List X.IdealSheafData) :
    transform_ideal_list (D :: E) = transform_ideal_list E := by
  subst h
  simp [transform_ideal_list]

private theorem transform_ideal_list_cons {X : Scheme.{u}} {D : X.IdealSheafData}
    (h : D ≠ ⊤) (E : List X.IdealSheafData) :
    transform_ideal_list (D :: E) = D :: transform_ideal_list E := by
  simp [transform_ideal_list, h]

theorem transform_list_comap_iso {X Y : Scheme.{u}} (e : X ≅ Y)
    (E : List Y.IdealSheafData) :
    transform_ideal_list (List.map (fun D => D.comap e.hom) E) =
      List.map (fun D => D.comap e.hom) (transform_ideal_list E) := by
  induction E with
  | nil => simp [transform_ideal_list]
  | cons D E ih =>
    by_cases h : D = ⊤
    · have h' : D.comap e.hom = ⊤ := (comap_iso_eq_top_iff e D).mpr h
      simp only [List.map_cons, transform_cons_of_eq_top h,
        transform_cons_of_eq_top h', ih]
    · have h' : D.comap e.hom ≠ ⊤ := fun hc => h ((comap_iso_eq_top_iff e D).mp hc)
      simp only [List.map_cons, transform_ideal_list_cons h,
        transform_ideal_list_cons h', ih]

private theorem transform_ideal_list_append {Y : Scheme.{u}} (A B : List Y.IdealSheafData) :
    transform_ideal_list (A ++ B) = transform_ideal_list A ++ transform_ideal_list B := by
  simp only [transform_ideal_list, List.filter_append]

private theorem transform_list_cons_congr {Y : Scheme.{u}} (a : Y.IdealSheafData)
    {L L' : List Y.IdealSheafData} (h : transform_ideal_list L = transform_ideal_list L') :
    transform_ideal_list (a :: L) = transform_ideal_list (a :: L') := by
  by_cases ha : a = ⊤
  · rw [transform_cons_of_eq_top ha L, transform_cons_of_eq_top ha L']
    exact h
  · rw [transform_ideal_list_cons ha L, transform_ideal_list_cons ha L', h]

private theorem transform_list_map_transform {X Y : Scheme.{u}}
    (f : X.IdealSheafData → Y.IdealSheafData) (hf : f ⊤ = ⊤) (E : List X.IdealSheafData) :
    transform_ideal_list (List.map f E) = transform_ideal_list (List.map f (transform_ideal_list E)) := by
  induction E with
  | nil => simp [transform_ideal_list]
  | cons a E ih =>
    by_cases ha : a = ⊤
    · have h1 : transform_ideal_list (a :: E) = transform_ideal_list E := transform_cons_of_eq_top ha E
      have h2 : f a = ⊤ := by rw [ha]; exact hf
      have h3 : transform_ideal_list (List.map f (a :: E)) = transform_ideal_list (List.map f E) := by
        rw [List.map_cons]
        exact transform_cons_of_eq_top h2 (List.map f E)
      rw [h1, h3]
      exact ih
    · have h1 : transform_ideal_list (a :: E) = a :: transform_ideal_list E := transform_ideal_list_cons ha E
      rw [h1]
      simp only [List.map_cons]
      exact transform_list_cons_congr (f a) ih

theorem transform_list_map_append_congr {X Y : Scheme.{u}}
    (f : X.IdealSheafData → Y.IdealSheafData) (hf : f ⊤ = ⊤) (D : Y.IdealSheafData)
    (E E' : List X.IdealSheafData) (h : transform_ideal_list E = transform_ideal_list E') :
    transform_ideal_list (List.map f E ++ [D]) = transform_ideal_list (List.map f E' ++ [D]) := by
  rw [transform_ideal_list_append (List.map f E) [D], transform_ideal_list_append (List.map f E') [D],
    transform_list_map_transform f hf E, transform_list_map_transform f hf E', h]

namespace SchemeGeometry

theorem replaced_boundary_resolution (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (U₀ : (s.toBlowupSequence_1.extend_by_product 0).Opens)
    (hU : IsClosed ((U₀ : Set ↥(s.toBlowupSequence_1.extend_by_product 0)))) (hm : 1 ≤ T.mult)
    (hsupp : (((s.ideal 0).support : Set ↥(s.toBlowupSequence_1.extend_by_product 0))) ⊆
      (U₀ : Set ↥(s.toBlowupSequence_1.extend_by_product 0)))
    (t : ℕ) (ht : t < s.length) :
    Scheme.Hom.ker (local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ t) ≤
      (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t := by
  have hlt : t < s.toBlowupSequence_1.length := ht
  have hc := clopen_stage_support T j hj I₀ E₀ s hres hno hpr U₀ hU hm hsupp t hlt
  rw [hc, ideal_sheaf_image_eq_ker]
  exact Scheme.Hom.le_ker_comp _ _

structure BoundaryComponentResolution (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structure_morphism_to_spec]
    [AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (U₀ : (s.toBlowupSequence_1.extend_by_product 0).Opens) (t : ℕ) : Prop where
  multiplicity_condition_1 : ∀ l ≤ T.mult, ∀ i < t,
    ∃ B : ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).obj (i + 1)).IdealSheafData,
      pullback_ideal_sheaf ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map i)
          ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center i) ^ (T.mult - l) * B =
        (resolved_boundary_ideal hres hno T j hj I₀ E₀ s hpr l i).comap
          ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map i)
  scheme_bound : j < ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ t).length
  valuation_bound_of_log_derivative : ∀ [h_arg_11608 : AlgebraicGeometry.LocallyOfFiniteType
        (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t)], ∀ n < T.mult,
      iterate_ideal_sheaf_1 T.base (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t) n
          ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).ideal_transform_tower I₀ T.mult t) ≤
        ⨆ l ≤ n, iterate_ideal_sheaf T.base
          (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t)
          (Scheme.Hom.ker (local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ t)) (n - l)
          (resolved_boundary_ideal hres hno T j hj I₀ E₀ s hpr l t)
  comap_boundary_ideals :
    transform_ideal_list (List.map (fun D => D.comap (local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ t))
        (((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ t).eraseIdx j)) =
      transform_ideal_list (List.map (fun D => D.comap (local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t).ι) (s.boundary t))
  scheme_ideal_condition_1 : ideal_sheaves_over_field (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t)
      ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ t)
  resolved_boundary_entry_eq : ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ t)[j]'scheme_bound =
      Scheme.Hom.ker (local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ t)
  smooth_structure_morphism_1 :
    AlgebraicGeometry.Smooth (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t)

namespace BoundaryComponentResolution

theorem boundary_resolution_of_smooth {hres : scheme_resolution_property_3.{u}}
    {hno : noetherian_of_ideal_morphism_condition.{u}} {T : SchemeOverField.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structure_morphism_to_spec]
    [AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization}
    {hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower}
    {U₀ : (s.toBlowupSequence_1.extend_by_product 0).Opens} {t : ℕ}
    (hinv : BoundaryComponentResolution hres hno T j hj I₀ E₀ s hpr U₀ t) :
    ∀ i < t, ∃ B : ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).obj (i + 1)).IdealSheafData,
      pullback_ideal_sheaf ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map i)
          ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center i) ^ T.mult * B =
        ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).ideal_transform_tower I₀ T.mult i).comap
          ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map i) := by
  intro i hi
  obtain ⟨B, hB⟩ := hinv.multiplicity_condition_1 0 (Nat.zero_le _) i hi
  refine ⟨B, ?_⟩
  have h0 : resolved_boundary_ideal hres hno T j hj I₀ E₀ s hpr 0 i =
      (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).ideal_transform_tower I₀ T.mult i :=
    resolved_boundary_ideal_zero_eq_transform hres hno T j hj I₀ E₀ s hpr i
  simp only [Nat.sub_zero] at hB
  rw [hB, h0]

private theorem comap_comm_sq {X A A' B : Scheme.{u}} (ι : A' ⟶ A) (p : A ⟶ X)
    (q : A' ⟶ B) (e : B ⟶ X) (I : X.IdealSheafData) (hsq : ι ≫ p = q ≫ e) :
    (I.comap p).comap ι = (I.comap e).comap q := by
  rw [← Scheme.IdealSheafData.comap_comp, hsq, Scheme.IdealSheafData.comap_comp]

private theorem transform_comm_sq {A A' B B' : Scheme.{u}} (m : ℕ)
    (π : B ⟶ A) (generator_mem_piece : A' ⟶ A) (ιB : B' ⟶ B) (ρ : B' ⟶ A')
    (C J : A.IdealSheafData) (J' : B.IdealSheafData)
    (c tendsto_diagonal_of_uniform : A'.IdealSheafData) (h_arg_14760 : B'.IdealSheafData)
    (hsq : ιB ≫ π = ρ ≫ generator_mem_piece)
    (center_eq_comap_1 : C.comap generator_mem_piece = c)
    (h_le_3601 : J.comap generator_mem_piece = tendsto_diagonal_of_uniform)
    (ten_101 : pullback_ideal_sheaf π C ^ m * J' = J.comap π)
    (hsucc : pullback_ideal_sheaf ρ c ^ m * h_arg_14760 = tendsto_diagonal_of_uniform.comap ρ)
    (h_loc_21380 : ideal_sheaf_condition_3 (pullback_ideal_sheaf ρ c)) :
    J'.comap ιB = h_arg_14760 := by
  have h_loc_16384 : (pullback_ideal_sheaf π C).comap ιB = pullback_ideal_sheaf ρ c := by
    rw [ideal_sheaf_pullback_eq_comap, ideal_sheaf_pullback_eq_comap, ← Scheme.IdealSheafData.comap_comp, hsq,
      Scheme.IdealSheafData.comap_comp, center_eq_comap_1]
  have hlo_102 : pullback_ideal_sheaf ρ c ^ m * J'.comap ιB = pullback_ideal_sheaf ρ c ^ m * h_arg_14760 := by
    rw [hsucc, ← h_loc_16384, ← Scheme.IdealSheafData.comap_pow, ← Scheme.IdealSheafData.ideal_sheaf_comap_mul,
      ten_101, ← Scheme.IdealSheafData.comap_comp, hsq, Scheme.IdealSheafData.comap_comp, h_le_3601]
  exact (h_loc_21380.pow m).laurent_coefficient_bound hlo_102

private theorem boundary_step_transform_induction
    (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower) (t : ℕ) :
    t ≤ s.length →
    (∀ i < t, ∃ B : ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).obj (i + 1)).IdealSheafData,
      pullback_ideal_sheaf ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map i)
          ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center i) ^ T.mult * B =
        ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).ideal_transform_tower I₀ T.mult i).comap
          ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map i)) →
    ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).ideal_transform_tower I₀ T.mult t).comap
        (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t) = s.ideal t := by
  induction t with
  | zero =>
      intro _ _
      have hs0 : s.structure_morphism_to_spec 0 = s.isoZero.hom := by
        rw [← SchemeTowerOver.to_tower_proj_eq s.toBlowupSequence_1 0, SchemeTowerOver.proj_zero_1,
          SchemeTowerOver.tower_iso_zero]
      have hsq := (boundary_step_proj hres hno T j hj I₀ E₀ s hpr 0).trans
        (congrArg (fun f => f ≫ replacement_morphism T j hj I₀ E₀) hs0)
      have hb := comap_comm_sq (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr 0)
        ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).proj 0) s.isoZero.hom
        (replacement_morphism T j hj I₀ E₀) I₀ hsq
      rw [SchemeTowerOver.proj_zero_1] at hb
      rw [SchemeTowerOver.ideal_transform_tower_zero]
      exact hb.trans s.eq_zero_of_pderiv_closed.symm
  | succ t ih =>
      intro ht height_ratio_le
      have h_lt_964 : t < s.length := Nat.lt_of_succ_le ht
      have h_le_3601 := ih (Nat.le_of_lt h_lt_964) (fun i hi => height_ratio_le i (Nat.lt_succ_of_lt hi))
      have := boundary_replacement_resolution hres hno T j hj I₀ E₀ s hpr t
      have center_eq_comap_1 : ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t).comap
            (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t) = s.center t := by
        rw [boundary_resolution_of_noetherian]
        exact map_comap_closed_immersion _ _
      have ten_101 : pullback_ideal_sheaf ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t)
              ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t) ^ T.mult *
            (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).ideal_transform_tower I₀ T.mult (t + 1) =
          ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).ideal_transform_tower I₀ T.mult t).comap
            ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t) :=
        SchemeTowerOver.ideal_transform_comparison (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr) I₀ T.mult t
          (height_ratio_le t (Nat.lt_succ_self t))
      have ideal_condition_of_lt_length : ideal_morphism_condition (s.transition_map t) (s.center t) :=
        (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.boundary_lt_eq t
          (by rw [IdealSheafTowerWithProjections.compatible_tower_length]; exact h_lt_964)
      exact transform_comm_sq T.mult ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t)
        (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t)
        (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr (t + 1)) (s.transition_map t)
        ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t)
        ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).ideal_transform_tower I₀ T.mult t)
        ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).ideal_transform_tower I₀ T.mult (t + 1))
        (s.center t) (s.ideal t) (s.ideal (t + 1))
        (boundary_step_map_eq_comp hres hno T j hj I₀ E₀ s hpr t) center_eq_comap_1 h_le_3601 ten_101
        (s.boundary_index_lt_1 t h_lt_964) (pullback_ideal_sheaf_condition ideal_condition_of_lt_length)

theorem boundary_resolution_stage {hres : scheme_resolution_property_3.{u}}
    {hno : noetherian_of_ideal_morphism_condition.{u}} {T : SchemeOverField.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structure_morphism_to_spec]
    [AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization}
    {hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower}
    {U₀ : (s.toBlowupSequence_1.extend_by_product 0).Opens} {t : ℕ}
    (hinv : BoundaryComponentResolution hres hno T j hj I₀ E₀ s hpr U₀ t) (ht : t ≤ s.length) :
    ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).ideal_transform_tower I₀ T.mult t).comap
        (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t) = s.ideal t :=
  boundary_step_transform_induction hres hno T j hj I₀ E₀ s hpr t ht hinv.boundary_resolution_of_smooth

theorem boundary_restriction_compatibility {hres : scheme_resolution_property_3.{u}}
    {hno : noetherian_of_ideal_morphism_condition.{u}} {T : SchemeOverField.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structure_morphism_to_spec]
    [AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization}
    {hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower}
    {U₀ : (s.toBlowupSequence_1.extend_by_product 0).Opens} {t : ℕ}
    (hinv : BoundaryComponentResolution hres hno T j hj I₀ E₀ s hpr U₀ t) (ht : t ≤ s.length) :
    ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).ideal_transform_tower I₀ T.mult t).comap
        (local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ t) =
      (s.ideal t).comap (local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t).ι := by
  refine Eq.trans (Scheme.IdealSheafData.comap_comp ..) ?_
  exact congrArg
    (fun I : (s.toBlowupSequence_1.extend_by_product t).IdealSheafData =>
      I.comap (local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t).ι)
    (boundary_resolution_stage hinv ht)

theorem boundary_resolution_compatibility {hres : scheme_resolution_property_3.{u}}
    {hno : noetherian_of_ideal_morphism_condition.{u}} {T : SchemeOverField.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structure_morphism_to_spec]
    [AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization}
    {hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower}
    {U₀ : (s.toBlowupSequence_1.extend_by_product 0).Opens} {t : ℕ}
    (hinv : BoundaryComponentResolution hres hno T j hj I₀ E₀ s hpr U₀ t)
    (h_loc_19390 : ideal_sheaf_order_condition T.base T.structure_morphism_to_spec I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (replace_boundary_data T j hj I₀ E₀).theta_value_entry_nonvanishing)
    (hU : IsClosed ((U₀ : Set ↥(s.toBlowupSequence_1.extend_by_product 0))))
    (hsupp : (((s.ideal 0).support : Set ↥(s.toBlowupSequence_1.extend_by_product 0))) ⊆
      (U₀ : Set ↥(s.toBlowupSequence_1.extend_by_product 0)))
    (ht : t < s.length) :
    (↑((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t).support :
        Set ↥((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).obj t)) ⊆
      order_at_least_locus ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).ideal_transform_tower I₀ T.mult t) T.mult := by
  have ht' : t < s.toBlowupSequence_1.length := ht
  have h_le_5982 : t ≤ s.length := le_of_lt ht
  have h_lt_203 : 0 < T.mult := hm
  have : AlgebraicGeometry.Smooth (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t) :=
    hinv.smooth_structure_morphism_1
  have : AlgebraicGeometry.IsClosedImmersion
      (local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ t) :=
    closed_immersion_clopen_stage T j hj I₀ E₀ s hres hno hpr U₀ hU t
  have : AlgebraicGeometry.Smooth
      (local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ t ≫
        boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t) := by
    rw [boundary_step_projection_comp T j hj I₀ E₀ s hres hno hpr U₀ t]
    exact restricted_boundary_morphism T j hj I₀ E₀ s U₀ hV t (le_of_lt ht')
  have hdom := hinv.valuation_bound_of_log_derivative (T.mult - 1) (Nat.sub_lt h_lt_203 Nat.one_pos)
  have h_loc_4733 : ∀ l < T.mult,
      resolved_boundary_ideal hres hno T j hj I₀ E₀ s hpr l t ^ T.mult ≤
        (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).ideal_transform_tower I₀ T.mult t ^ (T.mult - l) := by
    intro l hl
    exact boundary_replacement_reduction hres hno T j hj I₀ E₀ s hpr h_loc_19390 l hl t h_le_5982
      (hinv.boundary_resolution_of_smooth) (hinv.multiplicity_condition_1 l (le_of_lt hl))
  have hc : (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t =
      ideal_sheaf_image_1 (local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ t)
        ((s.toBlowupSequence_1.center t).comap (local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t).ι) :=
    clopen_stage_support T j hj I₀ E₀ s hres hno hpr U₀ hU hm hsupp t ht'
  have hlo_102 : ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).ideal_transform_tower I₀ T.mult t).comap
      (local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ t) =
      (s.ideal t).comap (local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t).ι :=
    boundary_restriction_compatibility hinv h_le_5982
  intro x hx
  rw [hc, support_ideal_image] at hx
  obtain ⟨y, hy0, rfl⟩ := hx
  have hy1 : y ∈ order_at_least_locus ((s.ideal t).comap (local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t).ι) T.mult :=
    center_support_subset_order_locus T j hj I₀ E₀ s U₀ hV t ht' hy0
  have hy2 : y ∈ order_at_least_locus
      (((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).ideal_transform_tower I₀ T.mult t).comap
        (local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ t)) T.mult := by
    rw [hlo_102]
    exact hy1
  exact iterate_transform_power_bound T.base
    (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t)
    (local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ t) T.mult hm
    ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).ideal_transform_tower I₀ T.mult t)
    (fun l => resolved_boundary_ideal hres hno T j hj I₀ E₀ s hpr l t) hdom h_loc_4733 y hy2

private theorem ker_comp_eq_ker_subscheme_comp_1 {A S P : Scheme.{u}} (g : A ⟶ S)
    [AlgebraicGeometry.IsClosedImmersion g] (f : S ⟶ P) :
    Scheme.Hom.ker (g ≫ f) = Scheme.Hom.ker ((Scheme.Hom.ker g).subschemeι ≫ f) := by
  symm
  rw [← kernel_subscheme_iso_hom_comp g, Category.assoc, Scheme.Hom.ker_comp_of_isIso]

private theorem ideal_image_iso_comp {A S P : Scheme.{u}} (e : A ≅ S) (f : S ⟶ P)
    (C : A.IdealSheafData) :
    ideal_sheaf_image_1 (e.hom ≫ f) C = ideal_sheaf_image_1 f (C.comap e.inv) := by
  have : AlgebraicGeometry.IsClosedImmersion (C.subschemeι ≫ e.hom) := inferInstance
  have exists_det_difference_representation : Scheme.Hom.ker (C.subschemeι ≫ e.hom) = C.comap e.inv := by
    rw [← ideal_sheaf_image_eq_ker]
    exact ideal_image_iso e C
  rw [ideal_sheaf_image_eq_ker, ideal_sheaf_image_eq_ker, ← Category.assoc,
    ker_comp_eq_ker_subscheme_comp_1 (C.subschemeι ≫ e.hom) f, exists_det_difference_representation]

theorem boundary_resolution_char_zero {hres : scheme_resolution_property_3.{u}}
    {hno : noetherian_of_ideal_morphism_condition.{u}} {T : SchemeOverField.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structure_morphism_to_spec]
    [AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization}
    {hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower}
    {U₀ : (s.toBlowupSequence_1.extend_by_product 0).Opens} {t : ℕ}
    (hinv : BoundaryComponentResolution hres hno T j hj I₀ E₀ s hpr U₀ t)
    (hlift : boundary_resolution_condition_2.{u}) (hm : 1 ≤ T.mult)
    (hV : (replace_boundary_data T j hj I₀ E₀).theta_value_entry_nonvanishing)
    (hU : IsClosed ((U₀ : Set ↥(s.toBlowupSequence_1.extend_by_product 0))))
    (hsupp : (((s.ideal 0).support : Set ↥(s.toBlowupSequence_1.extend_by_product 0))) ⊆
      (U₀ : Set ↥(s.toBlowupSequence_1.extend_by_product 0)))
    (ht : t < s.length) :
    boundary_resolution_condition (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t)
      ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t)
      (Scheme.Hom.ker (local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ t) ::
        ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ t).eraseIdx j) := by
  have ht' : t < s.toBlowupSequence_1.length := ht
  have eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t) :=
    hinv.smooth_structure_morphism_1
  have hci : AlgebraicGeometry.IsClosedImmersion
      (local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ t) :=
    closed_immersion_clopen_stage T j hj I₀ E₀ s hres hno hpr U₀ hU t
  obtain ⟨e, he⟩ :
      ∃ e : _ ≅ (Scheme.Hom.ker
          (local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ t)).subscheme,
        e.hom ≫ (Scheme.Hom.ker (local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι =
          local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ t :=
    ⟨(ker_subscheme_iso_source (local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ t)).symm,
      ker_subscheme_iso_inv_comp (local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ t)⟩
  have hcomp : e.inv ≫ local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ t =
      (Scheme.Hom.ker (local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι := by
    calc e.inv ≫ local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ t
        = e.inv ≫ (e.hom ≫
            (Scheme.Hom.ker (local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι) := by
          rw [he]
      _ = (Scheme.Hom.ker (local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι := by
          rw [Iso.inv_hom_id_assoc]
  have h_loc_12420 : ideal_sheaves_over_field (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t)
      (Scheme.Hom.ker (local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ t) ::
        ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ t).eraseIdx j) := by
    have h1 := boundary_sublist_over_field (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t)
      ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ t) j hinv.scheme_bound hinv.scheme_ideal_condition_1
    rwa [boundary_sublist_eq_cons_erase _ _ hinv.scheme_bound, hinv.resolved_boundary_entry_eq] at h1
  have h_loc_4308 : boundary_resolution_condition
      (local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ t ≫
        boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t)
      ((s.toBlowupSequence_1.center t).comap (local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t).ι)
      (List.map (fun D => D.comap (local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ t))
        (((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ t).eraseIdx j)) := by
    rw [boundary_step_projection_comp T j hj I₀ E₀ s hres hno hpr U₀ t]
    exact boundary_resolution_of_transform_eq _ _ _ _ hinv.comap_boundary_ideals.symm
      (restricted_boundary_center T j hj I₀ E₀ s U₀ hV t ht')
  have hq : e.inv ≫ (local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ t ≫
        boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t)
      = (Scheme.Hom.ker (local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι ≫
        boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t := by
    rw [← Category.assoc, hcomp]
  have h_loc_9250 : List.map (fun D => D.comap e.inv)
        (List.map (fun D => D.comap (local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ t))
          (((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ t).eraseIdx j))
      = List.map (fun D => D.comap
          (Scheme.Hom.ker (local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι)
          (((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ t).eraseIdx j) := by
    rw [List.map_map]
    refine List.map_congr_left ?_
    intro D _
    simp only [Function.comp_apply]
    rw [← Scheme.IdealSheafData.comap_comp, hcomp]
  have h_le_4222 : boundary_resolution_condition
      ((Scheme.Hom.ker (local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι ≫
        boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t)
      (((s.toBlowupSequence_1.center t).comap (local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t).ι).comap e.inv)
      (List.map (fun D => D.comap
          (Scheme.Hom.ker (local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι)
        (((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ t).eraseIdx j)) := by
    have h2 := boundary_resolution_of_iso
      (local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ t ≫
        boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t) e.symm
      ((s.toBlowupSequence_1.center t).comap (local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t).ι)
      (List.map (fun D => D.comap (local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ t))
        (((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ t).eraseIdx j)) h_loc_4308
    rw [← hq, ← h_loc_9250]
    exact h2
  have h_loc_3471 := hlift T.base ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).obj t)
      (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t)
      (Scheme.Hom.ker (local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ t))
      (((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ t).eraseIdx j) h_loc_12420
      (((s.toBlowupSequence_1.center t).comap (local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t).ι).comap e.inv) h_le_4222
  have h_loc_2541 := ideal_image_iso_comp e
      (Scheme.Hom.ker (local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι
      ((s.toBlowupSequence_1.center t).comap (local_sq_error_cutoff_estimate T j hj I₀ E₀ s U₀ t).ι)
  rw [he] at h_loc_2541
  rw [← h_loc_2541, ← clopen_stage_support T j hj I₀ E₀ s hres hno hpr U₀ hU hm
    hsupp t ht'] at h_loc_3471
  exact h_loc_3471

theorem boundary_component_resolution {hres : scheme_resolution_property_3.{u}}
    {hno : noetherian_of_ideal_morphism_condition.{u}} {T : SchemeOverField.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structure_morphism_to_spec]
    [AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization}
    {hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower}
    {U₀ : (s.toBlowupSequence_1.extend_by_product 0).Opens} {t : ℕ}
    (hinv : BoundaryComponentResolution hres hno T j hj I₀ E₀ s hpr U₀ t)
    (hlift : boundary_resolution_condition_2.{u}) (hm : 1 ≤ T.mult)
    (hV : (replace_boundary_data T j hj I₀ E₀).theta_value_entry_nonvanishing)
    (hU : IsClosed ((U₀ : Set ↥(s.toBlowupSequence_1.extend_by_product 0))))
    (hsupp : (((s.ideal 0).support : Set ↥(s.toBlowupSequence_1.extend_by_product 0))) ⊆
      (U₀ : Set ↥(s.toBlowupSequence_1.extend_by_product 0)))
    (ht : t < s.length) :
    boundary_resolution_condition (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t)
      ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t)
      ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ t) := by
  refine boundary_resolution_of_sublist _ _ _ j hinv.scheme_bound ?_
  rw [boundary_sublist_eq_cons_erase _ j hinv.scheme_bound, hinv.resolved_boundary_entry_eq]
  exact boundary_resolution_char_zero hinv hlift hm hV hU hsupp ht

theorem boundary_resolution_ideal
    {hres : scheme_resolution_property_3.{u}}
    {hno : noetherian_of_ideal_morphism_condition.{u}} {T : SchemeOverField.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structure_morphism_to_spec]
    [AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization}
    {hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower}
    {U₀ : (s.toBlowupSequence_1.extend_by_product 0).Opens} {t : ℕ}
    (hinv : BoundaryComponentResolution hres hno T j hj I₀ E₀ s hpr U₀ t)
    (h_loc_19390 : ideal_sheaf_order_condition T.base T.structure_morphism_to_spec I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (replace_boundary_data T j hj I₀ E₀).theta_value_entry_nonvanishing) (hlift : boundary_resolution_condition_2.{u})
    (hU : IsClosed ((U₀ : Set ↥(s.toBlowupSequence_1.extend_by_product 0))))
    (hsupp : (((s.ideal 0).support : Set ↥(s.toBlowupSequence_1.extend_by_product 0))) ⊆
      (U₀ : Set ↥(s.toBlowupSequence_1.extend_by_product 0)))
    (ht : t < s.length) (l : ℕ) (hl : l ≤ T.mult) :
    ∃ B : ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).obj (t + 1)).IdealSheafData,
      pullback_ideal_sheaf ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t)
          ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t) ^ (T.mult - l) * B =
        (resolved_boundary_ideal hres hno T j hj I₀ E₀ s hpr l t).comap
          ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t) := by
  by_cases hlm : l < T.mult
  · have h_loc_12189 : AlgebraicGeometry.IsNoetherian
        ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).obj (t + 1)) :=
      boundary_replacement_tower hres hno T j hj I₀ E₀ s hpr (t + 1) (by omega)
    have eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t) :=
      hinv.smooth_structure_morphism_1
    have h_le_5982 : t ≤ s.length := le_of_lt ht
    have ten_101 : resolved_boundary_ideal hres hno T j hj I₀ E₀ s hpr l t ^ T.mult ≤
        (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).ideal_transform_tower I₀ T.mult t ^ (T.mult - l) :=
      boundary_replacement_reduction hres hno T j hj I₀ E₀ s hpr h_loc_19390 l hlm t h_le_5982
        hinv.boundary_resolution_of_smooth (hinv.multiplicity_condition_1 l hl)
    have hcs := order_locus_subset_of_pow_le T.base
      (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t)
      (resolved_boundary_ideal hres hno T j hj I₀ E₀ s hpr l t)
      ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).ideal_transform_tower I₀ T.mult t) l T.mult hlm ten_101
    have hsub := boundary_resolution_compatibility hinv h_loc_19390 hm hV hU hsupp ht
    have hle : resolved_boundary_ideal hres hno T j hj I₀ E₀ s hpr l t ≤
        (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t ^ (T.mult - l) :=
      ideal_boundary_of_smooth_center (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t)
        ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t)
        (resolved_boundary_ideal hres hno T j hj I₀ E₀ s hpr l t)
        ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ t)
        (boundary_component_resolution hinv hlift hm hV hU hsupp ht) (T.mult - l)
        (fun x hx => hcs (hsub hx))
    have hlen : t < (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).length := by
      rw [replace_boundary_sequence_1 hres hno T j hj I₀ E₀ s hpr]
      exact ht
    obtain ⟨B, hB, -⟩ := exists_unique_ideal_transform
      ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t)
      ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t)
      (resolved_boundary_ideal hres hno T j hj I₀ E₀ s hpr l t) (T.mult - l)
      ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).boundary_lt_eq t hlen) hle
    exact ⟨B, hB⟩
  · refine ⟨(resolved_boundary_ideal hres hno T j hj I₀ E₀ s hpr l t).comap
      ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t), ?_⟩
    have h0 : T.mult - l = 0 := Nat.sub_eq_zero_of_le (not_lt.mp hlm)
    rw [h0, pow_zero, one_mul]

theorem boundary_stage_resolution_aux {hres : scheme_resolution_property_3.{u}}
    {hno : noetherian_of_ideal_morphism_condition.{u}} {T : SchemeOverField.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structure_morphism_to_spec]
    [AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization}
    {hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower}
    {U₀ : (s.toBlowupSequence_1.extend_by_product 0).Opens} {t : ℕ}
    (hinv : BoundaryComponentResolution hres hno T j hj I₀ E₀ s hpr U₀ t)
    (h_loc_19390 : ideal_sheaf_order_condition T.base T.structure_morphism_to_spec I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (replace_boundary_data T j hj I₀ E₀).theta_value_entry_nonvanishing) (hlift : boundary_resolution_condition_2.{u})
    (hU : IsClosed ((U₀ : Set ↥(s.toBlowupSequence_1.extend_by_product 0))))
    (hsupp : (((s.ideal 0).support : Set ↥(s.toBlowupSequence_1.extend_by_product 0))) ⊆
      (U₀ : Set ↥(s.toBlowupSequence_1.extend_by_product 0)))
    (ht : t < s.length) (l : ℕ) (hl : l ≤ T.mult) :
    resolved_boundary_ideal hres hno T j hj I₀ E₀ s hpr l t ≤
      (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t ^ (T.mult - l) := by
  have eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t) :=
    hinv.smooth_structure_morphism_1
  refine ideal_boundary_of_smooth_center (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t)
    ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t)
    (resolved_boundary_ideal hres hno T j hj I₀ E₀ s hpr l t)
    ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ t)
    (boundary_component_resolution hinv hlift hm hV hU hsupp ht) (T.mult - l) ?_
  by_cases hlm : l < T.mult
  · have h_le_5982 : t ≤ s.length := le_of_lt ht
    have ten_101 : resolved_boundary_ideal hres hno T j hj I₀ E₀ s hpr l t ^ T.mult ≤
        (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).ideal_transform_tower I₀ T.mult t ^ (T.mult - l) :=
      boundary_replacement_reduction hres hno T j hj I₀ E₀ s hpr h_loc_19390 l hlm t h_le_5982
        hinv.boundary_resolution_of_smooth (hinv.multiplicity_condition_1 l hl)
    have hcs := order_locus_subset_of_pow_le T.base
      (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr t)
      (resolved_boundary_ideal hres hno T j hj I₀ E₀ s hpr l t)
      ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).ideal_transform_tower I₀ T.mult t) l T.mult hlm ten_101
    have hsub := boundary_resolution_compatibility hinv h_loc_19390 hm hV hU hsupp ht
    exact fun x hx => hcs (hsub hx)
  · have h0 : T.mult - l = 0 := Nat.sub_eq_zero_of_le (not_lt.mp hlm)
    rw [h0, order_at_least_zero]
    exact Set.subset_univ _

end BoundaryComponentResolution

theorem boundary_resolution_in_char_zero (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structure_morphism_to_spec]
    [AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec] [CharZero T.base]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (U₀ : (s.toBlowupSequence_1.extend_by_product 0).Opens)
    (h_loc_16118 : ideal_sheaves_over_field T.structure_morphism_to_spec E₀) (h_le_5530 : j < E₀.length)
    (h_loc_13102 : E₀[j]'h_le_5530 = Scheme.Hom.ker (local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ 0))
    (hcmp : transform_ideal_list (List.map
          (fun D => D.comap (local_resolution_morphism T j hj I₀ E₀ s hres hno hpr U₀ 0))
          (E₀.eraseIdx j)) =
        transform_ideal_list (List.map (fun D => D.comap U₀.ι) (s.boundary 0))) :
    BoundaryComponentResolution hres hno T j hj I₀ E₀ s hpr U₀ 0 := by
  have h_loc_20336 : AlgebraicGeometry.Smooth T.structure_morphism_to_spec := inferInstance
  have h_finite_37 : AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec := inferInstance
  have hps : boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr 0 = T.structure_morphism_to_spec :=
    replace_boundary_tower_conditions hres hno T j hj I₀ E₀ s hpr
  have noe_100 : (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ 0 = E₀ :=
    replace_boundary_tower_compatibility_1 hres hno T j hj I₀ E₀ s hpr
  have hidx : j < ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ 0).length := by
    rw [noe_100]; exact h_le_5530
  have has_matrix_derivative_at_ratio : iterate_ideal_sheaf_1 T.base T.structure_morphism_to_spec 0 I₀ = I₀ := by
    have h1 := ideal_transform_eq_iterate T.base T.structure_morphism_to_spec I₀ 1
    have h2 := ideal_sheaf_transform_one T.base T.structure_morphism_to_spec I₀
    rw [h1, Nat.sub_self] at h2
    exact h2
  have h_loc_13786 : (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).ideal_transform_tower I₀ T.mult 0 = I₀ := by
    have e1 := resolved_boundary_ideal_zero_eq_transform hres hno T j hj I₀ E₀ s hpr 0
    have e2 := boundary_stage_resolution_2 hres hno T j hj I₀ E₀ s hpr 0
    rw [e2, has_matrix_derivative_at_ratio] at e1
    exact e1.symm
  refine
    { multiplicity_condition_1 := ?_
      scheme_bound := hidx
      valuation_bound_of_log_derivative := ?_
      comap_boundary_ideals := ?_
      scheme_ideal_condition_1 := ?_
      resolved_boundary_entry_eq := ?_
      smooth_structure_morphism_1 := ?_ }
  · intro l _ i hi
    exact absurd hi (Nat.not_lt_zero i)
  · intro h_arg_7758 n _
    have h_loc_24305 := @iterate_ideal_congr T.base _ _
      (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr 0) T.structure_morphism_to_spec h_arg_7758 h_finite_37 hps n I₀
    have key : iterate_ideal_sheaf_1 T.base (boundary_step_structure_map hres hno T j hj I₀ E₀ s hpr 0) n
        ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).ideal_transform_tower I₀ T.mult 0) =
        resolved_boundary_ideal hres hno T j hj I₀ E₀ s hpr n 0 := by
      rw [h_loc_13786]
      exact h_loc_24305.trans (boundary_stage_resolution_2 hres hno T j hj I₀ E₀ s hpr n).symm
    refine le_trans (le_of_eq key) (le_iSup_of_le n (le_iSup_of_le le_rfl (le_of_eq ?_)))
    simp only [Nat.sub_self, iterate_ideal_sheaf_zero]
  · rw [noe_100]
    exact hcmp
  · rw [hps, noe_100]
    exact h_loc_16118
  · revert hidx
    rw [noe_100]
    intro h
    exact h_loc_13102
  · rw [hps]
    exact h_loc_20336

end SchemeGeometry

end SchemeGeometry_7

end
