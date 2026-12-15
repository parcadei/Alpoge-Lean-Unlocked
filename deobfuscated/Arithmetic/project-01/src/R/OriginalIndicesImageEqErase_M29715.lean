import Mathlib
import R.ExistsCommonNumberField_M94334
import R.ExistsAlgebraicallyClosedLift_M27521
import R.SchemeResolutionProperty_M25534
import R.IsNoetherianOfIdealMorphism_M73586
import R.QuasiCompactIdealInclusion_M43716
import R.IdealSheafPullbackEqComap_M66304
import R.IdealSheafConditionFlatComap_M77542
import R.LaurentCoefficientBound_M09965
import R.TransformPullbackCompatibility_M83154
import R.EtaleCoordinateChart_M97060
import R.MemOrderAtLeastLocus_M29553
import R.MemSupportComapOfMemSupport_M17658
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ExistsIndependentLinearProjections_M37445
import R.IsIrreducibleOfMemStratumComponents_M24460
import R.OriginalIndicesImageEqErase_M45907
import R.BoundaryIntersectionBounds_M42939
import R.IntegralLieBracketBasis_M20838
import R.FinsetIndicesImageStrictMono_M65158
import R.IsBoundaryCompatibleGapBasis_M63390
import R.ExistsBoundAfterMatrixMap_M81686
import R.EventuallySiegelFamilyEstimate_M85715
import R.BoundaryStrataCondition_M87107
import R.SchemeTowerOver_M88987
import R.SchemeTowerIdealConditions_M49967
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.SemilinearDegreeTransfer_M95436
import R.StructureMorphismZero_M25883
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

noncomputable abbrev transform_scheme_with_ideal (T : SchemeOverField.{u}) : SchemeOverField.{u} :=
  @SchemeOverField.mk T.base T.instField
    (exists_extended_bound_model (combine_ideal_sheaves_1 T.ideal T.mult T.boundary))
    (exists_extended_bound_model.proj (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) ≫ T.structure_morphism_to_spec)
    (semilinear_degree_transfer (T.ideal.comap (exists_extended_bound_model.proj (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)))
      ((combine_ideal_sheaves_1 T.ideal T.mult T.boundary).comap
        (exists_extended_bound_model.proj (combine_ideal_sheaves_1 T.ideal T.mult T.boundary))) T.mult)
    T.mult
    (transform_ideal_list_1 (exists_extended_bound_model.proj (combine_ideal_sheaves_1 T.ideal T.mult T.boundary))
      (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary)

private theorem foldr_mul_of_fn {Y : Scheme.{u}} :
    ∀ {n : ℕ} (F : Fin n → Y.IdealSheafData),
      List.foldr (· * ·) (⊤ : Y.IdealSheafData) (List.ofFn F) = ∏ i, F i := by
  intro n
  induction n with
  | zero =>
      intro F
      simp only [List.ofFn_zero, List.foldr_nil, Finset.univ_eq_empty, Finset.prod_empty]
      exact Scheme.IdealSheafData.one_eq_top.symm
  | succ n ih =>
      intro F
      rw [List.ofFn_succ, List.foldr_cons, ih, Fin.prod_univ_succ]

private theorem comap_fin_prod {X Y : Scheme.{u}} (f : X ⟶ Y) :
    ∀ {n : ℕ} (F : Fin n → Y.IdealSheafData),
      (∏ i, F i).comap f = ∏ i, (F i).comap f := by
  intro n
  induction n with
  | zero =>
      intro F
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      rw [Scheme.IdealSheafData.one_eq_top, Scheme.IdealSheafData.comap_top]
      exact Scheme.IdealSheafData.one_eq_top.symm
  | succ n ih =>
      intro F
      rw [Fin.prod_univ_succ, Scheme.IdealSheafData.ideal_sheaf_comap_mul, ih, Fin.prod_univ_succ]

private theorem transformed_boundary_pow_restrict {X X' : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData) (W : X'.Opens)
    (a : Fin L.length → ℕ) (d : ℕ) :
    (∏ i : Fin (transform_ideal_list_1 π Z L).length,
        (((transform_ideal_list_1 π Z L).get i).comap W.ι) ^
          (if hi : (i : ℕ) < L.length then a ⟨i, hi⟩ else d))
      = (∏ i : Fin L.length, ((transform_ideal_sheaf π Z (L.get i)).comap W.ι) ^ a i)
          * ((pullback_ideal_sheaf π Z).comap W.ι) ^ d := by
  classical
  have hlen : (transform_ideal_list_1 π Z L).length = L.length + 1 := transform_ideal_list_length π Z L
  have hg1 : ∀ j : Fin L.length,
      (transform_ideal_list_1 π Z L).get (Fin.cast hlen.symm (Fin.castSucc j))
        = transform_ideal_sheaf π Z (L.get j) := by
    intro j
    simp [transform_ideal_list_1, List.get_eq_getElem, j.isLt]
  have hg2 : (transform_ideal_list_1 π Z L).get (Fin.cast hlen.symm (Fin.last L.length))
      = pullback_ideal_sheaf π Z := by
    simp [transform_ideal_list_1, List.get_eq_getElem]
  rw [Fintype.prod_equiv (finCongr hlen)
      (fun i : Fin (transform_ideal_list_1 π Z L).length =>
        (((transform_ideal_list_1 π Z L).get i).comap W.ι) ^
          (if hi : (i : ℕ) < L.length then a ⟨i, hi⟩ else d))
      (fun j : Fin (L.length + 1) =>
        (((transform_ideal_list_1 π Z L).get (Fin.cast hlen.symm j)).comap W.ι) ^
          (if hj : (j : ℕ) < L.length then a ⟨j, hj⟩ else d))
      (fun i => by simp)]
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl ?_
    intro j _
    rw [hg1 j]
    exact congrArg (fun t : ℕ => ((transform_ideal_sheaf π Z (L.get j)).comap W.ι) ^ t) (dif_pos j.isLt)
  · rw [hg2, dif_neg (by simp : ¬ ((Fin.last L.length : Fin (L.length + 1)) : ℕ) < L.length)]

private theorem smooth_center_structure (h_arg_190 : BoundaryIntersectionBounds.{u})
    {T : SchemeOverField.{u}} (hT : BlowupSequence.IsBoundaryCompatibleGapBasis T)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (Z : T.scheme.IdealSheafData)
    (ideal_condition_of_lt_length : ideal_morphism_condition π Z)
    (eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.structure_morphism_to_spec))
    (h_loc_23664 : boundary_resolution_condition T.structure_morphism_to_spec Z T.boundary)
    (h_arg_6444 : (↑Z.support : Set ↥T.scheme) ⊆ order_at_least_locus T.ideal T.mult)
    (h_loc_8732 : (↑Z.support : Set ↥T.scheme) = ⋃₀ ideal_strata T.ideal T.mult T.boundary)
    (J : X'.IdealSheafData)
    (blo_104 : (Z.comap π) ^ T.mult * J = T.ideal.comap π)
    (x' : ↥X') (hx' : x' ∈ order_at_least_locus J T.mult) :
    BlowupSequence.marked_ideal_condition_at (transform_ideal_list_1 π Z T.boundary) J x' := by
  classical
  have h_loc_11554 : ∀ y : ↥T.scheme, y ∈ (Z.support.compl : T.scheme.Opens) ↔ y ∉ Z.support :=
    fun y => Iff.rfl
  have bounded_integral_weighted_coeff : π x' ∈ order_at_least_locus T.ideal T.mult := by
    by_cases hxe : x' ∈ (Z.comap π).support
    · exact h_arg_6444 (by exact Scheme.IdealSheafData.mem_support_comap_of_mem_support.1 hxe)
    · have h1 : (T.mult : ℕ∞) ≤ ideal_order_at J x' := (mem_order_at_least_locus _ _ _).1 hx'
      have h2 : ideal_order_at J x' ≤ ideal_order_at (T.ideal.comap π) x' := by
        have hmul := order_add_le_order_mul ((Z.comap π) ^ T.mult) J x'
        rw [blo_104] at hmul
        exact le_trans le_add_self hmul
      have h3 : ideal_order_at (T.ideal.comap π) x' = ideal_order_at T.ideal (π x') := by
        refine h_arg_190.local_construction_eq T hT.valid _ π Z ideal_condition_of_lt_length x' ?_ T.ideal
        rw [ideal_sheaf_pullback_eq_comap]
        exact hxe
      exact (mem_order_at_least_locus _ _ _).2 (by rw [← h3]; exact le_trans h1 h2)
  obtain ⟨U, h_loc_11508, a, h_monic_17⟩ := hT.boundary_condition_of_order (π x') bounded_integral_weighted_coeff
  have hbt : ∀ i : Fin T.boundary.length, ∃ (V : X'.Opens) (ε : ℕ),
      x' ∈ V ∧ (ε = 0 ∨ ε = 1) ∧
        (ε = 1 ↔ ∃ O : T.scheme.Opens, π x' ∈ O ∧
          (↑Z.support : Set ↥T.scheme) ∩ (↑O : Set ↥T.scheme) ⊆
            (↑(T.boundary.get i).support : Set ↥T.scheme)) ∧
        ((T.boundary.get i).comap π).comap V.ι =
          (transform_ideal_sheaf π Z (T.boundary.get i)).comap V.ι *
            (pullback_ideal_sheaf π Z).comap V.ι ^ ε := by
    intro i
    exact h_arg_190.normalized_gap_basis_condition T hT.valid Z eval2_smul_of_is_homogeneous h_loc_23664
      _ π ideal_condition_of_lt_length (T.boundary.get i) (List.getElem_mem i.isLt) x'
  choose reduction_coefficient lie_generators_eq_smul hxV h_arg_2239 h_arg_112 h_arg_11329 using hbt
  set e := ∑ i : Fin T.boundary.length, lie_generators_eq_smul i * a i with h_arg_11472
  have h_loc_1208 : T.mult ≤ e := by
    by_cases hxe : x' ∈ (Z.comap π).support
    · have h_loc_568 : π x' ∈ Z.support := Scheme.IdealSheafData.mem_support_comap_of_mem_support.1 hxe
      obtain ⟨C, hC, hzC⟩ : ∃ C ∈ ideal_strata T.ideal T.mult T.boundary, π x' ∈ C := by
        have hmem : π x' ∈ ⋃₀ ideal_strata T.ideal T.mult T.boundary := by
          rw [← h_loc_8732]; exact h_loc_568
        exact hmem
      have h_loc_4856 : C ∈ exists_independent_linear_projections T.boundary (selected_ideal_indices T.ideal T.mult T.boundary) :=
        locus_subset_selected_projections _ _ _ hC
      have h_loc_11950 : ideal_sheaf_order_on T.ideal C
          = ((∑ j ∈ selected_ideal_indices T.ideal T.mult T.boundary, a j : ℕ) : ℕ∞) :=
        boundary_component_local_property h_arg_190 hT h_loc_4856 hzC U h_loc_11508 a h_monic_17
      have h_le_3171 : ideal_sheaf_order_on T.ideal C = marked_ideal_order T.ideal T.mult T.boundary :=
        ((selected_stratum_order_eq T.ideal T.mult T.boundary C).1 hC).2
      have hmax : (T.mult : ℕ∞) ≤ marked_ideal_order T.ideal T.mult T.boundary := by
        have eva_108 : boundary_order_index T.ideal T.mult T.boundary ≠ 0 := by
          intro h0
          have hemp : order_at_least_locus T.ideal T.mult = (∅ : Set ↥T.scheme) :=
            order_locus_empty_of_invariant_zero h_arg_190 hT h0
          have : π x' ∈ (∅ : Set ↥T.scheme) := by rw [← hemp]; exact bounded_integral_weighted_coeff
          exact this.elim
        exact (boundary_stratum_condition_1 h_arg_190 hT eva_108).2.2.1
      have hsum : T.mult ≤ ∑ j ∈ selected_ideal_indices T.ideal T.mult T.boundary, a j := by
        have hcast : (T.mult : ℕ∞)
            ≤ ((∑ j ∈ selected_ideal_indices T.ideal T.mult T.boundary, a j : ℕ) : ℕ∞) := by
          rw [← h_loc_11950, h_le_3171]; exact hmax
        exact_mod_cast hcast
      have h_mem_382 : ∀ j ∈ selected_ideal_indices T.ideal T.mult T.boundary, lie_generators_eq_smul j = 1 := by
        intro j hj
        refine (h_arg_112 j).2 ⟨⊤, trivial, ?_⟩
        intro y hy
        have hy1 : y ∈ (↑Z.support : Set ↥T.scheme) := hy.1
        rw [h_loc_8732] at hy1
        obtain ⟨C', hC', h_arg_13353⟩ := hy1
        exact (stratum_subset_boundary_support h_arg_190 hT
          (locus_subset_selected_projections _ _ _ hC') j).2 hj h_arg_13353
      calc T.mult ≤ ∑ j ∈ selected_ideal_indices T.ideal T.mult T.boundary, a j := hsum
        _ = ∑ j ∈ selected_ideal_indices T.ideal T.mult T.boundary, lie_generators_eq_smul j * a j := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            rw [h_mem_382 j hj, one_mul]
        _ ≤ e := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    · have h_loc_568 : π x' ∉ Z.support := fun hc => hxe (Scheme.IdealSheafData.mem_support_comap_of_mem_support.2 hc)
      have h_mem_382 : ∀ i : Fin T.boundary.length, lie_generators_eq_smul i = 1 := by
        intro i
        refine (h_arg_112 i).2 ⟨Z.support.compl, (h_loc_11554 (π x')).2 h_loc_568, ?_⟩
        intro y hy
        have hy2 : y ∉ Z.support := (h_loc_11554 y).1 hy.2
        exact absurd hy.1 hy2
      have h_loc_19420 : ideal_order_at T.ideal (π x')
          = ((∑ j ∈ active_ideal_indices T.boundary (π x'), a j : ℕ) : ℕ∞) :=
        local_monomial_stratum h_arg_190 hT (π x') U h_loc_11508 a h_monic_17
      have h1 : (T.mult : ℕ∞) ≤ ideal_order_at T.ideal (π x') := (mem_order_at_least_locus _ _ _).1 bounded_integral_weighted_coeff
      have hsum : T.mult ≤ ∑ j ∈ active_ideal_indices T.boundary (π x'), a j := by
        have hcast : (T.mult : ℕ∞)
            ≤ ((∑ j ∈ active_ideal_indices T.boundary (π x'), a j : ℕ) : ℕ∞) := by
          rw [← h_loc_19420]; exact h1
        exact_mod_cast hcast
      calc T.mult ≤ ∑ j ∈ active_ideal_indices T.boundary (π x'), a j := hsum
        _ ≤ ∑ j : Fin T.boundary.length, a j :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        _ = e := by
            refine Finset.sum_congr rfl ?_
            intro j _
            rw [h_mem_382 j, one_mul]
  set W : X'.Opens :=
    ⟨(⋂ i : Fin T.boundary.length, ((reduction_coefficient i : X'.Opens) : Set ↥X'))
        ∩ ((π ⁻¹ᵁ U : X'.Opens) : Set ↥X'),
      (isOpen_iInter_of_finite fun i => (reduction_coefficient i).isOpen).inter (π ⁻¹ᵁ U).isOpen⟩ with h_loc_14994
  have hxW : x' ∈ W := ⟨Set.mem_iInter.2 (fun i => hxV i), h_loc_11508⟩
  have hWU : W ≤ π ⁻¹ᵁ U := fun y hy => hy.2
  have pri_105 : ∀ i : Fin T.boundary.length,
      ((T.boundary.get i).comap π).comap W.ι =
        (transform_ideal_sheaf π Z (T.boundary.get i)).comap W.ι
          * ((Z.comap π).comap W.ι) ^ lie_generators_eq_smul i := by
    intro i
    have hle : W ≤ reduction_coefficient i := fun y hy => Set.mem_iInter.1 hy.1 i
    have h_loc_24305 := congrArg (fun A => A.comap (X'.homOfLE hle)) (h_arg_11329 i)
    simpa [Scheme.IdealSheafData.ideal_sheaf_comap_mul, Scheme.IdealSheafData.comap_pow,
      ← restrict_ideal_eq_comap_of_le, ideal_sheaf_pullback_eq_comap] using h_loc_24305
  have hcomp : ((X'.homOfLE hWU) ≫ (π ∣_ U)) ≫ U.ι = W.ι ≫ π := by
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, Scheme.homOfLE_ι]
  have hg : ∀ A : T.scheme.IdealSheafData,
      (A.comap U.ι).comap ((X'.homOfLE hWU) ≫ (π ∣_ U)) = (A.comap π).comap W.ι := by
    intro A
    simp only [← Scheme.IdealSheafData.comap_comp]
    rw [hcomp]
  rw [foldr_mul_of_fn] at h_monic_17
  have h_loc_12258 : (T.ideal.comap π).comap W.ι =
      ∏ i : Fin T.boundary.length, (((T.boundary.get i).comap π).comap W.ι) ^ a i := by
    calc (T.ideal.comap π).comap W.ι
        = (T.ideal.comap U.ι).comap ((X'.homOfLE hWU) ≫ (π ∣_ U)) := (hg _).symm
      _ = (∏ i : Fin T.boundary.length, ((T.boundary.get i).comap U.ι) ^ a i).comap
            ((X'.homOfLE hWU) ≫ (π ∣_ U)) := by rw [h_monic_17]
      _ = ∏ i : Fin T.boundary.length,
            (((T.boundary.get i).comap U.ι) ^ a i).comap
              ((X'.homOfLE hWU) ≫ (π ∣_ U)) := comap_fin_prod _ _
      _ = ∏ i : Fin T.boundary.length, (((T.boundary.get i).comap π).comap W.ι) ^ a i := by
            refine Finset.prod_congr rfl ?_
            intro i _
            rw [Scheme.IdealSheafData.comap_pow, hg]
  have height_bound_prod : (T.ideal.comap π).comap W.ι =
      (∏ i : Fin T.boundary.length,
          ((transform_ideal_sheaf π Z (T.boundary.get i)).comap W.ι) ^ a i)
        * ((Z.comap π).comap W.ι) ^ e := by
    rw [h_loc_12258]
    have h_loc_5629 : ∀ i : Fin T.boundary.length,
        (((T.boundary.get i).comap π).comap W.ι) ^ a i
          = ((transform_ideal_sheaf π Z (T.boundary.get i)).comap W.ι) ^ a i
              * (((Z.comap π).comap W.ι) ^ (lie_generators_eq_smul i * a i)) := by
      intro i
      rw [pri_105 i, mul_pow, ← pow_mul]
    rw [Finset.prod_congr rfl (fun i _ => h_loc_5629 i), Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
  have h_loc_21380 : ideal_sheaf_condition_3 ((Z.comap π).comap W.ι) := by
    have h0 : ideal_sheaf_condition_3 (Z.comap π) := by
      have hc := pullback_ideal_sheaf_condition ideal_condition_of_lt_length
      rwa [ideal_sheaf_pullback_eq_comap] at hc
    exact h0.marked_transform_pullback W.ι
  have h_loc_2092 : ((Z.comap π).comap W.ι) ^ T.mult * J.comap W.ι
      = (T.ideal.comap π).comap W.ι := by
    rw [← Scheme.IdealSheafData.comap_pow, ← Scheme.IdealSheafData.ideal_sheaf_comap_mul, blo_104]
  have hrw : ((Z.comap π).comap W.ι) ^ T.mult *
      ((∏ i : Fin T.boundary.length,
          ((transform_ideal_sheaf π Z (T.boundary.get i)).comap W.ι) ^ a i)
        * ((Z.comap π).comap W.ι) ^ (e - T.mult))
      = (∏ i : Fin T.boundary.length,
          ((transform_ideal_sheaf π Z (T.boundary.get i)).comap W.ι) ^ a i)
        * ((Z.comap π).comap W.ι) ^ e := by
    rw [← mul_assoc, mul_comm (((Z.comap π).comap W.ι) ^ T.mult), mul_assoc, ← pow_add,
      Nat.add_sub_cancel' h_loc_1208]
  have h_le_4222 : J.comap W.ι =
      (∏ i : Fin T.boundary.length,
          ((transform_ideal_sheaf π Z (T.boundary.get i)).comap W.ι) ^ a i)
        * ((Z.comap π).comap W.ι) ^ (e - T.mult) := by
    refine cancel_ideal_power_left h_loc_21380 T.mult ?_
    rw [h_loc_2092, hrw, height_bound_prod]
  refine ⟨W, hxW, fun i => if hi : (i : ℕ) < T.boundary.length then a ⟨i, hi⟩ else e - T.mult, ?_⟩
  rw [foldr_mul_of_fn,
    transformed_boundary_pow_restrict π Z T.boundary W a (e - T.mult), ideal_sheaf_pullback_eq_comap]
  exact h_le_4222

theorem transformed_boundary_compatible_gap_basis (h_arg_190 : BoundaryIntersectionBounds.{u})
    {T : SchemeOverField.{u}} (hT : BlowupSequence.IsBoundaryCompatibleGapBasis T)
    (h : boundary_order_index T.ideal T.mult T.boundary ≠ 0) :
    BlowupSequence.IsBoundaryCompatibleGapBasis (transform_scheme_with_ideal T) := by
  refine ⟨?_, ?_⟩
  · have key := h_arg_190.normalized_gap_basis_spec T hT.valid
      (IdealSheafTowerWithProjections.smooth_center_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary
        (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)
        (boundary_intersection_subscheme h_arg_190 hT h) (combined_ideal_resolution h_arg_190 hT h)
        (combined_support_subset_order_locus h_arg_190 hT h)
        (combined_ideal_comap_property h_arg_190 hT h)).boundary_tower_of_maximal 1
      (by rw [IdealSheafTowerWithProjections.induced_tower_length]; exact Nat.le_refl 1)
    exact key
  · intro x' hx'
    refine smooth_center_structure h_arg_190 hT
      (exists_extended_bound_model.proj (combine_ideal_sheaves_1 T.ideal T.mult T.boundary))
      (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)
      (exists_extended_bound_model.projection_ideal_compatible _)
      (boundary_intersection_subscheme h_arg_190 hT h)
      (combined_ideal_resolution h_arg_190 hT h)
      (combined_support_subset_order_locus h_arg_190 hT h)
      (by
        rw [support_eq_boundary_locus h_arg_190 hT h, ideal_locus_eq_sunion])
      (semilinear_degree_transfer (T.ideal.comap (exists_extended_bound_model.proj (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)))
        ((combine_ideal_sheaves_1 T.ideal T.mult T.boundary).comap
          (exists_extended_bound_model.proj (combine_ideal_sheaves_1 T.ideal T.mult T.boundary))) T.mult)
      (pow_mul_quotient _ _ _ (combined_ideal_comap_property h_arg_190 hT h))
      x' hx'

private theorem first_stage_complexity_le (h_arg_190 : BoundaryIntersectionBounds.{u})
    {T : SchemeOverField.{u}} (hT : BlowupSequence.IsBoundaryCompatibleGapBasis T)
    (d : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (hlen : 1 ≤ d.length) :
    scheme_complexity (d.obj 1) ≤ T.dim := by
  have key := h_arg_190.stage_dimension_le T hT.valid d.boundary_tower_of_maximal 1
    (by rw [IdealSheafTowerWithProjections.induced_tower_length]; exact hlen)
  rwa [IdealSheafTowerWithProjections.boundary_tower_obj_eq] at key

theorem transform_dimension_le (h_arg_190 : BoundaryIntersectionBounds.{u})
    {T : SchemeOverField.{u}} (hT : BlowupSequence.IsBoundaryCompatibleGapBasis T)
    (h : boundary_order_index T.ideal T.mult T.boundary ≠ 0) :
    scheme_complexity (transform_scheme_with_ideal T).scheme ≤ T.dim :=
  first_stage_complexity_le h_arg_190 hT
    (IdealSheafTowerWithProjections.smooth_center_tower T.structure_morphism_to_spec T.ideal T.mult T.boundary
      (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)
      (boundary_intersection_subscheme h_arg_190 hT h) (combined_ideal_resolution h_arg_190 hT h)
      (combined_support_subset_order_locus h_arg_190 hT h)
      (combined_ideal_comap_property h_arg_190 hT h))
    (Nat.le_refl 1)

private theorem controlled_transform_factorization_1 (h_arg_190 : BoundaryIntersectionBounds.{u})
    {T : SchemeOverField.{u}}
    (hT : BlowupSequence.IsBoundaryCompatibleGapBasis T) {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (Z : T.scheme.IdealSheafData) (hπ : ideal_morphism_condition π Z) (I' : X'.IdealSheafData)
    (hI' : (Z.comap π) ^ T.mult * I' = T.ideal.comap π) (x' : ↥X')
    (hx' : x' ∉ (Z.comap π).support) :
    ideal_order_at I' x' = ideal_order_at T.ideal (π x') := by
  have h1 : ideal_sheaf_stalk (Z.comap π) x' = 1 := by
    rw [Ideal.one_eq_top]
    by_contra hc
    exact hx' ((mem_support_iff_stalk_ne_top _ _).2 hc)
  have h2 : ideal_sheaf_stalk (T.ideal.comap π) x' = ideal_sheaf_stalk I' x' := by
    rw [← hI', ideal_sheaf_stalk_mul, ideal_stalk_pow, h1, one_pow, one_mul]
  have h3 : ideal_order_at I' x' = ideal_order_at (T.ideal.comap π) x' :=
    order_eq_of_stalk_eq h2.symm
  rw [h3]
  exact h_arg_190.local_construction_eq T hT.valid _ π Z hπ x'
    (by rw [ideal_sheaf_pullback_eq_comap]; exact hx') T.ideal

private theorem get_transformed_boundary_2 {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData) (j : Fin L.length) :
    (transform_ideal_list_1 π Z L).get (transformed_boundary_index π Z L j) = transform_ideal_sheaf π Z (L.get j) := by
  simp [transform_ideal_list_1, List.get_eq_getElem, transformed_boundary_index_val, j.isLt]

private theorem get_exceptional_boundary {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData) :
    (transform_ideal_list_1 π Z L).get (transformed_list_index π Z L) = Z.comap π := by
  have hlen : (transform_ideal_list_1 π Z L).length = L.length + 1 :=
    transform_ideal_list_length π Z L
  have hg2 : (transform_ideal_list_1 π Z L).get (Fin.cast hlen.symm (Fin.last L.length))
      = pullback_ideal_sheaf π Z := by
    simp [transform_ideal_list_1, List.get_eq_getElem]
  have hfin : transformed_list_index π Z L = Fin.cast hlen.symm (Fin.last L.length) := by
    apply Fin.val_injective
    simp [exceptional_index_val]
  rw [hfin, hg2, ideal_sheaf_pullback_eq_comap]

private theorem transformed_boundary_index_injective_1 {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) : Function.Injective (transformed_boundary_index π Z L) := by
  intro i j hij
  apply Fin.val_injective
  have h := congrArg (fun z : Fin (transform_ideal_list_1 π Z L).length => (z : ℕ)) hij
  simpa [transformed_boundary_index_val] using h

private theorem transformed_boundary_index_strict_mono {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) : StrictMono (transformed_boundary_index π Z L) := by
  intro i j hij
  rw [Fin.lt_def, transformed_boundary_index_val, transformed_boundary_index_val]
  exact hij

private theorem indices_image_transformed {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData) (S : Finset (Fin L.length)) :
    BlowupSequence.finset_indices (Finset.image (transformed_boundary_index π Z L) S)
      = BlowupSequence.finset_indices S := by
  rw [BlowupSequence.finset_indices_image_strict_mono (transformed_boundary_index π Z L)
    (transformed_boundary_index_strict_mono π Z L) S]
  simp only [transformed_boundary_index_val]
  rfl

private theorem original_indices_image_eq_erase {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData)
    (J' : Finset (Fin (transform_ideal_list_1 π Z L).length)) :
    Finset.image (transformed_boundary_index π Z L) (original_ideal_indices π Z L J') = J'.erase (transformed_list_index π Z L) := by
  classical
  have hlen : (transform_ideal_list_1 π Z L).length = L.length + 1 :=
    transform_ideal_list_length π Z L
  ext i
  constructor
  · intro hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
    refine Finset.mem_erase.2 ⟨?_, (mem_original_indices_iff π Z L J' j).1 hj⟩
    intro hc
    have h1 : ((transformed_boundary_index π Z L j : Fin (transform_ideal_list_1 π Z L).length) : ℕ) = L.length := by
      rw [hc, exceptional_index_val]
    rw [transformed_boundary_index_val] at h1
    exact absurd h1 (Nat.ne_of_lt j.isLt)
  · intro hi
    obtain ⟨eva_108, hmem⟩ := Finset.mem_erase.1 hi
    have h1 : (i : ℕ) < (transform_ideal_list_1 π Z L).length := i.isLt
    have h2 : (i : ℕ) ≠ L.length := by
      intro hc
      exact eva_108 (Fin.val_injective (by rw [hc, exceptional_index_val]))
    have hlt : (i : ℕ) < L.length := by omega
    have local_valuation_transfer_of_variable_family : transformed_boundary_index π Z L ⟨(i : ℕ), hlt⟩ = i := Fin.val_injective (by rw [transformed_boundary_index_val])
    refine Finset.mem_image.2 ⟨⟨(i : ℕ), hlt⟩, ?_, local_valuation_transfer_of_variable_family⟩
    exact (mem_original_indices_iff π Z L J' ⟨(i : ℕ), hlt⟩).2 (by rw [local_valuation_transfer_of_variable_family]; exact hmem)

private theorem monomial_order_at_point (h_arg_190 : BoundaryIntersectionBounds.{u})
    {T : SchemeOverField.{u}}
    (hT : BlowupSequence.IsBoundaryCompatibleGapBasis T) {x : ↥T.scheme} {U : T.scheme.Opens}
    (hxU : x ∈ U) (a : Fin T.boundary.length → ℕ)
    (h_monic_17 : T.ideal.comap U.ι =
      (List.ofFn fun i : Fin T.boundary.length =>
        (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤)
    (S : Finset (Fin T.boundary.length)) (hS : ∀ j ∈ S, x ∈ (T.boundary.get j).support)
    (hcard : S.card < boundary_order_index T.ideal T.mult T.boundary) :
    ∑ j ∈ S, a j < T.mult := by
  classical
  by_contra hc
  push Not at hc
  have h_mem_1123 : x ∈ (↑(indexed_ideal_product T.boundary S).support : Set ↥T.scheme) :=
    mem_support_indexed_product T.boundary S x hS
  obtain ⟨C, hxC, hC⟩ := exists_boundary_component T.boundary S x h_mem_1123
  have h_loc_11950 : ideal_sheaf_order_on T.ideal C = ((∑ j ∈ S, a j : ℕ) : ℕ∞) :=
    boundary_component_local_property h_arg_190 hT hC hxC U hxU a h_monic_17
  have h_loc_7 : ideal_stratum_condition T.ideal T.mult T.boundary S.card S C :=
    ⟨rfl, hC, by rw [h_loc_11950]; exact_mod_cast hc⟩
  have bounded_field_representation_one : 1 ≤ S.card := by
    rcases Nat.eq_zero_or_pos S.card with h0 | hp
    · exfalso
      have hS0 : S = ∅ := Finset.card_eq_zero.1 h0
      rw [hS0, Finset.sum_empty] at hc
      have hm1 : 1 ≤ T.mult := hT.valid.one_le_mult
      omega
    · exact hp
  have hle := (boundary_index_positive_of_stratum T.ideal T.mult T.boundary ⟨S.card, bounded_field_representation_one, S, C, h_loc_7⟩).2.2
    S.card bounded_field_representation_one S C h_loc_7
  omega

private theorem center_eq_selected_boundary (h_arg_190 : BoundaryIntersectionBounds.{u})
    {T : SchemeOverField.{u}}
    (hT : BlowupSequence.IsBoundaryCompatibleGapBasis T)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (Z : T.scheme.IdealSheafData)
    (int_109 : Z = boundary_open_ideal T.boundary (selected_ideal_indices T.ideal T.mult T.boundary)
      (ideal_strata T.ideal T.mult T.boundary)
      (selected_subscheme_support_preimage h_arg_190 hT))
    (hπ : ideal_morphism_condition π Z) (I' : X'.IdealSheafData)
    (hI' : (Z.comap π) ^ T.mult * I' = T.ideal.comap π)
    (J' : Finset (Fin (transform_ideal_list_1 π Z T.boundary).length))
    (hnew : transformed_list_index π Z T.boundary ∉ J') {C' : Set ↥X'}
    (hC' : C' ∈ exists_independent_linear_projections (transform_ideal_list_1 π Z T.boundary) J') :
    ∃ C : Set ↥T.scheme,
      C ∈ exists_independent_linear_projections T.boundary (original_ideal_indices π Z T.boundary J') ∧
        C ∉ ideal_strata T.ideal T.mult T.boundary ∧
        ideal_sheaf_order_on I' C' = ideal_sheaf_order_on T.ideal C := by
  classical
  have h_loc_2541 := (original_indices_image_eq_erase π Z T.boundary J').trans
    (Finset.erase_eq_of_notMem hnew)
  subst int_109
  obtain ⟨hoff, C, hC, h_loc_7499, -, hgen⟩ :=
    h_arg_190.normalized_gap_basis_criterion T hT.valid (selected_ideal_indices T.ideal T.mult T.boundary)
      (ideal_strata T.ideal T.mult T.boundary)
      (locus_subset_selected_projections _ _ _)
      (selected_subscheme_support_preimage h_arg_190 hT) X' π hπ
      (original_ideal_indices π _ T.boundary J') C' (by rw [h_loc_2541]; exact hC')
      (is_irreducible_of_mem_stratum_components hC').genericPoint
      (stratum_generic_point hC')
  refine ⟨C, hC, h_loc_7499, ?_⟩
  have h_loc_22158 : π (is_irreducible_of_mem_stratum_components hC').genericPoint
      = (is_irreducible_of_mem_stratum_components hC).genericPoint :=
    hgen _ (stratum_generic_point hC)
  rw [order_eq_order_at_generic_point I' hC', order_eq_order_at_generic_point T.ideal hC,
    ← h_loc_22158]
  refine controlled_transform_factorization_1 h_arg_190 hT π _ hπ I' hI' _ ?_
  rw [ideal_sheaf_pullback_eq_comap] at hoff
  exact hoff

private theorem combined_ideal_pullback_condition (h_arg_190 : BoundaryIntersectionBounds.{u})
    {T : SchemeOverField.{u}}
    (hT : BlowupSequence.IsBoundaryCompatibleGapBasis T) (h : boundary_order_index T.ideal T.mult T.boundary ≠ 0)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (q : X' ⟶ Spec (CommRingCat.of T.base))
    (hπ : ideal_morphism_condition π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary))
    (I' : X'.IdealSheafData)
    (hI' : ((combine_ideal_sheaves_1 T.ideal T.mult T.boundary).comap π) ^ T.mult * I' = T.ideal.comap π)
    (hT' : BlowupSequence.IsBoundaryCompatibleGapBasis (replace_scheme_and_ideal T π q I'))
    (J' : Finset (Fin (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)
      T.boundary).length))
    (hnew : transformed_list_index π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary ∈ J')
    {C' : Set ↥X'}
    (hC' : C' ∈ exists_independent_linear_projections (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)
      T.boundary) J')
    (h_loc_11950 : (T.mult : ℕ∞) ≤ ideal_sheaf_order_on I' C') :
    boundary_order_index T.ideal T.mult T.boundary
        ≤ (original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary J').card + 1 ∧
      ((original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary J').card
          < boundary_order_index T.ideal T.mult T.boundary →
        ideal_sheaf_order_on I' C' < marked_ideal_order T.ideal T.mult T.boundary) := by
  classical
  have h_loc_10191 : IsGenericPoint (is_irreducible_of_mem_stratum_components hC').genericPoint C' :=
    stratum_generic_point hC'
  have h_mem_739 : (is_irreducible_of_mem_stratum_components hC').genericPoint ∈ C' := by
    have h0 : (is_irreducible_of_mem_stratum_components hC').genericPoint ∈
        closure ({(is_irreducible_of_mem_stratum_components hC').genericPoint} : Set ↥X') :=
      subset_closure rfl
    rwa [h_loc_10191] at h0
  have height_ratio_le : ∀ i : Fin (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)
      T.boundary).length, i ∈ J' →
      C' ⊆ (↑((transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)
        T.boundary).get i).support : Set ↥X') := by
    intro i hi
    exact (h_arg_190.subset_boundary_support_iff (replace_scheme_and_ideal T π q I') hT'.valid J' C' hC' i).2 hi
  have h_mem_2080 : (is_irreducible_of_mem_stratum_components hC').genericPoint ∈
      ((combine_ideal_sheaves_1 T.ideal T.mult T.boundary).comap π).support := by
    have h1 := height_ratio_le _ hnew
    rw [get_exceptional_boundary] at h1
    exact h1 h_mem_739
  have h_mem_887 : π (is_irreducible_of_mem_stratum_components hC').genericPoint ∈
      (combine_ideal_sheaves_1 T.ideal T.mult T.boundary).support :=
    Scheme.IdealSheafData.mem_support_comap_of_mem_support.1 h_mem_2080
  have h_mem_2381 : π (is_irreducible_of_mem_stratum_components hC').genericPoint ∈
      (↑(combine_ideal_sheaves_1 T.ideal T.mult T.boundary).support : Set ↥T.scheme) := h_mem_887
  rw [support_eq_boundary_locus h_arg_190 hT h, ideal_locus_eq_sunion] at h_mem_2381
  obtain ⟨C₀, h_mem_326, h_loc_12384⟩ := h_mem_2381
  have h_mem_2476 : π (is_irreducible_of_mem_stratum_components hC').genericPoint ∈ order_at_least_locus T.ideal T.mult :=
    combined_support_subset_order_locus h_arg_190 hT h h_mem_887
  obtain ⟨U, hU, a, h_monic_17⟩ := hT.boundary_condition_of_order _ h_mem_2476
  have hlo_102 := combined_ideal_transform_condition h_arg_190 hT h π q hπ I' hI' hT' hnew hC'
    U hU a h_monic_17 h_mem_326 h_loc_12384
  have h_mem_634 : C₀ ∈ exists_independent_linear_projections T.boundary (selected_ideal_indices T.ideal T.mult T.boundary) :=
    locus_subset_selected_projections _ _ _ h_mem_326
  have h_loc_11566 : ideal_sheaf_order_on T.ideal C₀
      = ((∑ j ∈ selected_ideal_indices T.ideal T.mult T.boundary, a j : ℕ) : ℕ∞) :=
    boundary_component_local_property h_arg_190 hT h_mem_634 h_loc_12384 U hU a h_monic_17
  have h_loc_10658 : ideal_sheaf_order_on T.ideal C₀ = marked_ideal_order T.ideal T.mult T.boundary :=
    ((selected_stratum_order_eq _ _ _ C₀).1 h_mem_326).2
  rw [h_loc_11566] at hlo_102
  obtain ⟨S1, hS1⟩ : ∃ s : ℕ, s = ∑ i ∈ original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)
      T.boundary J', a i := ⟨_, rfl⟩
  obtain ⟨paired_coordinate_locus_1, hS2⟩ : ∃ s : ℕ, s = ∑ j ∈ selected_ideal_indices T.ideal T.mult T.boundary, a j :=
    ⟨_, rfl⟩
  rw [← hS1, ← hS2] at hlo_102
  have h_lt_1072 : ideal_sheaf_order_on I' C' < ⊤ := by
    refine lt_of_le_of_lt ?_ (lt_of_le_of_ne (le_top : ((S1 : ℕ∞) + (paired_coordinate_locus_1 : ℕ∞)) ≤ ⊤) ?_)
    · rw [← hlo_102]
      exact le_self_add
    · intro hc
      have hcc : ((S1 + paired_coordinate_locus_1 : ℕ) : ℕ∞) = ⊤ := by rw [Nat.cast_add]; exact hc
      simp at hcc
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (ne_of_lt h_lt_1072)
  have hnm : n + T.mult = S1 + paired_coordinate_locus_1 := by
    have nor_101 : ((n + T.mult : ℕ) : ℕ∞) = ((S1 + paired_coordinate_locus_1 : ℕ) : ℕ∞) := by
      rw [Nat.cast_add, Nat.cast_add, hn]
      exact hlo_102
    exact_mod_cast nor_101
  have hmn : T.mult ≤ n := by
    have hc3 : ((T.mult : ℕ) : ℕ∞) ≤ ((n : ℕ) : ℕ∞) := by rw [hn]; exact h_loc_11950
    exact_mod_cast hc3
  by_cases hk : (original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary J').card
      < boundary_order_index T.ideal T.mult T.boundary
  · have h_mem_536 : ∀ j ∈ original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary J',
        π (is_irreducible_of_mem_stratum_components hC').genericPoint ∈ (T.boundary.get j).support := by
      intro j hj
      have h1 := height_ratio_le _ ((mem_original_indices_iff _ _ _ _ j).1 hj)
      rw [get_transformed_boundary_2] at h1
      have h2 : (is_irreducible_of_mem_stratum_components hC').genericPoint ∈
          (transform_ideal_sheaf π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)
            (T.boundary.get j)).support := h1 h_mem_739
      have h3 : (is_irreducible_of_mem_stratum_components hC').genericPoint ∈
          ((T.boundary.get j).comap π).support :=
        Scheme.IdealSheafData.support_antitone (comap_le_transform_1 π _ _) h2
      exact Scheme.IdealSheafData.mem_support_comap_of_mem_support.1 h3
    have hp : S1 < T.mult := by
      rw [hS1]
      exact monomial_order_at_point h_arg_190 hT hU a h_monic_17 _ h_mem_536 hk
    have h_loc_2655 : (selected_ideal_indices T.ideal T.mult T.boundary).card
        = boundary_order_index T.ideal T.mult T.boundary := selected_indices_card_eq_boundary_index h_arg_190 hT h
    have h_mem_953 : ∀ j ∈ selected_ideal_indices T.ideal T.mult T.boundary,
        π (is_irreducible_of_mem_stratum_components hC').genericPoint ∈ (T.boundary.get j).support := by
      intro j hj
      exact (stratum_subset_boundary_support h_arg_190 hT h_mem_634 j).2 hj h_loc_12384
    obtain ⟨j₀, h_arg_4169, h_arg_12572⟩ : ∃ j₀ ∈ selected_ideal_indices T.ideal T.mult T.boundary,
        j₀ ∉ original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary J' := by
      by_contra hc
      push Not at hc
      have hsub : selected_ideal_indices T.ideal T.mult T.boundary
          ⊆ original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary J' :=
        fun j hj => hc j hj
      have hcc := Finset.card_le_card hsub
      omega
    have h_le_2964 : (∑ j ∈ (selected_ideal_indices T.ideal T.mult T.boundary).erase j₀, a j) < T.mult := by
      refine monomial_order_at_point h_arg_190 hT hU a h_monic_17 _
        (fun j hj => h_mem_953 j (Finset.mem_of_mem_erase hj)) ?_
      have hce := Finset.card_erase_of_mem h_arg_4169
      omega
    have hsplit : (∑ j ∈ (selected_ideal_indices T.ideal T.mult T.boundary).erase j₀, a j) + a j₀ = paired_coordinate_locus_1 := by
      rw [hS2]
      exact Finset.sum_erase_add _ _ h_arg_4169
    have h_le_1985 : T.mult ≤ ∑ j ∈ insert j₀ (original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)
        T.boundary J'), a j := by
      rw [Finset.sum_insert h_arg_12572, ← hS1]
      omega
    have h_mem_335 : π (is_irreducible_of_mem_stratum_components hC').genericPoint ∈
        (↑(indexed_ideal_product T.boundary (insert j₀ (original_ideal_indices π
          (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary J'))).support : Set ↥T.scheme) := by
      refine mem_support_indexed_product T.boundary _ _ ?_
      intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj2
      · exact h_mem_953 _ h_arg_4169
      · exact h_mem_536 _ hj2
    obtain ⟨C, hxC, h_loc_24457⟩ :=
      exists_boundary_component T.boundary _ _ h_mem_335
    have h_loc_12316 : ideal_sheaf_order_on T.ideal C
        = ((∑ j ∈ insert j₀ (original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)
            T.boundary J'), a j : ℕ) : ℕ∞) :=
      boundary_component_local_property h_arg_190 hT h_loc_24457 hxC U hU a h_monic_17
    have h_loc_7 : ideal_stratum_condition T.ideal T.mult T.boundary
        (insert j₀ (original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary J')).card
        (insert j₀ (original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary J')) C :=
      ⟨rfl, h_loc_24457, by rw [h_loc_12316]; exact_mod_cast h_le_1985⟩
    have bounded_field_representation_one : 1 ≤ (insert j₀ (original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)
        T.boundary J')).card := Finset.card_pos.2 ⟨j₀, Finset.mem_insert_self _ _⟩
    have h_loc_14179 := (boundary_index_positive_of_stratum T.ideal T.mult T.boundary ⟨_, bounded_field_representation_one, _, _, h_loc_7⟩).2.2
      _ bounded_field_representation_one _ _ h_loc_7
    have h_loc_14249 : (insert j₀ (original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)
        T.boundary J')).card
        ≤ (original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary J').card + 1 :=
      Finset.card_insert_le _ _
    refine ⟨by omega, fun _ => ?_⟩
    rw [← hn, ← h_loc_10658, h_loc_11566, ← hS2]
    have hlt : n < paired_coordinate_locus_1 := by omega
    exact_mod_cast hlt
  · exact ⟨by omega, fun hc => absurd hc hk⟩

private theorem combined_ideal_transform (h_arg_190 : BoundaryIntersectionBounds.{u})
    {T : SchemeOverField.{u}}
    (hT : BlowupSequence.IsBoundaryCompatibleGapBasis T) (h : boundary_order_index T.ideal T.mult T.boundary ≠ 0)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (q : X' ⟶ Spec (CommRingCat.of T.base))
    (h_mem_666 : combine_ideal_sheaves_1 T.ideal T.mult T.boundary =
      boundary_open_ideal T.boundary (selected_ideal_indices T.ideal T.mult T.boundary)
        (ideal_strata T.ideal T.mult T.boundary)
        (selected_subscheme_support_preimage h_arg_190 hT))
    (hπ : ideal_morphism_condition π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary))
    (I' : X'.IdealSheafData)
    (hI' : ((combine_ideal_sheaves_1 T.ideal T.mult T.boundary).comap π) ^ T.mult * I' = T.ideal.comap π)
    (hT' : BlowupSequence.IsBoundaryCompatibleGapBasis (replace_scheme_and_ideal T π q I'))
    (h' : boundary_order_index I' T.mult
      (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary) ≠ 0) :
    boundary_order_index T.ideal T.mult T.boundary
        < boundary_order_index I' T.mult
          (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary) ∨
      (boundary_order_index T.ideal T.mult T.boundary
          = boundary_order_index I' T.mult
            (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary) ∧
        (marked_ideal_order I' T.mult
              (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary)
            < marked_ideal_order T.ideal T.mult T.boundary ∨
          (marked_ideal_order T.ideal T.mult T.boundary
              = marked_ideal_order I' T.mult
                (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary) ∧
            List.Lex (· < ·)
              (BlowupSequence.finset_indices (selected_ideal_indices T.ideal T.mult T.boundary))
              (BlowupSequence.finset_indices
                (selected_ideal_indices I' T.mult
                  (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)
                    T.boundary)))))) := by
  classical
  have hA : ∀ (J' : Finset (Fin (transform_ideal_list_1 π
        (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary).length)) (C' : Set ↥X'),
      C' ∈ exists_independent_linear_projections (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)
        T.boundary) J' →
      (T.mult : ℕ∞) ≤ ideal_sheaf_order_on I' C' → 1 ≤ J'.card →
      boundary_order_index T.ideal T.mult T.boundary ≤ J'.card := by
    intro J' C' hmem h_loc_15720 bounded_field_representation_one
    by_cases hnew : transformed_list_index π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary ∈ J'
    · have hx := combined_ideal_pullback_condition h_arg_190 hT h π q hπ I' hI' hT' J' hnew hmem
        h_loc_15720
      have h_loc_14368 := Finset.card_erase_of_mem hnew
      have h_loc_2541 := original_indices_image_eq_erase π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)
        T.boundary J'
      have h_le_8500 : (Finset.image (transformed_boundary_index π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary)
            (original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary J')).card
          = (original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary J').card :=
        Finset.card_image_of_injective _
          (transformed_boundary_index_injective_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary)
      rw [h_loc_2541] at h_le_8500
      have h1 := hx.1
      omega
    · obtain ⟨C, hC, -, h_loc_757⟩ :=
        center_eq_selected_boundary h_arg_190 hT π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)
          h_mem_666 hπ I' hI' J' hnew hmem
      have h_loc_2541 := (original_indices_image_eq_erase π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary
        J').trans (Finset.erase_eq_of_notMem hnew)
      have h_le_8500 : (Finset.image (transformed_boundary_index π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary)
            (original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary J')).card
          = (original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary J').card :=
        Finset.card_image_of_injective _
          (transformed_boundary_index_injective_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary)
      rw [h_loc_2541] at h_le_8500
      have h_loc_7 : ideal_stratum_condition T.ideal T.mult T.boundary
          (original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary J').card
          (original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary J') C :=
        ⟨rfl, hC, by rw [← h_loc_757]; exact h_loc_15720⟩
      have h_loc_5636 : 1 ≤ (original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)
          T.boundary J').card := by omega
      have hle := (boundary_index_positive_of_stratum T.ideal T.mult T.boundary ⟨_, h_loc_5636, _, _, h_loc_7⟩).2.2
        _ h_loc_5636 _ _ h_loc_7
      omega
  obtain ⟨J₁, C₁, h_loc_14556⟩ := exists_stratum_of_index_ne_zero I' T.mult
    (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary) h'
  have h_loc_150 : J₁.card = boundary_order_index I' T.mult
        (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary) ∧
      C₁ ∈ exists_independent_linear_projections (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)
        T.boundary) J₁ ∧ (T.mult : ℕ∞) ≤ ideal_sheaf_order_on I' C₁ := h_loc_14556
  obtain ⟨h_le_5321, h_mem_2471, h_loc_1124⟩ := h_loc_150
  have h_loc_3161 : 1 ≤ J₁.card := by
    rw [h_le_5321]
    exact Nat.pos_of_ne_zero h'
  have h_loc_241 : boundary_order_index T.ideal T.mult T.boundary
      ≤ boundary_order_index I' T.mult
        (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary) := by
    rw [← h_le_5321]
    exact hA J₁ C₁ h_mem_2471 h_loc_1124 h_loc_3161
  rcases lt_or_eq_of_le h_loc_241 with hlt | heq
  · exact Or.inl hlt
  refine Or.inr ⟨heq, ?_⟩
  have h_exists_161 : ∃ C : Set ↥X',
      ideal_stratum_condition I' T.mult
          (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary)
          (boundary_order_index I' T.mult
            (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary))
          (selected_ideal_indices I' T.mult
            (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary)) C ∧
        ideal_sheaf_order_on I' C = marked_ideal_order I' T.mult
          (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary) :=
    (selected_ideal_indices_spec h_arg_190 hT' h').1
  obtain ⟨C', h_loc_6082, h_loc_23951⟩ := h_exists_161
  have h_loc_8867 : (selected_ideal_indices I' T.mult
        (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary)).card
        = boundary_order_index I' T.mult
          (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary) ∧
      C' ∈ exists_independent_linear_projections (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary)
        (selected_ideal_indices I' T.mult
          (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary)) ∧
      (T.mult : ℕ∞) ≤ ideal_sheaf_order_on I' C' := h_loc_6082
  obtain ⟨h_arg_1108, h_arg_11135, h_arg_13228⟩ := h_loc_8867
  by_cases hnew : transformed_list_index π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary ∈
      selected_ideal_indices I' T.mult
        (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary)
  · left
    have hx := combined_ideal_pullback_condition h_arg_190 hT h π q hπ I' hI' hT' _ hnew h_arg_11135
      h_arg_13228
    have h_loc_14368 := Finset.card_erase_of_mem hnew
    have h_loc_2541 := original_indices_image_eq_erase π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary
      (selected_ideal_indices I' T.mult
        (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary))
    have h_le_8500 : (Finset.image (transformed_boundary_index π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary)
          (original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary
            (selected_ideal_indices I' T.mult
              (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)
                T.boundary)))).card
        = (original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary
            (selected_ideal_indices I' T.mult
              (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)
                T.boundary))).card :=
      Finset.card_image_of_injective _
        (transformed_boundary_index_injective_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary)
    rw [h_loc_2541] at h_le_8500
    have h_loc_21585 : boundary_order_index I' T.mult
        (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary) ≠ 0 := h'
    have hpos : 1 ≤ (selected_ideal_indices I' T.mult
        (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary)).card := by
      rw [h_arg_1108]
      exact Nat.pos_of_ne_zero h_loc_21585
    have h_loc_12698 : (original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary
        (selected_ideal_indices I' T.mult
          (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary))).card
        < boundary_order_index T.ideal T.mult T.boundary := by omega
    rw [← h_loc_23951]
    exact hx.2 h_loc_12698
  · obtain ⟨C, hC, h_loc_7499, h_loc_757⟩ :=
      center_eq_selected_boundary h_arg_190 hT π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)
        h_mem_666 hπ I' hI' _ hnew h_arg_11135
    have h_loc_11513 := (original_indices_image_eq_erase π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary
      (selected_ideal_indices I' T.mult
        (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary))).trans
      (Finset.erase_eq_of_notMem hnew)
    have h_le_8500 : (Finset.image (transformed_boundary_index π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary)
          (original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary
            (selected_ideal_indices I' T.mult
              (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)
                T.boundary)))).card
        = (original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary
            (selected_ideal_indices I' T.mult
              (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)
                T.boundary))).card :=
      Finset.card_image_of_injective _
        (transformed_boundary_index_injective_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary)
    rw [h_loc_11513] at h_le_8500
    have h_le_2946 : (original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary
        (selected_ideal_indices I' T.mult
          (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary))).card
        = boundary_order_index T.ideal T.mult T.boundary := by
      rw [← h_le_8500, h_arg_1108]
      exact heq.symm
    have h_lt_825 : (T.mult : ℕ∞) ≤ ideal_sheaf_order_on T.ideal C := by
      rw [← h_loc_757]
      exact h_arg_13228
    have h_loc_7939 : ideal_stratum_condition T.ideal T.mult T.boundary
        (boundary_order_index T.ideal T.mult T.boundary)
        (original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary
          (selected_ideal_indices I' T.mult
            (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary))) C :=
      ⟨h_le_2946, hC, h_lt_825⟩
    have h_le_1850 : marked_ideal_order I' T.mult
        (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary)
        ≤ marked_ideal_order T.ideal T.mult T.boundary := by
      rw [← h_loc_23951, h_loc_757]
      exact (boundary_stratum_condition_1 h_arg_190 hT h).2.1 _ _ h_loc_7939
    rcases lt_or_eq_of_le h_le_1850 with wed_100 | wed_100
    · exact Or.inl wed_100
    refine Or.inr ⟨wed_100.symm, ?_⟩
    have h_loc_17127 : ideal_sheaf_order_on T.ideal C = marked_ideal_order T.ideal T.mult T.boundary := by
      rw [← h_loc_757, h_loc_23951, wed_100]
    have h_loc_11207 : local_reconstruction_condition T.ideal T.mult T.boundary
        (original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary
          (selected_ideal_indices I' T.mult
            (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary))) :=
      ⟨C, h_loc_7939, h_loc_17127⟩
    have h_loc_814 := (selected_ideal_indices_spec h_arg_190 hT h).2 _ h_loc_11207
    have commuting_matrix_polynomial_relation : BlowupSequence.finset_indices (selected_ideal_indices I' T.mult
          (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary))
        = BlowupSequence.finset_indices
          (original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary
            (selected_ideal_indices I' T.mult
              (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary))) := by
      conv_lhs => rw [← h_loc_11513]
      exact indices_image_transformed π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)
        T.boundary _
    rcases trichotomous_of (List.Lex (· < ·))
        (BlowupSequence.finset_indices (selected_ideal_indices T.ideal T.mult T.boundary))
        (BlowupSequence.finset_indices
          (original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary
            (selected_ideal_indices I' T.mult
              (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary))))
      with h_loc_9437 | h_arg_11948 | h_loc_9437
    · rw [commuting_matrix_polynomial_relation]
      exact h_loc_9437
    · exfalso
      have h_loc_15262 : original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary
            (selected_ideal_indices I' T.mult
              (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary))
          = selected_ideal_indices T.ideal T.mult T.boundary := by
        ext j
        constructor
        · intro hj
          have h1 : (j : ℕ) ∈ BlowupSequence.finset_indices
              (original_ideal_indices π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) T.boundary
                (selected_ideal_indices I' T.mult
                  (transform_ideal_list_1 π (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)
                    T.boundary))) := (BlowupSequence.mem_finset_indices_iff _ _).2 ⟨j, hj, rfl⟩
          rw [← h_arg_11948] at h1
          obtain ⟨deriv_eq_sub_base_value, hj2, h_loc_23247⟩ := (BlowupSequence.mem_finset_indices_iff _ _).1 h1
          have h_le_7686 : deriv_eq_sub_base_value = j := Fin.val_injective h_loc_23247
          rwa [h_le_7686] at hj2
        · intro hj
          have h1 : (j : ℕ) ∈ BlowupSequence.finset_indices
              (selected_ideal_indices T.ideal T.mult T.boundary) :=
            (BlowupSequence.mem_finset_indices_iff _ _).2 ⟨j, hj, rfl⟩
          rw [h_arg_11948] at h1
          obtain ⟨deriv_eq_sub_base_value, hj2, h_loc_23247⟩ := (BlowupSequence.mem_finset_indices_iff _ _).1 h1
          have h_le_7686 : deriv_eq_sub_base_value = j := Fin.val_injective h_loc_23247
          rwa [h_le_7686] at hj2
      apply h_loc_7499
      refine (selected_stratum_order_eq _ _ _ C).2 ⟨⟨?_, ?_, ?_⟩, h_loc_17127⟩
      · exact selected_indices_card_eq_boundary_index h_arg_190 hT h
      · rw [← h_loc_15262]
        exact hC
      · exact h_lt_825
    · exact absurd h_loc_9437 h_loc_814

theorem transform_invariant_dichotomy (h_arg_190 : BoundaryIntersectionBounds.{u})
    {T : SchemeOverField.{u}} (hT : BlowupSequence.IsBoundaryCompatibleGapBasis T)
    (h : boundary_order_index T.ideal T.mult T.boundary ≠ 0) :
    boundary_order_index (transform_scheme_with_ideal T).ideal (transform_scheme_with_ideal T).mult
        (transform_scheme_with_ideal T).boundary = 0 ∨
      BlowupSequence.LocalGeneratingSystemBounds.IntegralLieBracketBasis (BlowupSequence.addition_formula_derivatives T.ideal T.mult T.boundary)
        (BlowupSequence.addition_formula_derivatives (transform_scheme_with_ideal T).ideal (transform_scheme_with_ideal T).mult
          (transform_scheme_with_ideal T).boundary) := by
  classical
  by_cases h' : boundary_order_index (transform_scheme_with_ideal T).ideal (transform_scheme_with_ideal T).mult
      (transform_scheme_with_ideal T).boundary = 0
  · exact Or.inl h'
  refine Or.inr ?_
  have hT' : BlowupSequence.IsBoundaryCompatibleGapBasis
      (replace_scheme_and_ideal T (exists_extended_bound_model.proj (combine_ideal_sheaves_1 T.ideal T.mult T.boundary))
        (exists_extended_bound_model.proj (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) ≫ T.structure_morphism_to_spec)
        (semilinear_degree_transfer (T.ideal.comap (exists_extended_bound_model.proj (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)))
          ((combine_ideal_sheaves_1 T.ideal T.mult T.boundary).comap
            (exists_extended_bound_model.proj (combine_ideal_sheaves_1 T.ideal T.mult T.boundary))) T.mult)) :=
    transformed_boundary_compatible_gap_basis h_arg_190 hT h
  have hI' : ((combine_ideal_sheaves_1 T.ideal T.mult T.boundary).comap
        (exists_extended_bound_model.proj (combine_ideal_sheaves_1 T.ideal T.mult T.boundary))) ^ T.mult *
      semilinear_degree_transfer (T.ideal.comap (exists_extended_bound_model.proj (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)))
        ((combine_ideal_sheaves_1 T.ideal T.mult T.boundary).comap
          (exists_extended_bound_model.proj (combine_ideal_sheaves_1 T.ideal T.mult T.boundary))) T.mult
      = T.ideal.comap (exists_extended_bound_model.proj (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)) :=
    pow_mul_quotient _ _ _ (combined_ideal_comap_property h_arg_190 hT h)
  exact combined_ideal_transform h_arg_190 hT h
    (exists_extended_bound_model.proj (combine_ideal_sheaves_1 T.ideal T.mult T.boundary))
    (exists_extended_bound_model.proj (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) ≫ T.structure_morphism_to_spec)
    (combined_ideal_eq_selected_boundary h_arg_190 hT h) (exists_extended_bound_model.projection_ideal_compatible _) _ hI' hT' h'

noncomputable def boundary_invariant (T : SchemeOverField.{u}) : ℕ :=
  {p : Finset (Fin T.boundary.length) × Set ↥T.scheme |
      ideal_stratum_condition T.ideal T.mult T.boundary (boundary_order_index T.ideal T.mult T.boundary) p.1 p.2 ∧
        ideal_sheaf_order_on T.ideal p.2 = marked_ideal_order T.ideal T.mult T.boundary}.ncard

noncomputable def resolution_complexity (D : ℕ) (T : SchemeOverField.{u}) :
    Lex (ℕ × Lex (ℕ × ℕ)) :=
  toLex (D - boundary_order_index T.ideal T.mult T.boundary,
    toLex ((marked_ideal_order T.ideal T.mult T.boundary).toNat, boundary_invariant T))

private theorem to_nat_lt_of_lt_of_ne_top {a b : ℕ∞} (hab : a < b) (hb : b ≠ ⊤) :
    a.toNat < b.toNat := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hb
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt hab)
  subst hn
  subst hm
  have hmn : m < n := by exact_mod_cast hab
  simpa using hmn

private theorem boundary_order_index_decreases {D : ℕ} {T1 adjoint_translation_formula : SchemeOverField.{u}}
    (exists_square_parameter_configuration :
      D - boundary_order_index T1.ideal T1.mult T1.boundary
          < D - boundary_order_index adjoint_translation_formula.ideal adjoint_translation_formula.mult adjoint_translation_formula.boundary ∨
        (D - boundary_order_index T1.ideal T1.mult T1.boundary
            = D - boundary_order_index adjoint_translation_formula.ideal adjoint_translation_formula.mult adjoint_translation_formula.boundary ∧
          ((marked_ideal_order T1.ideal T1.mult T1.boundary).toNat
              < (marked_ideal_order adjoint_translation_formula.ideal adjoint_translation_formula.mult adjoint_translation_formula.boundary).toNat ∨
            ((marked_ideal_order T1.ideal T1.mult T1.boundary).toNat
                = (marked_ideal_order adjoint_translation_formula.ideal adjoint_translation_formula.mult adjoint_translation_formula.boundary).toNat ∧
              boundary_invariant T1 < boundary_invariant adjoint_translation_formula)))) :
    resolution_complexity D T1 < resolution_complexity D adjoint_translation_formula := by
  have hgen : ∀ {a b c a' b' c' : ℕ},
      (a < a' ∨ (a = a' ∧ (b < b' ∨ (b = b' ∧ c < c')))) →
      (toLex (a, toLex (b, c)) : Lex (ℕ × Lex (ℕ × ℕ)))
        < toLex (a', toLex (b', c')) := by
    intro a b c a' b' c' hh
    rcases hh with h1 | ⟨rfl, h1⟩
    · exact Prod.Lex.left _ _ h1
    · refine Prod.Lex.right _ ?_
      rcases h1 with h2 | ⟨rfl, h2⟩
      · exact Prod.Lex.left _ _ h2
      · exact Prod.Lex.right _ h2
  exact hgen exists_square_parameter_configuration

theorem boundary_index_transform (h_arg_190 : BoundaryIntersectionBounds.{u}) {D : ℕ} {T : SchemeOverField.{u}}
    (hT : BlowupSequence.IsBoundaryCompatibleGapBasis T)
    (h : boundary_order_index T.ideal T.mult T.boundary ≠ 0)
    (hD : scheme_complexity T.scheme ≤ D)
    (h' : boundary_order_index (transform_scheme_with_ideal T).ideal (transform_scheme_with_ideal T).mult
      (transform_scheme_with_ideal T).boundary ≠ 0) :
    resolution_complexity D (transform_scheme_with_ideal T) < resolution_complexity D T := by
  classical
  have h_loc_16237 : BlowupSequence.IsBoundaryCompatibleGapBasis (transform_scheme_with_ideal T) :=
    transformed_boundary_compatible_gap_basis h_arg_190 hT h
  have h_loc_15556 := (transform_invariant_dichotomy h_arg_190 hT h).resolve_left h'
  have h_loc_18880 :
      boundary_order_index T.ideal T.mult T.boundary
          < boundary_order_index (transform_scheme_with_ideal T).ideal (transform_scheme_with_ideal T).mult
              (transform_scheme_with_ideal T).boundary ∨
        (boundary_order_index T.ideal T.mult T.boundary
            = boundary_order_index (transform_scheme_with_ideal T).ideal (transform_scheme_with_ideal T).mult
                (transform_scheme_with_ideal T).boundary ∧
          (marked_ideal_order (transform_scheme_with_ideal T).ideal (transform_scheme_with_ideal T).mult
                (transform_scheme_with_ideal T).boundary
              < marked_ideal_order T.ideal T.mult T.boundary ∨
            (marked_ideal_order T.ideal T.mult T.boundary
                = marked_ideal_order (transform_scheme_with_ideal T).ideal (transform_scheme_with_ideal T).mult
                    (transform_scheme_with_ideal T).boundary ∧
              List.Lex (· < ·)
                (BlowupSequence.finset_indices (selected_ideal_indices T.ideal T.mult T.boundary))
                (BlowupSequence.finset_indices
                  (selected_ideal_indices (transform_scheme_with_ideal T).ideal (transform_scheme_with_ideal T).mult
                    (transform_scheme_with_ideal T).boundary))))) := h_loc_15556
  refine boundary_order_index_decreases ?_
  rcases h_loc_18880 with hrank | ⟨hrank, h_mem_588⟩
  · left
    obtain ⟨J, C, h_loc_7⟩ :=
      exists_stratum_of_index_ne_zero (transform_scheme_with_ideal T).ideal (transform_scheme_with_ideal T).mult
        (transform_scheme_with_ideal T).boundary h'
    unfold ideal_stratum_condition at h_loc_7
    obtain ⟨hcard, h_mem_1238, -⟩ := h_loc_7
    have hlt : J.card < scheme_complexity (transform_scheme_with_ideal T).scheme :=
      h_arg_190.boundary_index_lt (transform_scheme_with_ideal T) h_loc_16237.valid J ⟨C, h_mem_1238⟩
    have hdim : scheme_complexity (transform_scheme_with_ideal T).scheme ≤ D :=
      le_trans (transform_dimension_le h_arg_190 hT h) hD
    omega
  · right
    refine ⟨by rw [hrank], ?_⟩
    rcases h_mem_588 with com_102 | ⟨com_102, hpos⟩
    · left
      exact to_nat_lt_of_lt_of_ne_top com_102 (boundary_stratum_condition_1 h_arg_190 hT h).2.2.2.ne
    · right
      refine ⟨by rw [com_102], ?_⟩
      exact combined_center_blowup h_arg_190 hT h
        (exists_extended_bound_model.proj (combine_ideal_sheaves_1 T.ideal T.mult T.boundary))
        (exists_extended_bound_model.proj (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) ≫ T.structure_morphism_to_spec)
        (exists_extended_bound_model.projection_ideal_compatible _)
        (semilinear_degree_transfer (T.ideal.comap (exists_extended_bound_model.proj (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)))
          ((combine_ideal_sheaves_1 T.ideal T.mult T.boundary).comap
            (exists_extended_bound_model.proj (combine_ideal_sheaves_1 T.ideal T.mult T.boundary))) T.mult)
        (pow_mul_quotient _ _ _ (combined_ideal_comap_property h_arg_190 hT h))
        h_loc_16237 h' hrank.symm com_102.symm

private theorem transform_comap_of_center_eq {X Y : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X]
    [AlgebraicGeometry.IsNoetherian Y] (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (Z : X.IdealSheafData) (Z' : Y.IdealSheafData) (int_109 : Z' = Z.comap g)
    (I : X.IdealSheafData) (m : ℕ) (L : List X.IdealSheafData) (L' : List Y.IdealSheafData)
    (hL : SchemeOverField.boundary_list_relation (List.map (fun D => D.comap g) L) L')
    (height_ratio_le : ∃ J : (exists_extended_bound_model Z).IdealSheafData,
      (Z.comap (exists_extended_bound_model.proj Z)) ^ m * J = I.comap (exists_extended_bound_model.proj Z))
    (h_loc_16767 : ∃ J : (exists_extended_bound_model Z').IdealSheafData,
      (Z'.comap (exists_extended_bound_model.proj Z')) ^ m * J = (I.comap g).comap (exists_extended_bound_model.proj Z'))
    (hBC : ideal_morphism_condition (CategoryTheory.Limits.pullback.snd (exists_extended_bound_model.proj Z) g) (Z.comap g)) :
    ∃ φ : exists_extended_bound_model Z' ⟶ exists_extended_bound_model Z, AlgebraicGeometry.Flat φ ∧
      φ ≫ exists_extended_bound_model.proj Z = exists_extended_bound_model.proj Z' ≫ g ∧
        semilinear_degree_transfer ((I.comap g).comap (exists_extended_bound_model.proj Z')) (Z'.comap (exists_extended_bound_model.proj Z')) m =
            (semilinear_degree_transfer (I.comap (exists_extended_bound_model.proj Z)) (Z.comap (exists_extended_bound_model.proj Z)) m).comap φ ∧
          SchemeOverField.boundary_list_relation
            (List.map (fun D => D.comap φ) (transform_ideal_list_1 (exists_extended_bound_model.proj Z) Z L))
            (transform_ideal_list_1 (exists_extended_bound_model.proj Z') Z' L') := by
  classical
  have : AlgebraicGeometry.IsNoetherian (exists_extended_bound_model Z) :=
    noetherian_of_ideal_morphism (exists_extended_bound_model.projection_ideal_compatible Z)
  have : AlgebraicGeometry.IsNoetherian (exists_extended_bound_model Z') :=
    noetherian_of_ideal_morphism (exists_extended_bound_model.projection_ideal_compatible Z')
  have h_loc_21123 : ideal_morphism_condition (exists_extended_bound_model.proj Z') (Z.comap g) := by
    rw [← int_109]
    exact exists_extended_bound_model.projection_ideal_compatible Z'
  obtain ⟨e, hsnd⟩ := h_loc_21123.uniformization_comparison_of_kernel_and_action hBC
  obtain ⟨φ, hφ⟩ : ∃ φ : exists_extended_bound_model Z' ⟶ exists_extended_bound_model Z, φ = e.hom ≫
      CategoryTheory.Limits.pullback.fst (exists_extended_bound_model.proj Z) g := ⟨_, rfl⟩
  have hcomm : φ ≫ exists_extended_bound_model.proj Z = exists_extended_bound_model.proj Z' ≫ g := by
    rw [hφ, Category.assoc, CategoryTheory.Limits.pullback.condition, ← Category.assoc, hsnd]
  have hsq : IsPullback φ (exists_extended_bound_model.proj Z') (exists_extended_bound_model.proj Z) g := by
    refine IsPullback.of_iso_pullback ⟨hcomm⟩ e ?_ hsnd
    exact hφ.symm
  have hF : (Z.comap (exists_extended_bound_model.proj Z)).comap φ = Z'.comap (exists_extended_bound_model.proj Z') := by
    have h1 : (Z.comap (exists_extended_bound_model.proj Z)).comap φ = (Z.comap g).comap (exists_extended_bound_model.proj Z') := by
      simp only [← Scheme.IdealSheafData.comap_comp]
      rw [hcomm]
    rw [h1, ← int_109]
  have hI : (I.comap (exists_extended_bound_model.proj Z)).comap φ = (I.comap g).comap (exists_extended_bound_model.proj Z') := by
    simp only [← Scheme.IdealSheafData.comap_comp]
    rw [hcomm]
  refine ⟨φ, ?_, hcomm, ?_, ?_⟩
  · exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @AlgebraicGeometry.Flat) hsq.flip ‹AlgebraicGeometry.Flat g›
  · have hc1 : (Z.comap (exists_extended_bound_model.proj Z)) ^ m *
        semilinear_degree_transfer (I.comap (exists_extended_bound_model.proj Z)) (Z.comap (exists_extended_bound_model.proj Z)) m = I.comap (exists_extended_bound_model.proj Z) :=
      pow_mul_quotient _ _ _ height_ratio_le
    have nor_101 : (Z'.comap (exists_extended_bound_model.proj Z')) ^ m *
        semilinear_degree_transfer ((I.comap g).comap (exists_extended_bound_model.proj Z')) (Z'.comap (exists_extended_bound_model.proj Z')) m =
          (I.comap g).comap (exists_extended_bound_model.proj Z') := pow_mul_quotient _ _ _ h_loc_16767
    have hc3 : (Z'.comap (exists_extended_bound_model.proj Z')) ^ m *
        (semilinear_degree_transfer (I.comap (exists_extended_bound_model.proj Z)) (Z.comap (exists_extended_bound_model.proj Z)) m).comap φ =
          (I.comap g).comap (exists_extended_bound_model.proj Z') := by
      have h4 := congrArg (fun J : (exists_extended_bound_model Z).IdealSheafData => J.comap φ) hc1
      simpa only [Scheme.IdealSheafData.ideal_sheaf_comap_mul, Scheme.IdealSheafData.comap_pow, hF, hI]
        using h4
    exact (((exists_extended_bound_model.projection_ideal_compatible Z').condition_comap_of_morphism).pow m).laurent_coefficient_bound
      (nor_101.trans hc3.symm)
  · have hst : ∀ D : X.IdealSheafData, (transform_ideal_sheaf (exists_extended_bound_model.proj Z) Z D).comap φ =
        transform_ideal_sheaf (exists_extended_bound_model.proj Z') Z' (D.comap g) := by
      intro D
      have hD := transform_pullback_compatibility (exists_extended_bound_model.proj Z) g
        (exists_extended_bound_model.proj Z') φ hsq Z D (exists_extended_bound_model.projection_ideal_compatible Z)
      rw [← int_109] at hD
      exact hD
    have h_loc_16384 : (pullback_ideal_sheaf (exists_extended_bound_model.proj Z) Z).comap φ =
        pullback_ideal_sheaf (exists_extended_bound_model.proj Z') Z' := by
      rw [ideal_sheaf_pullback_eq_comap, ideal_sheaf_pullback_eq_comap]
      exact hF
    have htop : transform_ideal_sheaf (exists_extended_bound_model.proj Z') Z' (⊤ : Y.IdealSheafData) = ⊤ := by
      have h0 := comap_le_transform_1 (exists_extended_bound_model.proj Z') Z' (⊤ : Y.IdealSheafData)
      rw [Scheme.IdealSheafData.comap_top] at h0
      exact top_le_iff.mp h0
    have is_unit_of_matrix_base_change : List.map (fun D => D.comap φ) (List.map (transform_ideal_sheaf (exists_extended_bound_model.proj Z) Z) L) =
        List.map (transform_ideal_sheaf (exists_extended_bound_model.proj Z') Z') (List.map (fun D => D.comap g) L) := by
      rw [List.map_map, List.map_map]
      refine List.map_congr_left ?_
      intro D _
      simp only [Function.comp_apply]
      exact hst D
    simp only [transform_ideal_list_1, List.map_append, List.map_cons, List.map_nil, is_unit_of_matrix_base_change, h_loc_16384]
    exact BlowupSequence.boundary_relation_append_2
      (SchemeOverField.boundary_list_relation.map (transform_ideal_sheaf (exists_extended_bound_model.proj Z') Z') htop hL)
      (BlowupSequence.boundary_relation_refl _)

theorem boundary_order_pullback (h_arg_190 : BoundaryIntersectionBounds.{u})
    {T : SchemeOverField.{u}} (hT : BlowupSequence.IsBoundaryCompatibleGapBasis T)
    (h : boundary_order_index T.ideal T.mult T.boundary ≠ 0)
    {Y : Scheme.{u}} {k' : Type u} [Field k']
    {q : Y ⟶ Spec (CommRingCat.of k')} {g : Y ⟶ T.scheme} [AlgebraicGeometry.Flat g]
    {E' : List (T.pullback_scheme_with_ideal_over_field Y k' q g).scheme.IdealSheafData}
    (hle_121 : SchemeOverField.boundary_list_relation (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary E')
    (hT' : BlowupSequence.IsBoundaryCompatibleGapBasis ((T.pullback_scheme_with_ideal_over_field Y k' q g).with_boundary E'))
    (h' : boundary_order_index ((T.pullback_scheme_with_ideal_over_field Y k' q g).with_boundary E').ideal
        ((T.pullback_scheme_with_ideal_over_field Y k' q g).with_boundary E').mult
        ((T.pullback_scheme_with_ideal_over_field Y k' q g).with_boundary E').boundary ≠ 0)
    (h_loc_4811 : BlowupSequence.BoundaryStrataCondition T Y k' q g)
    (h_arg_3992 : boundary_order_index (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal (T.pullback_scheme_with_ideal_over_field Y k' q g).mult
        (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary = boundary_order_index T.ideal T.mult T.boundary)
    (h_arg_11097 : marked_ideal_order (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal (T.pullback_scheme_with_ideal_over_field Y k' q g).mult
        (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary = marked_ideal_order T.ideal T.mult T.boundary)
    (h_loc_14003 : selected_ideal_indices (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal (T.pullback_scheme_with_ideal_over_field Y k' q g).mult
        (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary =
      Finset.image (BlowupSequence.pullback_boundary_index T Y k' q g)
        (selected_ideal_indices T.ideal T.mult T.boundary)) :
    ∃ g' : (transform_scheme_with_ideal ((T.pullback_scheme_with_ideal_over_field Y k' q g).with_boundary E')).scheme ⟶
        (transform_scheme_with_ideal T).scheme,
      AlgebraicGeometry.Flat g' ∧
        g' ≫ exists_extended_bound_model.proj (combine_ideal_sheaves_1 T.ideal T.mult T.boundary) =
            exists_extended_bound_model.proj (combine_ideal_sheaves_1 ((T.pullback_scheme_with_ideal_over_field Y k' q g).with_boundary E').ideal
              ((T.pullback_scheme_with_ideal_over_field Y k' q g).with_boundary E').mult
              ((T.pullback_scheme_with_ideal_over_field Y k' q g).with_boundary E').boundary) ≫ g ∧
          (transform_scheme_with_ideal ((T.pullback_scheme_with_ideal_over_field Y k' q g).with_boundary E')).ideal =
              (transform_scheme_with_ideal T).ideal.comap g' ∧
            SchemeOverField.boundary_list_relation
              ((transform_scheme_with_ideal T).pullback_scheme_with_ideal_over_field
                  (transform_scheme_with_ideal ((T.pullback_scheme_with_ideal_over_field Y k' q g).with_boundary E')).scheme k'
                  (transform_scheme_with_ideal ((T.pullback_scheme_with_ideal_over_field Y k' q g).with_boundary E')).structure_morphism_to_spec
                  g').boundary
              (transform_scheme_with_ideal ((T.pullback_scheme_with_ideal_over_field Y k' q g).with_boundary E')).boundary := by
  classical
  have : AlgebraicGeometry.IsNoetherian T.scheme := hT.valid.is_noetherian_of_ideal_morphism
  have : AlgebraicGeometry.IsNoetherian Y := hT'.valid.is_noetherian_of_ideal_morphism
  have h_mem_894 : BlowupSequence.IsBoundaryCompatibleGapBasis (T.pullback_scheme_with_ideal_over_field Y k' q g) :=
    BlowupSequence.gap_basis_with_boundary h_arg_190
      ((T.pullback_scheme_with_ideal_over_field Y k' q g).with_boundary E') hT' (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary hle_121.symm
  have center_eq_comap_1 : combine_ideal_sheaves_1 (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal (T.pullback_scheme_with_ideal_over_field Y k' q g).mult
      (T.pullback_scheme_with_ideal_over_field Y k' q g).boundary = (combine_ideal_sheaves_1 T.ideal T.mult T.boundary).comap g :=
    BlowupSequence.boundary_strata_pullback_1 h_arg_190 T Y k' q g hT h_mem_894 h_loc_4811 h_arg_3992 h_arg_11097
      h_loc_14003
  have int_109 : combine_ideal_sheaves_1 ((T.pullback_scheme_with_ideal_over_field Y k' q g).with_boundary E').ideal
      ((T.pullback_scheme_with_ideal_over_field Y k' q g).with_boundary E').mult
      ((T.pullback_scheme_with_ideal_over_field Y k' q g).with_boundary E').boundary =
      (combine_ideal_sheaves_1 T.ideal T.mult T.boundary).comap g :=
    ((BlowupSequence.combined_ideal_boundary_congr (T.pullback_scheme_with_ideal_over_field Y k' q g).ideal
      (T.pullback_scheme_with_ideal_over_field Y k' q g).mult hle_121).symm).trans center_eq_comap_1
  have hL : SchemeOverField.boundary_list_relation (List.map (fun D => D.comap g) T.boundary) E' := hle_121
  have hBC : ideal_morphism_condition (CategoryTheory.Limits.pullback.snd
      (exists_extended_bound_model.proj (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)) g)
      ((combine_ideal_sheaves_1 T.ideal T.mult T.boundary).comap g) :=
    (exists_extended_bound_model.projection_ideal_compatible (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)).pullback_second_ideal_condition g
  obtain ⟨φ, exists_chain_preimage, hcomm, h_loc_13933, noe_100⟩ :=
    transform_comap_of_center_eq g (combine_ideal_sheaves_1 T.ideal T.mult T.boundary)
      (combine_ideal_sheaves_1 ((T.pullback_scheme_with_ideal_over_field Y k' q g).with_boundary E').ideal
        ((T.pullback_scheme_with_ideal_over_field Y k' q g).with_boundary E').mult
        ((T.pullback_scheme_with_ideal_over_field Y k' q g).with_boundary E').boundary) int_109 T.ideal T.mult T.boundary E' hL
      (combined_ideal_comap_property h_arg_190 hT h)
      (combined_ideal_comap_property h_arg_190 hT' h') hBC
  exact ⟨φ, exists_chain_preimage, hcomm, h_loc_13933, noe_100⟩

end SchemeGeometry_7

end
