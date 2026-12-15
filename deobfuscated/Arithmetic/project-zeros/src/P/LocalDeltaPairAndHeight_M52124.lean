module
public import P.WeightedSequenceElement_M13559
public import P.WeightedMatrixConditionResidue_M40657
public import P.LocalDefectBound_M63302
public import P.UniformizationOfBasisImages_M24216
public import P.EventuallyNormSubFderivLeSecondVariabl_M94378
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.SiegelUniformizationOfSameFibers_M60428
public import P.DisjointAverageNormDistBounds_M28661
public import P.PreservedUnderNonnegShift_M98724
public import P.PolarConeSmulAdd_M19620

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GaloisMeasures_1.ArithmeticMeasures_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field ExtendedRiemannHypothesis_1.Local_1.ResidueConfigurations_1 FiniteMeasureModels

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem projection_finset_sum_zero {E : BlowupSequenceOpenCover L} {ι : Type} (s : Finset ι) (u : ι → E.w.W.M.F)
    (hu : ∀ i, (u i).mul_volume_ball_le_lintegral_of_circle_average = 0) : (prime_power_fiber_scaling_finset_sum s u).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  unfold prime_power_fiber_scaling_finset_sum
  induction s.toList with
  | nil => simp [Mri_100.projection_eq_zero_of_galois]
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, Mri_100.filtration_sum_projection, ih, hu, add_zero]

theorem local_delta_pair_and_height {E : BlowupSequenceOpenCover L} (F : E.WeightSequenceData) (j : ℕ) :
    Loc (fun ω => (F.X.δ j ω, F.X.H j ω)) ∧ Loc (F.X.H j) := by
  have h_loc_15676 : Loc (fun ω => (F.X.indexed_characteristic_locus ω, F.X.V ω, F.X.A ω, F.X.U ω)) := F.X.eventually_norm_sub_fderiv_le_second_variable.1
  have key : ∀ ω ω', (F.X.indexed_characteristic_locus ω, F.X.V ω, F.X.A ω, F.X.U ω) = (F.X.indexed_characteristic_locus ω', F.X.V ω', F.X.A ω', F.X.U ω') →
      (∀ i, F.X.level_integer_value i ω = F.X.level_integer_value i ω') ∧ ∀ i, F.X.T i ω = F.X.T i ω' := by
    intro ω ω' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, -⟩ := h
    have ha : ∀ i, F.X.level_integer_value i ω = F.X.level_integer_value i ω' := fun i => by
      funext c
      simp only [Local_1.ResidueConfigurations_1.invariant_pair_family.level_integer_value, h2, h3]
    refine ⟨ha, fun i => ?_⟩
    induction i with
    | zero => funext c; unfold Local_1.ResidueConfigurations_1.invariant_pair_family.T; rw [h1]
    | succ i ih =>
      funext c
      unfold Local_1.ResidueConfigurations_1.invariant_pair_family.T
      rw [ih, ha]
  refine ⟨h_loc_15676.smooth_curve_pair_function fun ω ω' h => ?_, h_loc_15676.smooth_curve_pair_function fun ω ω' h => ?_⟩
  · obtain ⟨ha, hT⟩ := key ω ω' h
    show (F.X.δ j ω, F.X.H j ω) = (F.X.δ j ω', F.X.H j ω')
    unfold Local_1.ResidueConfigurations_1.invariant_pair_family.δ Local_1.ResidueConfigurations_1.invariant_pair_family.H
    simp only [ha, hT]
  · obtain ⟨ha, -⟩ := key ω ω' h
    show F.X.H j ω = F.X.H j ω'
    unfold Local_1.ResidueConfigurations_1.invariant_pair_family.H
    simp only [ha]

theorem sequence_weight_projection_zero {E : BlowupSequenceOpenCover L} (F : E.WeightSequenceData) : (weighted_sequence_element F).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  refine projection_finset_sum_zero _ _ fun j => ?_
  have hm : (witt_lift_matrix_condition E.w.W fun ω => (F.X.δ j ω, F.X.H j ω)).mul_volume_ball_le_lintegral_of_circle_average = 0 := (E.w.W.eventual_residue_invariants (eventual_residue_model_of_local (local_delta_pair_and_height F j).1)).1
  rw [Mri_100.residue_weight_eq_succ, hm, mul_zero]

theorem projection_weight_zero {E : BlowupSequenceOpenCover L} (F : E.WeightSequenceData) {m : ℕ} (C : characteristic_locus → Fin m) (hC : Loc C) :
    (coloring_weight F C).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  unfold coloring_weight
  have hm : (witt_lift_matrix_condition E.w.W C).mul_volume_ball_le_lintegral_of_circle_average = 0 := (E.w.W.eventual_residue_invariants (eventual_residue_model_of_local hC)).1
  rw [Mri_100.filtration_sum_projection, projection_finset_sum_zero _ _ fun j => ?_, Mri_100.residue_weight_eq_succ, hm, mul_zero, add_zero]
  have hj : (witt_lift_matrix_condition E.w.W (F.X.H j)).mul_volume_ball_le_lintegral_of_circle_average = 0 := (E.w.W.eventual_residue_invariants (eventual_residue_model_of_local (local_delta_pair_and_height F j).2)).1
  rw [Mri_100.residue_weight_eq_succ, hj, mul_zero]

theorem sequence_base_projection_zero {E : BlowupSequenceOpenCover L} (F : E.WeightSequenceData) : F.B.mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  have h_loc_24386 : siegel_uniformization_1 (F.X.X 0) := by
    have h0 := F.X.uniformization_of_basis_images 0 (Nat.zero_le _)
    have h1 := (uniform_pair_iff.1 (uniform_pair_iff.1 h0).2.1).1
    exact (joint_iff_marginals_and_independence.1 h1).1 ⟨0, Nat.succ_pos _⟩
  have h_loc_3113 : SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B F.m (E.frame_vanishing_and_independence F.v) :=
    ⟨F.exists_uniform_encoding_bounds.1, F.exists_uniform_encoding_bounds.2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, F.exists_uniform_encoding_bounds.2.2.2.1⟩
  exact (E.ℛ.preserved_under_nonneg_shift (F.X.X 0) h_loc_3113 F.exists_uniform_encoding_bounds.2.2.2.2 h_loc_24386).mul_volume_ball_le_lintegral_of_circle_average

theorem observable_pair_relation {E : BlowupSequenceOpenCover L} (F : E.WeightSequenceData) {m : ℕ} (C : characteristic_locus → Fin m)
    (hU : siegel_uniformization_1 (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)))
    (hC : observable_relation C (fun ω => (F.X.V ω, F.X.A ω)))
    (h_le_2823 : observable_relation (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)))
    {eventually_eq_of_equal_invariants : ℕ} (hr : F.S.r = eventually_eq_of_equal_invariants + 1) :
    siegel_uniformization_1 (fun ω => ((fun i : Fin (eventually_eq_of_equal_invariants + 1) => F.X.δ i ω), ((fun j : Fin F.S.r => F.X.H j ω), C ω))) := by
  have hj0 : eventually_eq_of_equal_invariants < F.S.r := by omega
  have u1 : siegel_uniformization_1 (fun ω => (F.X.exists_residue_specialization (eventually_eq_of_equal_invariants + 1) ω, F.X.V ω, F.X.A ω)) := by
    refine GaloisSubfields.siegel_uniformization_of_same_fibers_1 (Local_1.ResidueConfigurations_1.BasedComparisonFamily.uniform_residue_triple F.X) (fun ω ω' => ?_) ?_
    · simp only [Prod.mk.injEq]
      rw [NumberFieldGalois.specialization_eq_of_relations, NumberFieldGalois.specialization_eq_of_relations]
      exact and_congr (forall_congr' fun c => by rw [hr]) Iff.rfl
    · simp only [Fintype.card_prod]
      congr 1
      simp only [Fintype.card_fun, ZMod.card, hr]
  have mem_subfield_of_algebraic_sequence : siegel_uniformization_1 (fun ω => ((fun i : Fin (eventually_eq_of_equal_invariants + 1) => F.X.δ i ω), F.X.V ω, F.X.A ω)) := by
    refine GaloisSubfields.siegel_uniformization_of_same_fibers_1 u1 (fun ω ω' => ⟨fun e => Local_1.ResidueConfigurations_1.CommonMeasureFamily.digits_to_residue_triple F.X eventually_eq_of_equal_invariants hj0 ω ω' e,
      fun e => Local_1.ResidueConfigurations_1.CommonMeasureFamily.residue_triple_to_digits F.X eventually_eq_of_equal_invariants hj0 ω ω' e⟩) ?_
    simp only [Fintype.card_prod]
    congr 1
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [← pow_mul, ← pow_mul, mul_comm]
  have h_loc_22182 : siegel_uniformization_1 (fun ω => (F.X.V ω, F.X.A ω)) :=
    ((uniform_pair_iff (E := F.X.exists_residue_specialization (eventually_eq_of_equal_invariants + 1)) (E' := fun ω => (F.X.V ω, F.X.A ω))).1 u1).2.1
  have exists_det_difference_representation : ∀ ω ω', (F.X.V ω, F.X.A ω) = (F.X.V ω', F.X.A ω') ↔
      ((fun j : Fin F.S.r => F.X.H j ω), C ω) = ((fun j : Fin F.S.r => F.X.H j ω'), C ω') :=
    fun ω ω' => ⟨fun e => Prod.ext (Local_1.ResidueConfigurations_1.invariant_pair_family.observable_coordinates_of_pair F.X ω ω' e) (hC ω ω' e),
      fun e => h_le_2823 ω ω' e⟩
  have hcard := GaloisSubfields.card_eq_of_same_uniform_fibers h_loc_22182 hU exists_det_difference_representation
  refine GaloisSubfields.siegel_uniformization_of_same_fibers_1 mem_subfield_of_algebraic_sequence (fun ω ω' => ⟨fun e => ?_, fun e => ?_⟩) ?_
  · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    exact Prod.ext e1 ((exists_det_difference_representation ω ω').1 e2)
  · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    exact Prod.ext e1 ((exists_det_difference_representation ω ω').2 e2)
  · simp only [Fintype.card_prod] at hcard ⊢
    rw [hcard]

def weight_sequence_selection {E : BlowupSequenceOpenCover L} (F : E.WeightSequenceData) {m : ℕ} (C : characteristic_locus → Fin m) (j : Fin F.S.r) :=
  exi_114 (fun ω (i : {i : Fin F.S.r // i ≠ j}) => (F.X.δ i ω, F.X.H i ω)) C

theorem observable_coordinate_bound {E : BlowupSequenceOpenCover L} (F : E.WeightSequenceData) {m : ℕ} (C : characteristic_locus → Fin m) {eventually_eq_of_equal_invariants : ℕ}
    (hr : F.S.r = eventually_eq_of_equal_invariants + 1)
    (hu3 : siegel_uniformization_1 (fun ω => ((fun i : Fin (eventually_eq_of_equal_invariants + 1) => F.X.δ i ω), ((fun j : Fin F.S.r => F.X.H j ω), C ω))))
    (j : Fin F.S.r) : siegel_uniformization_1 (exi_114 (fun ω => (F.X.δ j ω, F.X.H j ω)) (weight_sequence_selection F C j)) := by
  let e0 : ((Fin (eventually_eq_of_equal_invariants + 1) → mem_of_coordinate_extension E.w.D F.S.P) × ((k : Fin F.S.r) → mem_of_coordinate_extension E.w.D (F.S.residue_specialization_index k))) ≃
      ((k : Fin F.S.r) → mem_of_coordinate_extension E.w.D F.S.P × mem_of_coordinate_extension E.w.D (F.S.residue_specialization_index k)) :=
    { toFun := fun p k => (p.1 (Fin.cast hr k), p.2 k)
      invFun := fun g => (fun i => (g (Fin.cast hr.symm i)).1, fun k => (g k).2)
      left_inv := fun p => by
        obtain ⟨a, b⟩ := p
        refine Prod.ext (funext fun i => ?_) rfl
        simp
      right_inv := fun g => by
        funext k
        simp }
  let e1 := e0.trans (Equiv.piSplitAt j fun k : Fin F.S.r => mem_of_coordinate_extension E.w.D F.S.P × mem_of_coordinate_extension E.w.D (F.S.residue_specialization_index k))
  let e := (Equiv.prodAssoc _ _ _).symm.trans ((Equiv.prodCongr e1 (Equiv.refl (Fin m))).trans
    (Equiv.prodAssoc _ _ _))
  exact FiniteMeasureModels.siegel_uniformization_comp_equiv hu3 e

abbrev sequence_point {E : BlowupSequenceOpenCover L} (F : E.WeightSequenceData) (j : Fin F.S.r) : E.w.W.M.F :=
  (F.σ j).toNNReal • witt_lift_matrix_condition E.w.W fun ω => (F.X.δ j ω, F.X.H j ω)

theorem observable_family_bound {E : BlowupSequenceOpenCover L} (F : E.WeightSequenceData) {m : ℕ} (C : characteristic_locus → Fin m) {eventually_eq_of_equal_invariants : ℕ}
    (hr : F.S.r = eventually_eq_of_equal_invariants + 1)
    (hu3 : siegel_uniformization_1 (fun ω => ((fun i : Fin (eventually_eq_of_equal_invariants + 1) => F.X.δ i ω), ((fun j : Fin F.S.r => F.X.H j ω), C ω))))
    (h_loc_6968 : Loc C) (j : Fin F.S.r) :
    Quantitative_1.satisfies_masked_bounds E.w.toMaskedCoefficientBounds (sequence_point F j) ∧ (sequence_point F j).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ ∃ u' : E.w.W.M.F, Quantitative_1.satisfies_masked_bounds E.w.toMaskedCoefficientBounds u' ∧
      Mri_100.compatible_ring_filtrations (sequence_point F j) u' ∧ Mri_100.weighted_witt_matrix_condition (sequence_point F j) u' (coloring_weight F C) ∧
        ∀ i, Mri_100.weighted_witt_matrix_condition (sequence_point F j) u' (sequence_point F i) := by
  have hL := local_delta_pair_and_height F (j : ℕ)
  refine ⟨Quantitative_1.satisfies_masked_bounds.smul (Quantitative_1.valuation_condition_of_local_1 hL.1) _, ?_, ?_⟩
  · have hm : (witt_lift_matrix_condition E.w.W fun ω => (F.X.δ j ω, F.X.H j ω)).mul_volume_ball_le_lintegral_of_circle_average = 0 := (E.w.W.eventual_residue_invariants (eventual_residue_model_of_local hL.1)).1
    rw [Mri_100.residue_weight_eq_succ, hm, mul_zero]
  obtain ⟨u', hu', h_loc_8599, h_loc_19227, h_loc_21313⟩ :=
    ExtendedRiemannHypothesis_1.EquivariantResidueModel.fraction_ring_product_criterion (h := E.w.toMaskedCoefficientBounds) (observable_coordinate_bound F C hr hu3 j) (F.σ j).toNNReal
  have hle_103 := Ext.polar_cone_smul_add E.w.toExt
  have h_loc_798 : BoxCone {x : E.w.W.M.F | mem_polar_cone_1 x} := ⟨by
      have h0 := mem_polar_cone_of_local (W := E.w.W) (Loc.smooth_curve_pair_function h_loc_6968 (Z' := fun _ : characteristic_locus => ()) (fun _ _ _ => rfl))
      rwa [valuation_matrix_const] at h0, fun c x hx => hle_103.2.2 c x hx, fun x hx y hy => hle_103.2.1 x y hx hy⟩
  have h_loc_17132 := (box_cone_and_is_closed_of_bounded_parameters (X := E.w.W.M.F) (weight_sequence_selection F C j)).1
  have hK : BoxCone {y : E.w.W.M.F | Mri_100.weighted_witt_matrix_condition (sequence_point F j) u' y} :=
    ⟨h_loc_21313 0 h_loc_798.zero h_loc_17132.zero, fun c x hx => h_loc_8599.weighted_matrix_condition_smul_2 hx c,
      fun x hx y hy => h_loc_8599.weighted_matrix_condition_add_2 hx hy⟩
  have definable_relation_of_terms : ∀ i : Fin F.S.r, i ≠ j → observable_relation (fun ω => (F.X.δ i ω, F.X.H i ω)) (weight_sequence_selection F C j) := by
    intro i hij ω ω' h
    simp only [weight_sequence_selection, exi_114, Prod.mk.injEq] at h
    exact congrFun h.1 ⟨i, hij⟩
  have bounded_degree_functions : ∀ i : Fin F.S.r, i ≠ j → observable_relation (F.X.H i) (weight_sequence_selection F C j) := by
    intro i hij ω ω' h
    exact congrArg Prod.snd (definable_relation_of_terms i hij ω ω' h)
  have definable_polynomial_system : observable_relation C (weight_sequence_selection F C j) := by
    intro ω ω' h
    simp only [weight_sequence_selection, exi_114, Prod.mk.injEq] at h
    exact h.2
  refine ⟨u', hu', h_loc_8599, ?_, fun i => ?_⟩
  · unfold coloring_weight
    refine hK.box _ (hK.prime_power_fiber_scaling_finset_sum fun i _ => hK.smul _ _ ?_) _ (hK.smul _ _ ?_)
    · have h_loc_11844 := (local_delta_pair_and_height F (i : ℕ)).2
      by_cases hij : i = j
      · subst hij
        exact h_loc_19227 _ (bou_100.mono (bounded_parameter_set_of_loc h_loc_11844) fun ω ω' h => congrArg Prod.snd h)
      · exact h_loc_21313 _ (mem_polar_cone_of_local h_loc_11844) (bou_100.mono (bounded_parameter_set_of_loc h_loc_11844) (bounded_degree_functions i hij))
    · exact h_loc_21313 _ (mem_polar_cone_of_local h_loc_6968) (bou_100.mono (bounded_parameter_set_of_loc h_loc_6968) definable_polynomial_system)
  · by_cases hij : i = j
    · subst hij
      exact h_loc_8599.weighted_matrix_condition_self
    · have h_loc_11844 := (local_delta_pair_and_height F (i : ℕ)).1
      exact hK.smul _ _ (h_loc_21313 _ (mem_polar_cone_of_local h_loc_11844) (bou_100.mono (bounded_parameter_set_of_loc h_loc_11844) (definable_relation_of_terms i hij)))

theorem exists_masked_approximation {E : BlowupSequenceOpenCover L} (y : E.w.W.M.F) (hy : y.mul_volume_ball_le_lintegral_of_circle_average = 0) {σ : Type} (u : σ → E.w.W.M.F)
    (hg : ∀ i, Quantitative_1.satisfies_masked_bounds E.w.toMaskedCoefficientBounds (u i) ∧ (u i).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ ∃ u' : E.w.W.M.F, Quantitative_1.satisfies_masked_bounds E.w.toMaskedCoefficientBounds u' ∧
      Mri_100.compatible_ring_filtrations (u i) u' ∧ Mri_100.weighted_witt_matrix_condition (u i) u' y ∧ ∀ j, Mri_100.weighted_witt_matrix_condition (u i) u' (u j)) :
    ∀ l : List σ, E.S.b y (E.S.exists_fixed_tripotent_of_idempotent ((l.map u).foldr (· ⊞₂ ·) 0)) = matrix_family_bilinear_form y ((l.map u).foldr (· ⊞₂ ·) 0)
  | [] => by
      simp only [List.map_nil, List.foldr_nil]
      show E.S.exists_alg_closed_valuation_extension.b y (E.S.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent 0) = matrix_family_bilinear_form y 0
      rw [E.S.exists_alg_closed_valuation_extension.valuation_transform_zero, E.S.exists_alg_closed_valuation_extension.base_value_eq_zero, bilinear_form_zero_right]
  | a :: l => by
      obtain ⟨hu, -, u', hu', h_loc_8599, h_loc_646, h_le_515⟩ := hg a
      have ht : Mri_100.weighted_witt_matrix_condition (u a) u' ((l.map u).foldr (· ⊞₂ ·) 0) := by
        clear hy hg
        induction l with
        | nil => exact h_loc_8599.weighted_condition_const 0
        | cons b l ih => exact h_loc_8599.weighted_matrix_condition_add_2 (h_le_515 b) ih
      have htm : ((l.map u).foldr (· ⊞₂ ·) 0).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
        clear ht
        induction l with
        | nil => exact Mri_100.projection_eq_zero_of_galois
        | cons b l ih =>
          simp only [List.map_cons, List.foldr_cons, Mri_100.filtration_sum_projection, ih, (hg b).2.1, add_zero]
      simp only [List.map_cons, List.foldr_cons]
      rw [binary_sum_comm, ExtendedRiemannHypothesis_1.EquivariantResidueModel.scaled_distance_comparison E.S hu hu' h_loc_8599 ht h_loc_646 htm hy, h_loc_8599.pairing_box_add_of_opposite ht h_loc_646, exists_masked_approximation y hy u hg l]

theorem observable_sequence_comparison {E : BlowupSequenceOpenCover L} (F : E.WeightSequenceData) {m : ℕ} (C : characteristic_locus → Fin m)
    (hU : siegel_uniformization_1 (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)))
    (hC : observable_relation C (fun ω => (F.X.V ω, F.X.A ω)))
    (h_le_2823 : observable_relation (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω))) :
    com_125.local_derivation_defect E.S.exists_alg_closed_valuation_extension (coloring_weight F C) (weighted_sequence_element F) = 0 := by
  classical
  obtain ⟨eventually_eq_of_equal_invariants, hr⟩ : ∃ eventually_eq_of_equal_invariants, F.S.r = eventually_eq_of_equal_invariants + 1 := ⟨F.S.r - 1, by have := F.S.one_le_rank; omega⟩
  have hu3 := observable_pair_relation F C hU hC h_le_2823 hr
  have h_loc_6968 : Loc C := hU.1.smooth_curve_pair_function fun ω ω' e => congrArg Prod.snd e
  have h_loc_22616 := projection_weight_zero F C h_loc_6968
  have key := exists_masked_approximation (coloring_weight F C) h_loc_22616 (sequence_point F) (observable_family_bound F C hr hu3 h_loc_6968) Finset.univ.toList
  unfold com_125.local_derivation_defect
  rw [sub_eq_zero]
  exact key

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GaloisMeasures_1.ArithmeticMeasures_1

end
