module

public import P.DistLeOfRareResidueError_M97387
import P.BoundedRatioMultiplierEq_M94261
import P.ResidueMapPreservesInvariants_M93060
import P.StepPairingEqIntegral_M95519
import P.DistNormalizeLeOfZero_M88122
import P.InfStepLeSumStep_M77897
import P.ResidueWeightEqSucc_M71103
import P.FrameDistSqEqIntegral_M53332
import P.AlgebraicIndependentOfAdjoinEqTop_M59505
import P.Place_M18843

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantResidueModel
open Ari_102 MetricCone Had_100 PrimeLocalAnalysis com_125.Field

theorem factorization_inf_bound {T : Ari_102.Closed_1} {X Y : T.Sub Unit} (hX : T.PrincipalPartBasis X) (hY : T.PrincipalPartBasis Y) :
    T.relative_subobject_weight X (T.o ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (-1) Y) = T.exi_111 (T.exists_group_factorization 1 X ⊓ T.exists_group_factorization 1 Y) := by
  have h_loc_4813 : T.o ∈ T.C Unit := by
    simpa only [Ari_102.Closed_1.pow_unit_1] using Ari_102.Closed_1.origin_mem_unit_cone_1 (T := T) (ι := Unit)
  have hXC : X ∈ T.C Unit := hX.1
  have h_le_2627 : Y ∈ T.C Unit := hY.1
  have h_loc_23015 : X ≤ T.o := by simpa only [Ari_102.Closed_1.pow_unit_1] using hX.2.1
  have h_loc_9511 : Y ≤ T.o := by simpa only [Ari_102.Closed_1.pow_unit_1] using hY.2.1
  have hpX : T.exists_uniform_valuation_bound_of_is_algebraic (-1) X ∈ T.C Unit := T.iterate_mem_ratio_closure _ _ hXC
  have measure_bound_1 : T.exists_uniform_valuation_bound_of_is_algebraic (-1) Y ∈ T.C Unit := T.iterate_mem_ratio_closure _ _ h_le_2627
  have hn : T.o ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (-1) Y ∈ T.L Unit := by
    have h := T.matrix_mem 0 _ measure_bound_1
    rwa [Ari_102.Closed_1.pow_unit_1, Ari_102.Closed_1.zero_stage_eq_self h_loc_4813, sup_comm] at h
  have twice_const_le : T.o ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (-1) Y ∈ T.C Unit := T.matrix_card_le Unit hn
  have height_linear_forms_le : ∀ {V : T.Sub Unit}, V ∈ T.C Unit → V ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-1) V := fun hV => by
    have h := Ari_102.Closed_1.span_power_bound_antitone_1 (s := -1) (t := 0) (by norm_num) hV
    rwa [Ari_102.Closed_1.zero_stage_eq_self hV] at h
  have hle : T.o ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (-1) Y ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-1) T.o :=
    sup_le (height_linear_forms_le h_loc_4813) ((Ari_102.Closed_1.transform_le_transform_iff _ h_le_2627 h_loc_4813).2 h_loc_9511)
  rw [Ari_102.Closed_1.relative_weight_of_level_bound hX hn hle, Ari_102.Closed_1.pow_unit_1, Ari_102.Closed_1.exists_common_coordinate_indexing]
  have h_loc_12507 : X ≤ (T.o ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (-1) Y) ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-1) X := le_inf (h_loc_23015.trans le_sup_left) (height_linear_forms_le hXC)
  have h0 : T.rel X ((T.o ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (-1) Y) ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-1) X) = 0 := by
    rw [RelativeSubmoduleMeasure.rel_eq_of_inf_eq _ (B' := X) (by rw [inf_eq_left.2 h_loc_12507, inf_idem]), RelativeSubmoduleMeasure.rel_self]
  have e : ∀ {V : T.Sub Unit}, V ∈ T.C Unit → T.exists_uniform_valuation_bound_of_is_algebraic 1 (T.exists_uniform_valuation_bound_of_is_algebraic (-1) V) = V := fun hV => by
    rw [← Ari_102.Closed_1.matrix_pow_prod_add_single _ _ hV, show (1 : ℝ) + -1 = 0 by norm_num, Ari_102.Closed_1.zero_stage_eq_self hV]
  have hA' : T.exists_uniform_valuation_bound_of_is_algebraic 1 ((T.o ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (-1) Y) ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-1) X) = (T.exists_uniform_valuation_bound_of_is_algebraic 1 T.o ⊔ Y) ⊓ X := by
    rw [Ari_102.Closed_1.shift_inf _ twice_const_le hpX, Ari_102.Closed_1.transform_sup _ h_loc_4813 measure_bound_1, e h_le_2627, e hXC]
  have hpure : X ⊓ T.exists_uniform_valuation_bound_of_is_algebraic 1 T.o = T.exists_uniform_valuation_bound_of_is_algebraic 1 X := by
    simpa only [Ari_102.Closed_1.pow_unit_1] using hX.2.2 1 zero_le_one
  have hrel : T.rel ((T.o ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (-1) Y) ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-1) X) X =
      T.rel ((T.exists_uniform_valuation_bound_of_is_algebraic 1 T.o ⊔ Y) ⊓ X) (T.exists_uniform_valuation_bound_of_is_algebraic 1 T.o) := by
    rw [← Ari_102.Closed_1.rel_transform_eq 1 ((T.C Unit).inf_mem twice_const_le hpX) hXC, hA', ← hpure]
    exact RelativeSubmoduleMeasure.rel_eq_of_inf_eq _ (by rw [← inf_assoc, inf_eq_left.2 (inf_le_right : (T.exists_uniform_valuation_bound_of_is_algebraic 1 T.o ⊔ Y) ⊓ X ≤ X)])
  have h_mem_156 : T.exists_group_factorization 1 X ⊓ T.exists_group_factorization 1 Y = (T.exists_uniform_valuation_bound_of_is_algebraic 1 T.o ⊔ Y) ⊓ X ⊔ T.exists_uniform_valuation_bound_of_is_algebraic 1 T.o := by
    simp only [Ari_102.Closed_1.exists_group_factorization, Ari_102.Closed_1.pow_unit_1]
    rw [inf_sup_assoc_of_le X (le_sup_left : T.exists_uniform_valuation_bound_of_is_algebraic 1 T.o ≤ T.exists_uniform_valuation_bound_of_is_algebraic 1 T.o ⊔ Y)]
    ac_rfl
  rw [h0, ENNReal.toReal_zero, sub_zero, hrel, ← RelativeSubmoduleMeasure.rel_sup_right_1, ← h_mem_156]
  simp only [Ari_102.Closed_1.exi_111, Ari_102.Closed_1.pow_unit_1]

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PrimeIdealModel 𝔽 O M P 𝔓} {ι : O →+* prime_field_alg_closure P} {R : Fin_101.{0} (prime_field_alg_closure P)}

theorem average_distance_relative_bound (Z : GradedCoefficientSystem B ι R) (S U : M.Sub Unit) :
    B.T.relative_subobject_weight (B.disjoint_average_norm_dist_bounds S) (B.T.o ⊔ B.T.exists_uniform_valuation_bound_of_is_algebraic (-1) (B.disjoint_average_norm_dist_bounds U)) = Fin_101.eta_100 (M := R) (Z.red S ⊓ Z.red U) := by
  rw [← PrimeIdealModel.bounded_ratio_multiplier_eq Z S U]
  exact factorization_inf_bound (B.prime_congruence_1 S).1 (B.prime_congruence_1 U).1

theorem negative_power_average_bound (U : M.Sub Unit) :
    (B.exists_alg_closed_valuation_extension.filtration_point (Mri_100.algebraic_independent_of_adjoin_eq_top U)).pt.1 = B.T.o ⊔ B.T.exists_uniform_valuation_bound_of_is_algebraic (-1) (B.disjoint_average_norm_dist_bounds U) := by
  have h_loc_4813 : B.T.o ∈ B.T.C Unit := by
    simpa only [Ari_102.Closed_1.pow_unit_1] using Ari_102.Closed_1.origin_mem_unit_cone_1 (T := B.T) (ι := Unit)
  have h_ne_zero_1173 : B.disjoint_average_norm_dist_bounds U ∈ B.T.C Unit := (B.prime_congruence_1 U).1.1
  have h_loc_23317 : B.disjoint_average_norm_dist_bounds (⊤ : M.Sub Unit) = B.T.o := B.exists_alg_closed_valuation_extension.image_top_eq_power
  have h_loc_1440 : B.disjoint_average_norm_dist_bounds (⊥ : M.Sub Unit) = ⊥ := B.exists_alg_closed_valuation_extension.local_image_bot
  have hfin : (Set.range (Mri_100.algebraic_independent_of_adjoin_eq_top U).step).Finite := by
    refine (Set.toFinite ({⊤, U, ⊥} : Set (M.Sub Unit))).subset ?_
    rintro _ ⟨a, rfl⟩
    rw [Mri_100.single_step_apply]
    split_ifs <;> simp
  refine (B.exists_alg_closed_valuation_extension.finite_range_condition (Mri_100.algebraic_independent_of_adjoin_eq_top U) hfin).unique ⟨?_, fun b hb => sup_le ?_ ?_⟩
  · rintro _ ⟨β, rfl⟩
    show B.T.exists_uniform_valuation_bound_of_is_algebraic (-β) (B.disjoint_average_norm_dist_bounds ((Mri_100.algebraic_independent_of_adjoin_eq_top U).step β)) ≤ B.T.o ⊔ B.T.exists_uniform_valuation_bound_of_is_algebraic (-1) (B.disjoint_average_norm_dist_bounds U)
    rw [Mri_100.single_step_apply]
    split_ifs with h1 h2
    · rw [h_loc_23317]
      exact (B.T.ackermann_iterate_bound (-β) (by linarith) B.T.o h_loc_4813).trans le_sup_left
    · exact (Ari_102.Closed_1.span_power_bound_antitone_1 (by linarith : (-1 : ℝ) ≤ -β) h_ne_zero_1173).trans le_sup_right
    · rw [h_loc_1440, Ari_102.Closed_1.transform_bot_1]
      exact bot_le
  · have h0 : B.T.exists_uniform_valuation_bound_of_is_algebraic (-0) (B.disjoint_average_norm_dist_bounds ((Mri_100.algebraic_independent_of_adjoin_eq_top U).step 0)) ≤ b := hb ⟨0, rfl⟩
    rwa [neg_zero, Mri_100.step_eq_top_of_nonpos U le_rfl, h_loc_23317, Ari_102.Closed_1.zero_stage_eq_self h_loc_4813] at h0
  · have h1 : B.T.exists_uniform_valuation_bound_of_is_algebraic (-1) (B.disjoint_average_norm_dist_bounds ((Mri_100.algebraic_independent_of_adjoin_eq_top U).step 1)) ≤ b := hb ⟨1, rfl⟩
    rwa [Mri_100.residual_filtration_step_one] at h1

theorem reduction_valuation_ideal (Z : GradedCoefficientSystem B ι R) {y : M.F} (hy : (Set.range y.step).Finite) (U : M.Sub Unit) :
    B.exists_alg_closed_valuation_extension.b y (B.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent (Mri_100.algebraic_independent_of_adjoin_eq_top U)) = matrix_family_bilinear_form (Z.map_105 y).exists_maximal_ideal_of_valuation (Mri_100.algebraic_independent_of_adjoin_eq_top (Z.red U)).exists_maximal_ideal_of_valuation := by
  have hn := negative_power_average_bound (B := B) U
  have form_nonneg_of_mem : B.T.o ⊔ B.T.exists_uniform_valuation_bound_of_is_algebraic (-1) (B.disjoint_average_norm_dist_bounds U) ∈ B.T.L Unit := hn ▸ (B.exists_alg_closed_valuation_extension.filtration_point (Mri_100.algebraic_independent_of_adjoin_eq_top U)).pt.2
  have exists_ad_nilpotent_eigenvector_of_row_pairings : (B.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent (Mri_100.algebraic_independent_of_adjoin_eq_top U)).pt.1 =
      B.T.exists_uniform_valuation_bound_of_is_algebraic (-(-Fin_101.eta_100 U)) (B.T.o ⊔ B.T.exists_uniform_valuation_bound_of_is_algebraic (-1) (B.disjoint_average_norm_dist_bounds U)) := by
    rw [neg_neg, ← hn, ← Fin_101.val_eq_ratio_multiplier, ← Mri_100.residual_total_eq_val]
    exact B.exists_alg_closed_valuation_extension.filtration_point_bound _
  have h0 : B.exists_alg_closed_valuation_extension.compact_chart_density_gluing (B.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent (Mri_100.algebraic_independent_of_adjoin_eq_top U)) = 0 := (B.exists_alg_closed_valuation_extension.filtration_projection_properties (Mri_100.algebraic_independent_of_adjoin_eq_top U) 0).2.1
  have key : ∀ β : ℝ, B.T.relative_subobject_weight (B.disjoint_average_norm_dist_bounds (y.step β))
      (B.T.exists_uniform_valuation_bound_of_is_algebraic (-(-Fin_101.eta_100 U)) (B.T.o ⊔ B.T.exists_uniform_valuation_bound_of_is_algebraic (-1) (B.disjoint_average_norm_dist_bounds U))) =
      (Ari_102.val (Z.red U ⊓ (Z.map_105 y).step β) - if β ≤ 0 then Ari_102.val (Z.red U) else 0) -
        Fin_101.eta_100 U * (Ari_102.val (y.step β) - if β ≤ 0 then Ari_102.paired_integrals_eq_diagonal (M.Sub Unit) else 0) := by
    intro β
    rw [Ari_102.Closed_1.relative_weight_shift (B.prime_congruence_1 _).1 form_nonneg_of_mem, average_distance_relative_bound Z, (B.prime_congruence_1 _).2, GradedCoefficientSystem.map_to_residue_field_step]
    simp only [Fin_101.val_eq_ratio_multiplier, Z.eventually_exists_bounded_ratio_multiplier_1, Fin_101.weight_integral_eq_double_sum, B.pairing_singleton_eq_integral, inf_comm]
    split_ifs <;> ring
  have h_loc_17198 : MeasureTheory.Integrable fun a : ℝ =>
      Ari_102.val (y.step a) - if a ≤ 0 then Ari_102.paired_integrals_eq_diagonal (M.Sub Unit) else 0 := by
    simpa only [top_inf_eq, Ari_102.paired_integrals_eq_diagonal] using Mri_100.integrable_meet_step_sub (⊤ : M.Sub Unit) y
  rw [B.exists_alg_closed_valuation_extension.coefficient_eq_step_integral y hy _ h0, exists_ad_nilpotent_eigenvector_of_row_pairings]
  rw [show (fun β => B.exists_alg_closed_valuation_extension.T.relative_subobject_weight (B.exists_alg_closed_valuation_extension.disjoint_average_norm_dist_bounds (y.step β))
      (B.T.exists_uniform_valuation_bound_of_is_algebraic (-(-Fin_101.eta_100 U)) (B.T.o ⊔ B.T.exists_uniform_valuation_bound_of_is_algebraic (-1) (B.disjoint_average_norm_dist_bounds U)))) = _ from funext key]
  rw [MeasureTheory.integral_sub (Mri_100.integrable_meet_step_sub _ _) (h_loc_17198.const_mul _),
    MeasureTheory.integral_const_mul, Mri_100.bilinear_form_centered (by rw [Fin_101.weight_integral_eq_double_sum]; exact Z.diagonal_eq_one_1), matrix_family_pairing_comm, Mri_100.step_pairing_eq_integral, (Z.residue_map_preserves_invariants y).1,
    Mri_100.residual_total_eq_val, ← Mri_100.projection_coloring_eq_integral y, Fin_101.val_eq_ratio_multiplier, Z.eventually_exists_bounded_ratio_multiplier_1]
  ring

theorem reduction_algebraic_independence (Z : GradedCoefficientSystem B ι R) (y : M.F) (U : M.Sub Unit) :
    B.exists_alg_closed_valuation_extension.b y (B.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent (Mri_100.algebraic_independent_of_adjoin_eq_top U)) = matrix_family_bilinear_form (Z.map_105 y).exists_maximal_ideal_of_valuation (Mri_100.algebraic_independent_of_adjoin_eq_top (Z.red U)).exists_maximal_ideal_of_valuation := by
  have h0 : B.exists_alg_closed_valuation_extension.compact_chart_density_gluing (B.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent (Mri_100.algebraic_independent_of_adjoin_eq_top U)) = 0 := (B.exists_alg_closed_valuation_extension.filtration_projection_properties (Mri_100.algebraic_independent_of_adjoin_eq_top U) 0).2.1
  have hf : Continuous fun y : M.F => B.exists_alg_closed_valuation_extension.b y (B.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent (Mri_100.algebraic_independent_of_adjoin_eq_top U)) := by
    have hL : LipschitzWith (Real.toNNReal (dist (B.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent (Mri_100.algebraic_independent_of_adjoin_eq_top U)) ProjectiveKobayashiChain.o))
        fun y : M.F => B.exists_alg_closed_valuation_extension.b y (B.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent (Mri_100.algebraic_independent_of_adjoin_eq_top U)) := by
      refine LipschitzWith.of_dist_le_mul fun y y' => ?_
      have h := (B.exists_alg_closed_valuation_extension.filtration_projection_properties y y').2.2.2.2 (B.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent (Mri_100.algebraic_independent_of_adjoin_eq_top U)) ProjectiveKobayashiChain.o h0 B.exists_alg_closed_valuation_extension.map_origin_eq_zero
      rw [B.exists_alg_closed_valuation_extension.base_value_eq_zero, B.exists_alg_closed_valuation_extension.base_value_eq_zero, sub_zero, sub_zero] at h
      rw [Real.dist_eq, Real.coe_toNNReal _ dist_nonneg, mul_comm]
      exact h.trans (mul_le_mul_of_nonneg_right (Mri_100.dist_normalize_le_of_zero (by rw [Fin_101.weight_integral_eq_double_sum]; exact B.pairing_singleton_eq_integral) _ _) dist_nonneg)
    exact hL.continuous
  have hg : Continuous fun y : M.F => matrix_family_bilinear_form (Z.map_105 y).exists_maximal_ideal_of_valuation (Mri_100.algebraic_independent_of_adjoin_eq_top (Z.red U)).exists_maximal_ideal_of_valuation := by
    have hr : LipschitzWith 1 fun y : M.F => (Z.map_105 y).exists_maximal_ideal_of_valuation :=
      LipschitzWith.of_dist_le_mul fun y y' => by
        rw [NNReal.coe_one, one_mul]
        exact (Mri_100.dist_normalize_le_of_zero (by rw [Fin_101.weight_integral_eq_double_sum]; exact Z.diagonal_eq_one_1) _ _).trans (Z.dist_residue_map_le_1 y y')
    exact continuous_bilinear_form_1.comp (hr.continuous.prodMk continuous_const)
  have nonvanishing_on_closed_ball_of_frequently : IsClosed {y : M.F | B.exists_alg_closed_valuation_extension.b y (B.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent (Mri_100.algebraic_independent_of_adjoin_eq_top U)) =
      matrix_family_bilinear_form (Z.map_105 y).exists_maximal_ideal_of_valuation (Mri_100.algebraic_independent_of_adjoin_eq_top (Z.red U)).exists_maximal_ideal_of_valuation} := isClosed_eq hf hg
  have hsub : {y : M.F | (Set.range y.step).Finite} ⊆ {y : M.F | B.exists_alg_closed_valuation_extension.b y (B.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent (Mri_100.algebraic_independent_of_adjoin_eq_top U)) =
      matrix_family_bilinear_form (Z.map_105 y).exists_maximal_ideal_of_valuation (Mri_100.algebraic_independent_of_adjoin_eq_top (Z.red U)).exists_maximal_ideal_of_valuation} := fun y hy => reduction_valuation_ideal Z hy U
  exact nonvanishing_on_closed_ball_of_frequently.closure_subset_iff.2 hsub (Mri_100.dense_finite_range_filtrations y)

end ExtendedRiemannHypothesis_1.EquivariantResidueModel
