module
public import P.ExistsPolynomialLiftWithSupport_M87576
public import P.JointUniformizationOfIndices_M00549
public import P.ArithmeticIndicesPowerSeriesCondition_M46143
public import P.ConjugateSequenceErrorLe_M50052
public import P.EncodingBoundOfUniformSequence_M49876
public import P.JointUniformizationModulusBound_M61650
public import P.ExistsAffineErrorExponent_M28371
public import P.DifferentBoundLeScale_M81243
public import P.SizeSumLeSumSize_M22994
public import P.DistFixedTripotentLe_M14136
public import P.DistNormalizeLeOfZero_M88122

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GlobalFieldMeasures
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem polynomial_lift_measure_lower_bound (hH : Quantitative_1.galois_field_measure_condition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ F : E.ArithmeticMeasureIndices, (F.M : ℝ) ≤ E.Z ^ κ → ∀ j : Fin F.M,
      E.S.b (evaluate_weight_sequence F (exists_polynomial_lift_with_support F j)) (E.field_to_space (residue_relative_derivation F (exists_polynomial_lift_with_support F j))) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.Y (F.exp_ad_of_small_fixed_vector j) := by
  intro κ k
  obtain ⟨cF, hF⟩ := ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.LocalMeasure_1.encoding_size_bounds (L := L)
  obtain ⟨bounded_projection_weight, hW⟩ := ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.LocalMeasure_1.conjugate_sequence_error_le (L := L)
  obtain ⟨cN, hN⟩ := ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldIntegration_1.WittRootBounds.different_bound_le_scale (L := L)
  obtain ⟨block_matrix_complexity_bound, h_loc_18923⟩ := ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.LocalMeasures.GaloisPrimeMeasure.exists_affine_error_exponent (L := L) (k + κ + 7)
  refine ⟨max (max (max cF bounded_projection_weight) (max cN block_matrix_complexity_bound)) 1, ?_⟩
  intro E hE F hM j
  obtain ⟨h_loc_20614, h_arg_957, h_loc_21308, pairing_sub_left, hfc⟩ := hF E (hE.mono (by omega)) F
  have h_loc_1740 := hW E (hE.mono (by omega)) F j
  have hε := h_loc_18923 E (hE.mono (by omega))
  have hc1 : 1 ≤ E.nat_matrix_to_real := le_trans (by omega) hE.1
  have h_loc_17142 : SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B F.m F.y := ⟨h_loc_20614.1, h_loc_20614.2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, h_loc_20614.2.2.2.1⟩
  have h_loc_6956 : SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B F.m F.exists_rational_intertwiner_of_weight_vanishing := ⟨h_loc_21308.1, h_loc_21308.2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, h_loc_21308.2.2.2.1⟩
  have residue_approximation_of_discrete_norm : SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B F.m F.s := ⟨pairing_sub_left.1, pairing_sub_left.2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, pairing_sub_left.2.2.2.1⟩
  have hUX : siegel_uniformization_1 F.X := siegel_uniformization_fst_of_prod_1 (E' := fun ω k => F.sequence_index_bound k ω) F.eventually_norm_sub_fderiv_le_second_variable
  have h_loc_8602 : siegel_uniformization_1 (fun ω k => F.sequence_index_bound k ω) := uniformization_right (E := F.X) (E' := fun ω k => F.sequence_index_bound k ω) F.eventually_norm_sub_fderiv_le_second_variable
  have h_loc_21130 : ∀ i : Fin F.M, siegel_uniformization_1 (F.sequence_index_bound i) := by
    intro i
    have hs : Function.Surjective (Pi.evalAddMonoidHom (fun _ : Fin F.M => mem_of_coordinate_extension E.w.D F.q₁) i) :=
      fun y => ⟨fun _ => y, rfl⟩
    exact siegel_uniformization_1.comp h_loc_8602 (prime_condition_of_surjective _ hs)
  have h_loc_10274 : siegel_uniformization_1 (exi_114 F.X (F.sequence_index_bound j)) := by
    have hs : Function.Surjective ((AddMonoidHom.fst (mem_of_coordinate_extension E.w.D F.q) (Fin F.M → mem_of_coordinate_extension E.w.D F.q₁)).prod
        ((Pi.evalAddMonoidHom (fun _ : Fin F.M => mem_of_coordinate_extension E.w.D F.q₁) j).comp (AddMonoidHom.snd _ _))) :=
      fun y => ⟨(y.1, fun _ => y.2), rfl⟩
    exact siegel_uniformization_1.comp F.eventually_norm_sub_fderiv_le_second_variable (prime_condition_of_surjective _ hs)
  have h_loc_24704 : siegel_uniformization_1 (exists_polynomial_lift_with_support F j) := siegel_uniformization_fst_of_prod_1 (E' := fun ω k => F.sequence_index_bound k ω) (joint_uniformization_of_indices F j)
  have h_loc_6129 := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.joint_uniformization_modulus_bound E.ℛ (a := F.y) (a' := F.y) hc1 h_loc_17142 h_loc_17142 (fun _ _ _ => le_rfl)
    h_loc_20614.2.2.2.2 h_arg_957.2.2.2.2 h_loc_20614.2.2.2.2 h_loc_10274 h_loc_24704 1 (Or.inl rfl) h_loc_1740
  have h_loc_3539 := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.joint_uniformization_modulus_bound E.ℛ (a := F.exists_rational_intertwiner_of_weight_vanishing) (a' := F.s) hc1 h_loc_6956 residue_approximation_of_discrete_norm
    (ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.LocalMeasure_1.intertwiner_weight_le F)
    h_loc_21308.2.2.2.2 pairing_sub_left.2.2.2.2 h_loc_21308.2.2.2.2 h_loc_10274 h_loc_24704 1 (Or.inl rfl) h_loc_1740
  have card_root_scale := ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.LocalMeasure_1.encoding_bound_of_uniform_sequence F h_loc_20614 h_arg_957 F.X F.eventually_norm_sub_fderiv_le_second_variable j
  have h_loc_20852 := ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.LocalMeasure_1.encoding_bound_of_uniform_sequence F h_loc_20614 h_arg_957 (exists_polynomial_lift_with_support F j) (joint_uniformization_of_indices F j) j
  have h_loc_4849 := ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.LocalMeasure_1.encoding_bound_of_uniform_sequence F h_loc_21308 pairing_sub_left F.X F.eventually_norm_sub_fderiv_le_second_variable j
  have h_loc_24039 := ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.LocalMeasure_1.encoding_bound_of_uniform_sequence F h_loc_21308 pairing_sub_left (exists_polynomial_lift_with_support F j) (joint_uniformization_of_indices F j) j
  set ε := E.sc.e * E.sc.T ^ 2 with h_arg_3884
  have lift_radius : dist (evaluate_weight_sequence F (exists_polynomial_lift_with_support F j)) F.Y ≤ ε := by
    show dist (E.ℛ.pow_100 F.y F.q (exists_polynomial_lift_with_support F j) ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ (fun k => E.ℛ.pow_100 F.y F.q₁ (F.sequence_index_bound k)))
      (E.ℛ.pow_100 F.y F.q F.X ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ (fun k => E.ℛ.pow_100 F.y F.q₁ (F.sequence_index_bound k))) ≤ ε
    rw [h_loc_20852, card_root_scale]
    refine (dist_translate_scaled_sum _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact h_loc_6129
  set u' := residue_relative_derivation F (exists_polynomial_lift_with_support F j) with hu'
  set u := F.p ⊞₂ F.arithmetic_analytic_parametrization_base_change j with hu
  have bounded_bilinear_relation_complexity : dist u' u ≤ ε := by
    show dist ((E.ℛ.pow_100 F.exists_rational_intertwiner_of_weight_vanishing F.q (exists_polynomial_lift_with_support F j) ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ (fun k => E.ℛ.pow_100 F.s F.q₁ (F.sequence_index_bound k))) ⊞₂
        E.ℛ.pow_100 F.c F.q (exists_polynomial_lift_with_support F j))
      ((E.ℛ.pow_100 F.exists_rational_intertwiner_of_weight_vanishing F.q F.X ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ (fun k => E.ℛ.pow_100 F.s F.q₁ (F.sequence_index_bound k))) ⊞₂
        E.ℛ.pow_100 F.c F.q (exists_polynomial_lift_with_support F j)) ≤ ε
    refine (dist_translate_scaled_sum _ _ _ _).trans ?_
    rw [dist_self, add_zero, h_loc_24039, h_loc_4849]
    refine (dist_translate_scaled_sum _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact h_loc_3539
  have nb : ∀ x y : E.w.W.M.F, isi_100 (x ⊞₂ y) ≤ isi_100 x + isi_100 y := by
    intro x y
    show dist (x ⊞₂ y) 0 ≤ dist x 0 + dist y 0
    calc dist (x ⊞₂ y) 0 = dist (x ⊞₂ y) (0 ⊞₂ 0) := by rw [zero_box_add_1]
      _ ≤ dist x 0 + dist y 0 := dist_translate_scaled_sum _ _ _ _
  have h_loc_13491 : E.AffineRelationSystem cN := hE.mono (by omega)
  have nonarchimedean_sum_le_of_forall_le : ∀ (a : galois_weight_type L), E.EncodingSizeBounds F.m a F.q₁ →
      isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ fun i => E.ℛ.pow_100 a F.q₁ (F.sequence_index_bound i)) ≤ F.M * E.Z ^ 2 := by
    intro a ha
    refine (ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.LocalFieldMeasure_1.size_sum_le_sum_size _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => hN E h_loc_13491 F.m F.q₁ a (F.sequence_index_bound i) ha (h_loc_21130 i)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  set N : ℝ := ((F.M : ℝ) + 2) * E.Z ^ 2 with h_loc_22791
  have hZ2 : 0 ≤ E.Z ^ 2 := sq_nonneg _
  have log_growth_bound_1 : isi_100 F.Y ≤ N := by
    refine (nb _ _).trans ?_
    have h1 := hN E h_loc_13491 F.m F.q F.y F.X h_loc_20614 hUX
    have h2 : isi_100 F.distinguished_filtration ≤ F.M * E.Z ^ 2 := nonarchimedean_sum_le_of_forall_le F.y h_arg_957
    show isi_100 (E.ℛ.pow_100 F.y F.q F.X) + isi_100 F.distinguished_filtration ≤ N
    rw [h_loc_22791]
    nlinarith
  have number_field_pair_height : isi_100 u' ≤ N := by
    refine (nb _ _).trans ?_
    have h1 := hN E h_loc_13491 F.m F.q F.exists_rational_intertwiner_of_weight_vanishing (exists_polynomial_lift_with_support F j) h_loc_21308 h_loc_24704
    have h2 := nonarchimedean_sum_le_of_forall_le F.s pairing_sub_left
    have h3 := hN E h_loc_13491 F.m F.q F.c (exists_polynomial_lift_with_support F j) hfc h_loc_24704
    have h4 := nb (E.ℛ.pow_100 F.exists_rational_intertwiner_of_weight_vanishing F.q (exists_polynomial_lift_with_support F j)) (distinguished_measure_vector F)
    show isi_100 (E.ℛ.pow_100 F.exists_rational_intertwiner_of_weight_vanishing F.q (exists_polynomial_lift_with_support F j) ⊞₂ distinguished_measure_vector F) + isi_100 (E.ℛ.pow_100 F.c F.q (exists_polynomial_lift_with_support F j)) ≤ N
    have h2' : isi_100 (distinguished_measure_vector F) ≤ F.M * E.Z ^ 2 := h2
    rw [h_loc_22791]
    nlinarith
  have form_nonneg_of_mem : E.S.exists_alg_closed_valuation_extension.compact_chart_density_gluing (E.field_to_space u') = 0 := com_125.Field.Quantitative_1.GaloisNumberField.chart_density_eq_zero E.S.exists_alg_closed_valuation_extension _
  have h_loc_4055 : E.S.exists_alg_closed_valuation_extension.compact_chart_density_gluing (E.field_to_space u) = 0 := com_125.Field.Quantitative_1.GaloisNumberField.chart_density_eq_zero E.S.exists_alg_closed_valuation_extension _
  have hL := E.S.exists_alg_closed_valuation_extension.boundary_difference_distance_bound (evaluate_weight_sequence F (exists_polynomial_lift_with_support F j)) F.Y form_nonneg_of_mem
  have hR := E.S.exists_alg_closed_valuation_extension.lipschitz_difference_bound F.Y form_nonneg_of_mem h_loc_4055
  have h_le_1971 : dist (E.field_to_space u') ProjectiveKobayashiChain.o ≤ E.A * N := by
    refine le_trans (le_of_eq (E.S.exists_alg_closed_valuation_extension.dist_basepoint_eq_filtration_value _)) ?_
    refine (Mri_100.size_le_of_bounded_filtration E.S.exists_alg_closed_valuation_extension.pairing_singleton_eq_integral _).trans ?_
    rw [gauss_valuation_smul]
    exact mul_le_mul_of_nonneg_left number_field_pair_height (NNReal.coe_nonneg _)
  have hdn : dist (E.field_to_space u') (E.field_to_space u) ≤ E.A * ε := by
    refine (com_125.Field.Quantitative_1.GaloisNumberField.dist_fixed_tripotent_le E.S.exists_alg_closed_valuation_extension _ _).trans ?_
    rw [MetricCone.dist_smul_smul_1]
    exact mul_le_mul_of_nonneg_left bounded_bilinear_relation_complexity (NNReal.coe_nonneg _)
  have hε0 : 0 ≤ ε := le_trans dist_nonneg lift_radius
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have h_diff : (0 : ℝ) < E.Z := by linarith
  have h_ne_zero_1056 : 0 < E.g.β := by
    obtain ⟨⟨_, hW'⟩, _⟩ := E.log_terms_le_fractional_powers
    obtain ⟨_, _, h_loc_22088, _, _⟩ := hW'
    have pol_110 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_thirtieth_power
    linarith [(one_le_pow₀ pol_110 : (1 : ℝ) ≤ E.sc.T ^ E.nat_matrix_to_real), h_loc_22088]
  have hA : (E.A : ℝ) ≤ E.g.β * E.Z := by
    show ((E.g.β * E.Z).toNNReal : ℝ) ≤ _
    rw [Real.coe_toNNReal _ (by positivity)]
  have h_ne_zero_861 : (0 : ℝ) ≤ E.A := NNReal.coe_nonneg _
  have lie_103 : 0 ≤ N := by positivity
  have hM1 : (1 : ℝ) ≤ F.M := by exact_mod_cast F.one_le_cast_add_one
  have size_le_theta_pow : N ≤ 3 * E.Z ^ κ * E.Z ^ 2 := by
    rw [h_loc_22791]
    nlinarith
  have h_loc_478 : (12 : ℝ) ≤ E.Z ^ 4 := by
    have : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) this 4]
  have hfin : 4 * E.A * N * ε ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    calc 4 * E.A * N * ε ≤ 4 * (E.g.β * E.Z) * (3 * E.Z ^ κ * E.Z ^ 2) * (E.Z ^ (k + κ + 7))⁻¹ := by
          gcongr
      _ = 12 * E.g.β * (E.Z ^ k * E.Z ^ 4)⁻¹ := by
          field_simp
          ring
      _ ≤ E.g.β * (E.Z ^ k)⁻¹ := by
          have h4 : 12 * (E.Z ^ 4)⁻¹ ≤ 1 := by
            rw [← div_eq_mul_inv, div_le_one (by positivity)]
            exact h_loc_478
          rw [mul_inv]
          calc 12 * E.g.β * ((E.Z ^ k)⁻¹ * (E.Z ^ 4)⁻¹) = E.g.β * (E.Z ^ k)⁻¹ * (12 * (E.Z ^ 4)⁻¹) := by ring
            _ ≤ E.g.β * (E.Z ^ k)⁻¹ * 1 :=
                mul_le_mul_of_nonneg_left h4 (mul_nonneg h_ne_zero_1056.le (by positivity))
            _ = E.g.β * (E.Z ^ k)⁻¹ := by ring
  have key : E.S.b (evaluate_weight_sequence F (exists_polynomial_lift_with_support F j)) (E.field_to_space u') - E.S.b F.Y (E.field_to_space u) ≤ 4 * E.A * N * ε := by
    have e1 : E.S.b (evaluate_weight_sequence F (exists_polynomial_lift_with_support F j)) (E.field_to_space u') - E.S.b F.Y (E.field_to_space u') ≤
        2 * dist (evaluate_weight_sequence F (exists_polynomial_lift_with_support F j)) F.Y * dist (E.field_to_space u') ProjectiveKobayashiChain.o := (abs_le.mp hL).2
    have e2 : E.S.b F.Y (E.field_to_space u') - E.S.b F.Y (E.field_to_space u) ≤
        2 * isi_100 F.Y * dist (E.field_to_space u') (E.field_to_space u) := (abs_le.mp hR).2
    have t1 : 2 * dist (evaluate_weight_sequence F (exists_polynomial_lift_with_support F j)) F.Y * dist (E.field_to_space u') ProjectiveKobayashiChain.o ≤ 2 * ε * (E.A * N) := by
      gcongr
    have t2 : 2 * isi_100 F.Y * dist (E.field_to_space u') (E.field_to_space u) ≤ 2 * N * (E.A * ε) := by
      gcongr
    nlinarith
  show E.S.b (evaluate_weight_sequence F (exists_polynomial_lift_with_support F j)) (E.field_to_space u') - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.Y (E.field_to_space u)
  linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GlobalFieldMeasures

end
