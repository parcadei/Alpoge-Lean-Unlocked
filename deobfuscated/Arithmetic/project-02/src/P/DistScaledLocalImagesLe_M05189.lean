import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766
import P.ResidueMeasureTheorem_M77512

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm
open w_arith.E (augmented_index_sum CharZeroCoordinateData uniform_polynomial_criterion permute_configuration)
open w_arith.E.RationalUltrascale (cont_diff_at_complex_linear_apply)
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

namespace prime_family_finiteness_condition

variable {A : MaskedCoefficientBounds} {q : Nat.Primes}

theorem dist_scaled_local_images_le (m : ℕ) (y y' : A.M.F) :
    dist ((A.exi_101 q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • y)) ((A.exi_101 q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • y')) ≤ m * dist y y' := by
  refine ((A.exi_101 q).filtration_projection_properties _ _).1.trans ?_
  rw [Mri_100.filtration_value_smul, Mri_100.filtration_value_smul, MetricCone.dist_smul_smul, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (Mri_100.dist_normalize_le_of_zero (A.exi_101 q).pairing_singleton_eq_integral y y') (Nat.cast_nonneg m)

theorem dist_scaled_action_le (g : configuration_permutation_subgroup) (m : ℕ) (y : A.M.F) :
    dist (g • (A.exi_101 q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • y)) ((A.exi_101 q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • y)) ≤ m * dist (g • y) y := by
  have h : g • (A.exi_101 q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • y) = (A.exi_101 q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • (g • y)) :=
    (A.action_equivariant_and_weight_invariant q g ((m : ℝ≥0) • y) y ((A.exi_101 q).exists_fixed_tripotent_of_idempotent y)).1.symm.trans
      (congrArg (A.exi_101 q).exists_fixed_tripotent_of_idempotent (A.toNormalizedMeasureAction.permutation_smul g (m : ℝ≥0) y))
  rw [h]
  exact dist_scaled_local_images_le m (g • y) y

end prime_family_finiteness_condition

open prime_family_finiteness_condition in
theorem prime_field_core_property : core_reduction_condition_3 := by
  intro finite_family_eq finset_card_eq measure_independence_eq finite_type_eq real_identity finite_norm_bound_7 finset_spec_1 A n ι _ _ K dep τ hK hS R q m hG
  have h_loc_20273 := finite_family_eq K dep τ hK hS
  have h_loc_12706 := finset_card_eq K dep τ hK hS
  have hloc : ∀ α, Loc (R.Z α) := R.finite_index_condition_3.1
  have h_loc_15676 : ∀ α, K.prime_parameter_2 ≤ hom_100 K dep τ α := fun α => (h_loc_20273.size α).2
  have extended_function_family : K.S.Inv_100 R.Z ((10 : ℕ) * K.π) :=
    ((finite_type_eq K hK).2 R.Z (hom_100 K dep τ) R.finite_index_condition_3 h_loc_20273.card.1).1 h_loc_15676 10 (by norm_num)
  have hc : (1 : ℕ) + 1 ≤ K.Q ^ 59 := by
    have h := hK.mul_pow_le_geometric_moment (i := 0) (j := 59) (by norm_num)
    rw [pow_zero, mul_one] at h
    linarith
  have h_le_1898 : 1 ≤ K.eval_append_rename_right 60 := hK.one_le_eval_append_rename_right_of_le_sixty le_rfl
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨?_, ?_, ?_⟩
  ·
    have hL := finset_spec_1 K dep τ hK hS q R.Z ((A.exi_101 q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • R.yp)) (((q : ℕ) : ℤ) ^ m)
      (K.π / (K.Q : ℝ) ^ 20) (m * K.eval_append_rename_right 59) hloc (div_nonneg hK.analytic_component_size.1.le (hK.prime_pow_pos 20).le)
      (mul_nonneg hm (hK.scale_function_pos 59).le) hG.step
    have hB := (finite_norm_bound_7 R.Z ((A.exi_101 q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • R.yp)) hloc).2.2.2 _ _ _ (R.field_range_le_of_ratios_generate q m) hL
    have h5 := real_identity K hK R.Z (K.exists_complementary_rank_minor _) (exists_polynomial_circuit_coefficients K dep τ) (relation_witness_weight K dep τ) R.y₀ R.yp (K.eval_append_rename_right 60) (K.eval_append_rename_right 60)
      100 100 1 1 extended_function_family R.representation_data R.local_section_value_2.2 (by norm_num) (by norm_num) hc
    have hdist : dist R.yp R.y₀ ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.eval_append_rename_right 60 + K.eval_append_rename_right 60 + 1) := by
      rw [dist_comm]
      linarith [(abs_le.1 h5.1).2, h_loc_12706.level_seven_fiber_relations]
    have hd : dist ((A.exi_101 q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • R.yp)) (R.field_range_le_of_ratios_generate q m) ≤
        m * (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.eval_append_rename_right 60 + K.eval_append_rename_right 60 + 1)) :=
      (dist_scaled_local_images_le m R.yp R.y₀).trans (mul_le_mul_of_nonneg_left hdist hm)
    have e1 : (K.Q : ℝ) ^ 15 * (m * K.eval_append_rename_right 59) = m * K.eval_append_rename_right 44 := by
      rw [mul_left_comm, hK.scale_pow_mul_shift (a := 15) (i := 44) (j := 59) (by norm_num)]
    have h_le_3344 : 100 ≤ (K.Q : ℝ) ^ 2 := by
      have h := hK.mul_pow_le_of_mul_le (i := 0) (j := 2) (by norm_num)
      rwa [pow_zero, mul_one] at h
    have hunit : K.eval_append_rename_right 44 + 2 * (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.eval_append_rename_right 60 + K.eval_append_rename_right 60 + 1)) ≤
        2 * (K.Q : ℝ) ^ 2 * K.lam := by
      have h_le_3210 : K.eval_append_rename_right 44 ≤ K.lam :=
        (hK.weighted_valuation_bound (i := 0) (j := 44) (by norm_num)).trans_eq BlockMatrixModel.ScaleSeparationBounds_1.eval_zero_1
      have h_le_2297 : K.eval_append_rename_right 60 ≤ K.lam :=
        (hK.weighted_valuation_bound (i := 0) (j := 60) (by norm_num)).trans_eq BlockMatrixModel.ScaleSeparationBounds_1.eval_zero_1
      have hQl : 100 * K.lam ≤ (K.Q : ℝ) ^ 2 * K.lam := mul_le_mul_of_nonneg_right h_le_3344 hK.eventually_lambda_pos.le
      linarith [hK.eventually_one_le_scale_1]
    have hp : (K.Q : ℝ) ^ 15 * (K.π / (K.Q : ℝ) ^ 20) ≤ K.π / 4 := by
      rw [hK.pow_mul_div_pow K.π (a := 15) (i := 5) (j := 20) (by norm_num)]
      have h := hK.mul_pow_le_of_mul_le (i := 0) (j := 5) (by norm_num)
      rw [pow_zero, mul_one] at h
      exact div_le_div_of_nonneg_left hK.analytic_component_size.1.le (by norm_num) (by linarith)
    refine (finite_norm_bound_7 R.Z (R.field_range_le_of_ratios_generate q m) hloc).2.1 _ _ _ _ _ hB hp ?_
    rw [e1]
    have h_loc_24055 := mul_le_mul_of_nonneg_left hunit hm
    nlinarith [hd, h_loc_24055]
  ·
    intro g hoff
    have h_loc_23306 : CharZeroCoordinateData (R.Z ∘ Prod.map Sum.inl id) (K.image_kernel_factorizations (hom_100 K dep τ ∘ Sum.inl)) 0 :=
      w_arith.E.residue_measure_theorem.1 R.Z _ 0 R.finite_index_condition_3
        ⟨Prod.map Sum.inl id, Sum.inl_injective.prodMap Function.injective_id⟩
    have h_loc_8715 : K.S.Inv_100 (R.Z ∘ Prod.map Sum.inl id) ((10 : ℕ) * K.π) :=
      ((finite_type_eq K hK).2 _ (hom_100 K dep τ ∘ Sum.inl) h_loc_23306 h_loc_20273.card.2.1).1 (fun α => h_loc_15676 _) 10
        (by norm_num)
    have positive_matrix_family_data : weight_map_compatible id (K.exists_complementary_rank_minor (prime_place_data K dep)) (K.exists_complementary_rank_minor (prime_place_data K dep)) :=
      ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
    have h_loc_8203 : uniform_polynomial_criterion (permute_configuration g (R.Z ∘ Prod.map Sum.inl id)) (cont_diff_at_complex_linear_apply id (R.Z ∘ Prod.map Sum.inl id))
        ((1 : ℕ) * K.π) := by
      rw [Nat.cast_one, one_mul]
      exact hoff
    have h2 := (measure_independence_eq K hK (R.Z ∘ Prod.map Sum.inl id) (K.exists_complementary_rank_minor (prime_place_data K dep))).carry
      (R.Z ∘ Prod.map Sum.inl id) id (K.exists_complementary_rank_minor (prime_place_data K dep)) g (coordinate_local_weight K dep τ) R.y₀ (K.eval_append_rename_right 60) 99 1 1
      (fun α => hloc _) h_loc_8203 positive_matrix_family_data R.left_representation
    have h3 := real_identity K hK (R.Z ∘ Prod.map Sum.inl id) (K.exists_complementary_rank_minor (prime_place_data K dep)) (coordinate_local_weight K dep τ) (coordinate_local_weight K dep τ)
      (g • R.y₀) R.y₀ (K.eval_append_rename_right 60) (K.eval_append_rename_right 60) 99 100 1 1 h_loc_8715 h2 R.left_representation (by norm_num) (by norm_num) hc
    have hy : dist (g • R.y₀) R.y₀ ≤ 3 * K.eval_append_rename_right 60 := by
      linarith [(abs_le.1 h3.1).2, h3.2.2.2.2]
    exact (dist_scaled_action_le g m R.y₀).trans (mul_le_mul_of_nonneg_left hy hm)
  ·
    have h4 := real_identity K hK R.Z (K.exists_complementary_rank_minor _) (exists_polynomial_circuit_coefficients K dep τ) (exists_polynomial_circuit_coefficients K dep τ) R.y₀ R.y₀ (K.eval_append_rename_right 60) (K.eval_append_rename_right 60)
      100 100 1 1 extended_function_family R.representation_data R.representation_data (by norm_num) (by norm_num) hc
    have hN : 0 ≤ isi_100 R.y₀.exists_maximal_ideal_of_valuation := by
      have h := dist_nonneg (x := (A.exi_101 q).exists_fixed_tripotent_of_idempotent R.y₀) (y := ProjectiveKobayashiChain.o)
      rwa [Place_1.dist_basepoint_eq_filtration_value] at h
    have hlu : m * Real.log (q : ℕ) ≤ K.L := by linarith [hG.hi, hK.bounded_complexity_polynomial_locus.1]
    unfold prime_place_condition_1 finite_matrix_family_condition.field_range_le_of_ratios_generate
    rw [Place_1.dist_basepoint_eq_filtration_value, Mri_100.filtration_value_smul, gauss_valuation_smul, NNReal.coe_natCast]
    calc Real.log (q : ℕ) * (m * isi_100 R.y₀.exists_maximal_ideal_of_valuation) = (m * Real.log (q : ℕ)) * isi_100 R.y₀.exists_maximal_ideal_of_valuation := by ring
      _ ≤ K.L * isi_100 R.y₀.exists_maximal_ideal_of_valuation := mul_le_mul_of_nonneg_right hlu hN
      _ ≤ K.L * (g_of_lefschetz_and_symmetric_operators K.S (exists_polynomial_circuit_coefficients K dep τ) 0 + K.eval_append_rename_right 60) :=
          mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 h4.2.2.1).2]) hK.length_pos_1.le
      _ = K.L * g_of_lefschetz_and_symmetric_operators K.S (exists_polynomial_circuit_coefficients K dep τ) 0 + K.eval_append_rename_right 73 * K.J := by rw [mul_add, BlockMatrixModel.ScaleSeparationBounds_1.intertwine_shifted_evaluation]
      _ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J := by
          have h_le_1325 : K.eval_append_rename_right 73 ≤ K.lam :=
            (hK.weighted_valuation_bound (i := 0) (j := 73) (by norm_num)).trans_eq BlockMatrixModel.ScaleSeparationBounds_1.eval_zero_1
          have h_loc_9582 := hK.mul_pow_le_of_mul_le (i := 0) (j := 8) (by norm_num)
          rw [pow_zero, mul_one] at h_loc_9582
          have h_le_2706 : K.eval_append_rename_right 73 * K.J ≤ (K.Q : ℝ) ^ 8 * K.lam / 2 * K.J :=
            mul_le_mul_of_nonneg_right (by nlinarith [hK.eventually_lambda_pos]) hK.scale_j_pos.le
          linarith [h_loc_12706.all]

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
