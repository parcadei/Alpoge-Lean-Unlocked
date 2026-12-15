import P.ModelLiftingPrinciples_M74246
import P.PrimePowPos_M66878

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E.SubmoduleLimitModel w_arith.E.BlockNormalForm
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

private theorem locality_of_coordinate_composition {σ : Type} [Fintype σ] (Z : σ → augmented_index_sum) (int_109 : ∀ α, Loc (Z α))
    (f : (σ → ℤ) → ℤ) : Loc fun ω => f fun α => Z α ω :=
  (PrimeLocalAnalysis.Loc.wei_100 int_109).comp f

private theorem coordinate_fraction_congr {ι : Type} {dep : ι → ℕ} (z : ι → ℤ) (E : NormalizedWeightCoordinates dep → augmented_index_sum) (α : NormalizedWeightCoordinates dep) (ω : characteristic_locus) :
    G.exists_fraction_of_adjoin_eq dep z E α ω = G.exists_fraction_of_adjoin_eq dep z (fun α' => E α' ω) α := by
  rcases α with ⟨β, _ | _⟩ <;> rfl

private theorem normalized_coordinates_mem_adjoin {ι : Type} {dep : ι → ℕ} (z : ι → ℤ) (E : NormalizedWeightCoordinates dep → augmented_index_sum) :
    G.exists_fraction_of_adjoin_eq dep z E = fun α ω => G.exists_fraction_of_adjoin_eq dep z (fun α' => E α' ω) α :=
  funext fun α => funext fun ω => coordinate_fraction_congr z E α ω

private theorem permute_configuration_commutes {ι : Type} {dep : ι → ℕ} (g : configuration_permutation_subgroup) (z : ι → ℤ) (E : NormalizedWeightCoordinates dep → augmented_index_sum) :
    permute_configuration g (G.exists_fraction_of_adjoin_eq dep z E) = G.exists_fraction_of_adjoin_eq dep z (permute_configuration g E) := by
  funext α
  rcases α with ⟨β, _ | _⟩ <;> rfl

theorem number_field_norm_estimate : core_non_degeneracy := by
  intro logarithmic_bound_data _ h_arg_3926 h_arg_8894 h_arg_1266 A d n ι _ _ K dep τ hN hS R q m hG z hz
  obtain ⟨-, -, -, -, h_arg_6218, -, -, -, -, h_arg_14450, hComp, -, -, -, -, -, -, -, -, -, -, -, -, h_loc_15387, h_arg_12723,
    -, -, -, -, -⟩ := logarithmic_bound_data.var
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨⟨growth_coordinate_locus, h_arg_9809, h_loc_13903⟩, h_loc_7245, -⟩ := h_arg_1266 K dep τ hN hS R q m hG
  have special_linear := h_arg_3926 K dep τ hN hS
  have int_109 : ∀ α, Loc (R.Z α) := R.finite_index_condition_3.1
  have hπ := hN.analytic_component_size.1
  have h_loc_3615 : FilteredValuationUnit (fun β : FilteredNilpotentGenerators dep => (Sum.inr (β, false) : FiniteRelationWitnesses K dep)) (fun β => .inr (β, true)) :=
    ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩
  have h_loc_7044 : ∀ β : FilteredNilpotentGenerators dep, |((y (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) : ℤ) : ℝ)| * Real.exp (hom_100 K dep (.inr (β, true)) + K.prime_parameter_2) ≤
      Real.exp (hom_100 K dep (.inr (β, false))) := by
    intro β
    simp only [hom_100]
    calc |((y (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) : ℤ) : ℝ)| * Real.exp (K.prime_parameter_2 + K.prime_parameter_2)
        ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) * Real.exp (K.prime_parameter_2 + K.prime_parameter_2) :=
          mul_le_mul_of_nonneg_right (hy _) (Real.exp_pos _).le
      _ = Real.exp (K.J / (K.Q : ℝ) ^ 12 + 2 * K.prime_parameter_2) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp K.relation_scale := Real.exp_le_exp.2 hN.bounded_complexity_polynomial_locus.2.2.2.1
  obtain ⟨inv_mem_and_exists_lift, h_lt_1137⟩ := h_arg_8894 K hN (fun β : FilteredNilpotentGenerators dep => (Sum.inr (β, false) : FiniteRelationWitnesses K dep))
    (fun β => .inr (β, true)) (fun β => y (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) R.Z (hom_100 K dep) h_loc_3615 hS.card R.finite_index_condition_3 h_loc_7044
  have h_loc_648 : uniform_polynomial_criterion (permute_configuration inv_mem_and_exists_lift (R.Z ∘ Sum.inl)) (fun (x : prime_place_data K dep) (ω : characteristic_locus) => cont_diff_at_complex_linear_apply (relation_weight_transform K dep y) R.Z (.inl x) ω)
      (K.π / 4) := h_arg_6218 _ _ _ h_lt_1137 fun (x : prime_place_data K dep) v => v (.inl x)
  have h_loc_20764 : (fun (x : prime_place_data K dep) (ω : characteristic_locus) => cont_diff_at_complex_linear_apply (relation_weight_transform K dep y) R.Z (.inl x) ω) = R.Z ∘ Sum.inl := by
    funext x ω
    exact special_linear.map_inl_1 y _ x
  rw [h_loc_20764] at h_loc_648
  have h_loc_999 : dist (inv_mem_and_exists_lift • R.field_range_le_of_ratios_generate q m) (R.field_range_le_of_ratios_generate q m) ≤ m * (3 * K.eval_append_rename_right 60) :=
    h_loc_7245 inv_mem_and_exists_lift (le_trans h_loc_648 (by linarith))
  refine ⟨growth_coordinate_locus⁻¹ * inv_mem_and_exists_lift * growth_coordinate_locus, ?_, ?_⟩
  ·
    have hdist : dist ((growth_coordinate_locus⁻¹ * inv_mem_and_exists_lift * growth_coordinate_locus) • R.field_range_le_of_ratios_generate q m) (R.field_range_le_of_ratios_generate q m) ≤
        2 * dist (growth_coordinate_locus • R.field_range_le_of_ratios_generate q m) (R.field_range_le_of_ratios_generate q m) + dist (inv_mem_and_exists_lift • R.field_range_le_of_ratios_generate q m) (R.field_range_le_of_ratios_generate q m) := by
      calc dist ((growth_coordinate_locus⁻¹ * inv_mem_and_exists_lift * growth_coordinate_locus) • R.field_range_le_of_ratios_generate q m) (R.field_range_le_of_ratios_generate q m)
          = dist (inv_mem_and_exists_lift • growth_coordinate_locus • R.field_range_le_of_ratios_generate q m) (growth_coordinate_locus • R.field_range_le_of_ratios_generate q m) := by
            rw [mul_smul, mul_smul, ← _root_.dist_smul growth_coordinate_locus, smul_inv_smul]
        _ ≤ dist (inv_mem_and_exists_lift • growth_coordinate_locus • R.field_range_le_of_ratios_generate q m) (inv_mem_and_exists_lift • R.field_range_le_of_ratios_generate q m) + dist (inv_mem_and_exists_lift • R.field_range_le_of_ratios_generate q m) (R.field_range_le_of_ratios_generate q m) +
            dist (R.field_range_le_of_ratios_generate q m) (growth_coordinate_locus • R.field_range_le_of_ratios_generate q m) := dist_triangle4 _ _ _ _
        _ = 2 * dist (growth_coordinate_locus • R.field_range_le_of_ratios_generate q m) (R.field_range_le_of_ratios_generate q m) + dist (inv_mem_and_exists_lift • R.field_range_le_of_ratios_generate q m) (R.field_range_le_of_ratios_generate q m) := by
            rw [_root_.dist_smul, dist_comm (R.field_range_le_of_ratios_generate q m)]; ring
    have exh_100 : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have h_le_3717 : (m : ℝ) * Real.log ((q : ℕ) : ℝ) ≤ K.L := hG.hi.trans (by linarith [hN.bounded_complexity_polynomial_locus.1])
    have blo_104 := hN.scale_j_pos
    have h_loc_8636 : K.L * ((K.Q : ℝ) ^ 2 * K.lam) = K.eval_append_rename_right 11 * K.J := by
      have h1 : K.L * K.eval_append_rename_right 0 = K.eval_append_rename_right 13 * K.J := BlockMatrixModel.ScaleSeparationBounds_1.intertwine_shifted_evaluation 0
      have h2 : (K.Q : ℝ) ^ 2 * K.eval_append_rename_right 13 = K.eval_append_rename_right 11 := hN.scale_pow_mul_shift rfl
      rw [BlockMatrixModel.ScaleSeparationBounds_1.eval_zero_1] at h1
      calc K.L * ((K.Q : ℝ) ^ 2 * K.lam) = (K.Q : ℝ) ^ 2 * (K.L * K.lam) := by ring
        _ = K.eval_append_rename_right 11 * K.J := by rw [h1, ← mul_assoc, h2]
    have h_loc_19638 : K.L * K.eval_append_rename_right 60 = K.eval_append_rename_right 73 * K.J := BlockMatrixModel.ScaleSeparationBounds_1.intertwine_shifted_evaluation 60
    have h_le_1325 : K.eval_append_rename_right 73 ≤ K.eval_append_rename_right 11 := hN.weighted_valuation_bound (by norm_num)
    have h_loc_5274 : 100 * K.eval_append_rename_right 11 ≤ K.eval_append_rename_right 10 := hN.hundred_mul_later_le_earlier (by norm_num)
    have h_loc_21820 := hN.scale_function_pos 11
    have hB : 0 ≤ 4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.eval_append_rename_right 60 :=
      add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hN.re_quadratic_form_pos.le 2) hN.eventually_lambda_pos.le))
        (mul_nonneg (by norm_num) (hN.scale_function_pos 60).le)
    calc Real.log ((q : ℕ) : ℝ) * dist ((growth_coordinate_locus⁻¹ * inv_mem_and_exists_lift * growth_coordinate_locus) • R.field_range_le_of_ratios_generate q m) (R.field_range_le_of_ratios_generate q m)
        ≤ Real.log ((q : ℕ) : ℝ) * (2 * (m * (2 * (K.Q : ℝ) ^ 2 * K.lam)) + m * (3 * K.eval_append_rename_right 60)) :=
          mul_le_mul_of_nonneg_left (hdist.trans (by linarith)) exh_100
      _ = ((m : ℝ) * Real.log ((q : ℕ) : ℝ)) * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.eval_append_rename_right 60) := by ring
      _ ≤ K.L * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.eval_append_rename_right 60) := mul_le_mul_of_nonneg_right h_le_3717 hB
      _ = (4 * K.eval_append_rename_right 11 + 3 * K.eval_append_rename_right 73) * K.J := by
          linear_combination 4 * h_loc_8636 + 3 * h_loc_19638
      _ ≤ K.eval_append_rename_right 10 * K.J := mul_le_mul_of_nonneg_right (by linarith) blo_104.le
  ·
    have decode_assignment : uniform_polynomial_criterion (permute_configuration growth_coordinate_locus R.F)
        (fun α ω => transform_relation_coeffs K dep τ (((q : ℕ) : ℤ) ^ m) (fun α' => R.Z α' ω) (exists_valuation_adapted_coordinates K dep τ α)) (K.π / 4) :=
      h_arg_6218 _ _ _ h_arg_9809 fun α v => v (exists_valuation_adapted_coordinates K dep τ α)
    have h_loc_586 : ∀ α, Loc (permute_configuration growth_coordinate_locus R.F α) := fun α => (int_109 _).prime_power_lift_condition_reindex growth_coordinate_locus
    have h_loc_24832 : ∀ α, Loc ((fun α ω => transform_relation_coeffs K dep τ (((q : ℕ) : ℤ) ^ m) (fun α' => R.Z α' ω)
        (exists_valuation_adapted_coordinates K dep τ α) : NormalizedWeightCoordinates dep → augmented_index_sum) α) :=
      fun α => locality_of_coordinate_composition R.Z int_109 fun v => transform_relation_coeffs K dep τ (((q : ℕ) : ℤ) ^ m) v (exists_valuation_adapted_coordinates K dep τ α)
    have E2 := h_arg_14450 _ _ _ inv_mem_and_exists_lift h_loc_586 h_loc_24832 decode_assignment
    have finitary_prime_condition : uniform_polynomial_criterion (permute_configuration inv_mem_and_exists_lift (fun α ω => transform_relation_coeffs K dep τ (((q : ℕ) : ℤ) ^ m) (fun α' => R.Z α' ω) (exists_valuation_adapted_coordinates K dep τ α)))
        (fun α ω => transform_relation_coeffs K dep τ (((q : ℕ) : ℤ) ^ m) (relation_weight_transform K dep y fun α' => R.Z α' ω) (exists_valuation_adapted_coordinates K dep τ α))
        (K.π / 4) :=
      h_arg_6218 _ _ _ h_lt_1137 fun α v => transform_relation_coeffs K dep τ (((q : ℕ) : ℤ) ^ m) v (exists_valuation_adapted_coordinates K dep τ α)
    have integral_polynomial_hypothesis : (fun α (ω : characteristic_locus) => transform_relation_coeffs K dep τ (((q : ℕ) : ℤ) ^ m) (relation_weight_transform K dep y fun α' => R.Z α' ω)
          (exists_valuation_adapted_coordinates K dep τ α)) =
        G.exists_fraction_of_adjoin_eq dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * commute_or_bounded_common_multiple K τ l))
          (fun α ω => transform_relation_coeffs K dep τ (((q : ℕ) : ℤ) ^ m) (fun α' => R.Z α' ω) (exists_valuation_adapted_coordinates K dep τ α)) := by
      funext α ω
      rw [coordinate_fraction_congr]
      have h := congrFun (special_linear.lift_comp_coordinates (((q : ℕ) : ℤ) ^ m) y fun α' => R.Z α' ω) α
      simp only [Function.comp_apply] at h
      simp only [pow_mul]
      exact h
    rw [integral_polynomial_hypothesis] at finitary_prime_condition
    have E6 := h_arg_6218 _ _ _ (h_loc_15387 _ _ _ decode_assignment) fun α v => G.exists_fraction_of_adjoin_eq dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * commute_or_bounded_common_multiple K τ l)) v α
    rw [← normalized_coordinates_mem_adjoin, ← normalized_coordinates_mem_adjoin] at E6
    have T := h_arg_12723 _ _ _ _ _ (h_arg_12723 _ _ _ _ _ E2 finitary_prime_condition) E6
    have h_loc_6666 : ∀ α, Loc (permute_configuration inv_mem_and_exists_lift (permute_configuration growth_coordinate_locus R.F) α) := fun α => ((int_109 _).prime_power_lift_condition_reindex growth_coordinate_locus).prime_power_lift_condition_reindex inv_mem_and_exists_lift
    have h_loc_20345 : ∀ α, Loc (G.exists_fraction_of_adjoin_eq dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * commute_or_bounded_common_multiple K τ l)) (permute_configuration growth_coordinate_locus R.F) α) := by
      intro α
      rw [normalized_coordinates_mem_adjoin]
      exact locality_of_coordinate_composition (permute_configuration growth_coordinate_locus R.F) h_loc_586 fun v => G.exists_fraction_of_adjoin_eq dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * commute_or_bounded_common_multiple K τ l)) v α
    have E7 := h_arg_14450 _ _ _ growth_coordinate_locus⁻¹ h_loc_6666 h_loc_20345 T
    have hInv : permute_configuration growth_coordinate_locus⁻¹ (permute_configuration growth_coordinate_locus R.F) = R.F := by
      rw [← hComp, inv_mul_cancel]
      rfl
    have hH : permute_configuration (growth_coordinate_locus⁻¹ * inv_mem_and_exists_lift * growth_coordinate_locus) R.F = permute_configuration growth_coordinate_locus⁻¹ (permute_configuration inv_mem_and_exists_lift (permute_configuration growth_coordinate_locus R.F)) := by
      rw [hComp, hComp]
    rw [permute_configuration_commutes, hInv, ← hH] at E7
    exact le_trans E7 (by linarith)

end w_arith.E.RationalUltrascale
