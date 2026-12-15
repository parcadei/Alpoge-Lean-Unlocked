import P.AddLeSubThetaSq_M98376
import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766
import P.ResidueMeasureTheorem_M77512

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm
open w_arith.E (augmented_index_sum CharZeroCoordinateData uniform_polynomial_criterion permute_configuration)
open w_arith.E.RationalUltrascale (cont_diff_at_complex_linear_apply FilteredValuationUnit)
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

private theorem locality_of_coordinate_composition {σ : Type} [Finite σ] (Z : σ → augmented_index_sum) (int_109 : ∀ α, Loc (Z α))
    (f : (σ → ℤ) → ℤ) : Loc fun ω => f fun α => Z α ω :=
  (PrimeLocalAnalysis.Loc.wei_100 int_109).comp f

private theorem linear_apply_permute_configuration {σ τ : Type} (g : configuration_permutation_subgroup) (φ : (σ → ℤ) → τ → ℤ) (Z : σ → augmented_index_sum) :
    permute_configuration g (cont_diff_at_complex_linear_apply φ Z) = cont_diff_at_complex_linear_apply φ (permute_configuration g Z) :=
  rfl

theorem number_field_norm_estimate : core_non_degeneracy := by
  intro h_loc_20273 h_arg_3926 h_loc_11661 h_arg_1266 A n ι _ _ K dep τ hN hS R q m hG z hz
  obtain ⟨-, -, -, -, h_arg_6218, -, -, -, -, h_arg_14450, hComp, -, -, -, -, -, -, -, -, -, -, -, -, h_loc_15387,
    h_arg_12723, -, -, -, -, -⟩ := w_arith.E.residue_measure_theorem
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨⟨growth_coordinate_locus, h_arg_9809, h_loc_13903⟩, h_loc_7245, -⟩ := h_arg_1266 K dep τ hN hS R q m hG
  have h_loc_8440 := h_loc_20273 K dep τ hN hS
  have special_linear := h_arg_3926 K dep τ hN hS
  have int_109 : ∀ α, Loc (R.Z α) := R.finite_index_condition_3.1
  have hπ := hN.analytic_component_size.1
  have h_loc_3615 : FilteredValuationUnit (fun β : FilteredNilpotentGenerators dep => (Sum.inr (β, false) : FiniteRelationWitnesses K dep)) (fun β => .inr (β, true)) :=
    ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩
  have side : ∀ l I, I ≠ ∅ → y l I = 0 := fun l I hI => by simpa [hI] using hy l I
  have h_loc_7044 : ∀ (β : FilteredNilpotentGenerators dep) (I : K.C), |((y (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) I : ℤ) : ℝ)| *
      Real.exp (hom_100 K dep τ (.inr (β, true)) + K.prime_parameter_2) ≤ Real.exp (hom_100 K dep τ (.inr (β, false)) - K.exists_common_exceptional_integer I) := by
    intro β I
    by_cases hI : I = ∅
    · subst hI
      refine (mul_le_mul_of_nonneg_right (((hy _ _).trans_eq (if_pos rfl)).trans
        (Real.exp_le_exp.2 (hN.add_le_sub_theta_sq _ _))) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by simp only [hom_100]; linarith [hN.bounded_complexity_polynomial_locus.1, hN.bounded_complexity_polynomial_locus.2.2.2.1])
    · simpa [side _ I hI] using (Real.exp_pos _).le
  have h_loc_13835 : (fun l I => y l I * (((q : ℕ) : ℤ) ^ m) ^ top K τ l) = fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * commute_or_bounded_common_multiple K τ l) := by
    funext l I
    by_cases h : top K τ l = commute_or_bounded_common_multiple K τ l
    · rw [h, pow_mul]
    · have h₀ : y l ∅ = 0 := hN.int_eq_zero_of_exp_bound (c := 1) (I := ∅) (prime_power_window_of_ne hN h_loc_8440 hG h) (by norm_num)
        (((hy l ∅).trans_eq (if_pos rfl)).trans ((le_mul_of_one_le_left (Real.exp_pos _).le
          (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)))).trans_eq (one_mul _).symm))
      rw [show y l I = 0 from if hI : I = ∅ then hI ▸ h₀ else side l I hI, zero_mul, zero_mul]
  obtain ⟨inv_mem_and_exists_lift, h_lt_1137⟩ := ((h_loc_11661 K hN).2 R.Z (hom_100 K dep τ) R.finite_index_condition_3 h_loc_8440.card.1).2.2
    (fun β : FilteredNilpotentGenerators dep => (Sum.inr (β, false) : FiniteRelationWitnesses K dep)) (fun β => .inr (β, true))
    (fun β => y (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) h_loc_3615 (fun _ => le_rfl) h_loc_7044
  have hW : uniform_polynomial_criterion (permute_configuration inv_mem_and_exists_lift R.Z) (cont_diff_at_complex_linear_apply (relation_weight_transform K dep y) R.Z) (K.π / 4) := h_lt_1137
  have h_loc_648 : uniform_polynomial_criterion (permute_configuration inv_mem_and_exists_lift (R.Z ∘ Prod.map Sum.inl id))
      (fun (x : prime_place_data K dep × K.C) (ω : characteristic_locus) => cont_diff_at_complex_linear_apply (relation_weight_transform K dep y) R.Z (.inl x.1, x.2) ω) (K.π / 4) :=
    h_arg_6218 _ _ _ hW fun (x : prime_place_data K dep × K.C) v => v (.inl x.1, x.2)
  have h_loc_20764 : (fun (x : prime_place_data K dep × K.C) (ω : characteristic_locus) => cont_diff_at_complex_linear_apply (relation_weight_transform K dep y) R.Z (.inl x.1, x.2) ω) =
      R.Z ∘ Prod.map Sum.inl id := by
    funext x ω
    exact special_linear.map_inl_1 y _ x.1 x.2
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
      _ = ((m : ℝ) * Real.log ((q : ℕ) : ℝ)) * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.eval_append_rename_right 60) := by
          ring
      _ ≤ K.L * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.eval_append_rename_right 60) := mul_le_mul_of_nonneg_right h_le_3717 hB
      _ = (4 * K.eval_append_rename_right 11 + 3 * K.eval_append_rename_right 73) * K.J := by
          linear_combination 4 * h_loc_8636 + 3 * h_loc_19638
      _ ≤ K.eval_append_rename_right 10 * K.J := mul_le_mul_of_nonneg_right (by linarith) blo_104.le
  ·
    have decode_assignment : uniform_polynomial_criterion (permute_configuration growth_coordinate_locus R.F) (fun (x : NormalizedWeightCoordinates dep × K.C) (ω : characteristic_locus) =>
        lift_exponent_transform (transform_relation_coeffs K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (exists_valuation_adapted_coordinates K dep τ x.1, x.2))
        (K.π / 4) :=
      h_arg_6218 _ _ _ h_arg_9809 fun (x : NormalizedWeightCoordinates dep × K.C) v => v (exists_valuation_adapted_coordinates K dep τ x.1, x.2)
    have h_loc_586 : ∀ x, Loc (permute_configuration growth_coordinate_locus R.F x) := fun x => (int_109 _).prime_power_lift_condition_reindex growth_coordinate_locus
    have h_loc_24832 : ∀ x : NormalizedWeightCoordinates dep × K.C, Loc (fun ω : characteristic_locus =>
        lift_exponent_transform (transform_relation_coeffs K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (exists_valuation_adapted_coordinates K dep τ x.1, x.2)) :=
      fun x => locality_of_coordinate_composition R.Z int_109 fun v =>
        lift_exponent_transform (transform_relation_coeffs K dep τ (((q : ℕ) : ℤ) ^ m)) v (exists_valuation_adapted_coordinates K dep τ x.1, x.2)
    have E2 := h_arg_14450 _ _ _ inv_mem_and_exists_lift h_loc_586 h_loc_24832 decode_assignment
    have finitary_prime_condition : uniform_polynomial_criterion (permute_configuration inv_mem_and_exists_lift (fun (x : NormalizedWeightCoordinates dep × K.C) (ω : characteristic_locus) =>
          lift_exponent_transform (transform_relation_coeffs K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (exists_valuation_adapted_coordinates K dep τ x.1, x.2)))
        (fun (x : NormalizedWeightCoordinates dep × K.C) (ω : characteristic_locus) =>
          lift_exponent_transform (transform_relation_coeffs K dep τ (((q : ℕ) : ℤ) ^ m)) (relation_weight_transform K dep y fun α => R.Z α ω)
            (exists_valuation_adapted_coordinates K dep τ x.1, x.2)) (K.π / 4) :=
      h_arg_6218 _ _ _ hW fun (x : NormalizedWeightCoordinates dep × K.C) v =>
        lift_exponent_transform (transform_relation_coeffs K dep τ (((q : ℕ) : ℤ) ^ m)) v (exists_valuation_adapted_coordinates K dep τ x.1, x.2)
    have integral_polynomial_hypothesis : (fun (x : NormalizedWeightCoordinates dep × K.C) (ω : characteristic_locus) =>
          lift_exponent_transform (transform_relation_coeffs K dep τ (((q : ℕ) : ℤ) ^ m)) (relation_weight_transform K dep y fun α => R.Z α ω)
            (exists_valuation_adapted_coordinates K dep τ x.1, x.2)) =
        cont_diff_at_complex_linear_apply (weight_coordinate_operator K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * commute_or_bounded_common_multiple K τ l))
          (fun (x : NormalizedWeightCoordinates dep × K.C) (ω : characteristic_locus) =>
            lift_exponent_transform (transform_relation_coeffs K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (exists_valuation_adapted_coordinates K dep τ x.1, x.2)) := by
      funext x ω
      exact h_loc_13835 ▸ congrFun (special_linear.lift_comp_coordinates (((q : ℕ) : ℤ) ^ m) y (fun α => R.Z α ω) side) x
    rw [integral_polynomial_hypothesis] at finitary_prime_condition
    have E6 := h_arg_6218 _ _ _ (h_loc_15387 _ _ _ decode_assignment) fun (x : NormalizedWeightCoordinates dep × K.C) v =>
      weight_coordinate_operator K dep (fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * commute_or_bounded_common_multiple K τ l)) v x
    have T : uniform_polynomial_criterion (permute_configuration inv_mem_and_exists_lift (permute_configuration growth_coordinate_locus R.F))
        (cont_diff_at_complex_linear_apply (weight_coordinate_operator K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * commute_or_bounded_common_multiple K τ l)) (permute_configuration growth_coordinate_locus R.F))
        (K.π / 4 + K.π / 4 + K.π / 4) :=
      h_arg_12723 _ _ _ _ _ (h_arg_12723 _ _ _ _ _ E2 finitary_prime_condition) E6
    have h_loc_6666 : ∀ x, Loc (permute_configuration inv_mem_and_exists_lift (permute_configuration growth_coordinate_locus R.F) x) := fun x => ((int_109 _).prime_power_lift_condition_reindex growth_coordinate_locus).prime_power_lift_condition_reindex inv_mem_and_exists_lift
    have h_loc_20345 : ∀ x, Loc (cont_diff_at_complex_linear_apply (weight_coordinate_operator K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * commute_or_bounded_common_multiple K τ l))
        (permute_configuration growth_coordinate_locus R.F) x) := fun x =>
      locality_of_coordinate_composition (permute_configuration growth_coordinate_locus R.F) h_loc_586 fun v =>
        weight_coordinate_operator K dep (fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * commute_or_bounded_common_multiple K τ l)) v x
    have E7 := h_arg_14450 _ _ _ growth_coordinate_locus⁻¹ h_loc_6666 h_loc_20345 T
    have hInv : permute_configuration growth_coordinate_locus⁻¹ (permute_configuration growth_coordinate_locus R.F) = R.F := by
      rw [← hComp, inv_mul_cancel]
      rfl
    have hH : permute_configuration (growth_coordinate_locus⁻¹ * inv_mem_and_exists_lift * growth_coordinate_locus) R.F = permute_configuration growth_coordinate_locus⁻¹ (permute_configuration inv_mem_and_exists_lift (permute_configuration growth_coordinate_locus R.F)) := by
      rw [hComp, hComp]
    rw [linear_apply_permute_configuration, hInv, ← hH] at E7
    exact le_trans E7 (by linarith)

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
