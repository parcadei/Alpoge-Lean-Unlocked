module
public import P.ExistsBoundedProjectiveScaling_M61405
public import P.PairedIntegralsEqDiagonal_M44762
public import P.NumberFieldCoordinateConditions_M14197
public import P.FgAdjoinAndIsTranscendenceBasis_M82163
public import P.FgAdjoinAndIsTranscendenceBasis_M87297

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.PrimeIntegrals_1
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 PrimeMeasureWeights Cone PrimeSum

def rescale_weights (t : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => if i < n then t.toNNReal * (om i μ + 1) else 0

def shift_profile_2 (t : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := fun i μ => t.toNNReal * om i μ

def extend_witt_coordinate_lift (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 := fun i μ => if i < n then om i μ + 1 else 0

def theta_conjugation_inverse_matrix (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => if i < n then subring_mem_of_generators t lam e om n i μ else 0

def lie_representation_of_adjoint_generation (t : ℝ) : ℝ → ℝ≥0 := fun μ => (min μ t).toNNReal

def nonnegative_weight : ℝ → ℝ≥0 := fun μ => μ.toNNReal

def rescaled_error_bound (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := com_125.function_adjusted_bound (real_weight_kernel t lam) e om

def perturbed_bound (e : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := com_125.adjusted_scale_bound e om

def rescaled_error_profile (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => pS t lam e om n i μ - rescaled_profile t lam e om n i μ

def rescaled_weight_family (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => lam.toNNReal * (rescaled_error_profile t lam e om n i μ + rescaled_error_bound t lam e om i μ - perturbed_bound e om i μ)

def prime_weighted_sum (p : ℕ) [Fact p.Prime] (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) (a c : ℕ → ℝ → ℝ≥0) : ℝ :=
  sum_100 p n (fun i μ => a i μ + c i μ) (rescaled_profile t lam e om n) +
    ∑ i ∈ Finset.range n, pri_101 p (com_125.mat_100 p (c i)) (com_125.mat_100 p (rescaled_error_profile t lam e om n i))

variable {p : ℕ} [Fact p.Prime] {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}

omit [Fact p.Prime] in
private lemma matrix_family_condition_of_prime_measure (hw : pri_102) : entries_mem_product_coordinate_model (fun μ => (com_125.mat_100 p nonnegative_weight μ : ℝ)) := matrix_condition_identity_profile hw

omit [Fact p.Prime] in
private lemma matrix_condition_scaled_profile (t : ℝ) : entries_mem_product_coordinate_model (fun μ => (com_125.mat_100 p (lie_representation_of_adjoint_generation t) μ : ℝ)) := (admissible_weight.lie_representation_of_adjoint_generation t).bounded_rename_monomial_mul_var

private lemma truncated_coordinate_eq_min (h : PositiveScaleParameters t lam e S k i₀ n om) {μ : ℝ} (hμ : 0 < μ) : (lie_representation_of_adjoint_generation t μ : ℝ) = min μ t :=
  Real.coe_toNNReal _ (le_min hμ.le h.prime_measure_estimate_pos.le)

private lemma coe_nnreal_of_pos {μ : ℝ} (hμ : 0 < μ) : (nonnegative_weight μ : ℝ) = μ := Real.coe_toNNReal _ hμ.le

private lemma coe_rescale_weights (h : PositiveScaleParameters t lam e S k i₀ n om) {i : ℕ} (hi : i < n) (μ : ℝ) :
    (rescale_weights t om n i μ : ℝ) = t * (PrimeMeasureWeights.exists_polynomial_testing_sequence om μ i + 1) := by
  simp only [rescale_weights, hi, ite_true, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one,
    Real.coe_toNNReal _ h.prime_measure_estimate_pos.le]
  rfl

private lemma coe_shift_profile (h : PositiveScaleParameters t lam e S k i₀ n om) (i : ℕ) (μ : ℝ) :
    (shift_profile_2 t om i μ : ℝ) = t * PrimeMeasureWeights.exists_polynomial_testing_sequence om μ i := by
  simp only [shift_profile_2, NNReal.coe_mul, Real.coe_toNNReal _ h.prime_measure_estimate_pos.le]
  rfl

private lemma coordinate_lift_eq_add_one {i : ℕ} (hi : i < n) (μ : ℝ) :
    (extend_witt_coordinate_lift om n i μ : ℝ) = PrimeMeasureWeights.exists_polynomial_testing_sequence om μ i + 1 := by
  simp only [extend_witt_coordinate_lift, hi, ite_true, NNReal.coe_add, NNReal.coe_one]
  rfl

private lemma normalized_profile_coordinate_formula (h : PositiveScaleParameters t lam e S k i₀ n om) {i : ℕ} (hi : i < n) {μ : ℝ} (hμ : 0 < μ) :
    (theta_conjugation_inverse_matrix t lam e om n i μ : ℝ) =
      analytic_differentiability_condition_24.a' e (PrimeMeasureWeights.exists_bounded_projective_scaling t μ) (PrimeMeasureWeights.normalized_coordinate_ratio lam μ) (PrimeMeasureWeights.exists_polynomial_testing_sequence om μ) n i := by
  simp only [theta_conjugation_inverse_matrix, hi, ite_true]
  exact (PrimeMeasureWeights.scaled_coefficients_eq h hμ i).2.2.2 hi.le

private lemma coordinate_ratio_estimate (i : ℕ) (μ : ℝ) :
    (rescaled_error_bound t lam e om i μ : ℝ) = analytic_differentiability_condition_24.variable_degree_and_coeff_sum_le e (PrimeMeasureWeights.exists_bounded_projective_scaling t μ) (PrimeMeasureWeights.normalized_coordinate_ratio lam μ) (PrimeMeasureWeights.exists_polynomial_testing_sequence om μ) i :=
  (PrimeMeasureWeights.coe_scale_bound_eq t lam e om i μ).1

private lemma index_scale_estimate (i : ℕ) (μ : ℝ) : (perturbed_bound e om i μ : ℝ) = analytic_differentiability_condition_24.index_scale e (PrimeMeasureWeights.exists_polynomial_testing_sequence om μ) i :=
  (PrimeMeasureWeights.coe_scale_bound_eq 1 1 e om i μ).2

private lemma perturbed_bound_le_rescaled_error (h : PositiveScaleParameters t lam e S k i₀ n om) (i : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    perturbed_bound e om i μ ≤ rescaled_error_bound t lam e om i μ := by
  rw [← NNReal.coe_le_coe, coordinate_ratio_estimate, index_scale_estimate]
  exact (analytic_differentiability_condition_24.succ_coordinate_bound_le_index_scale (PrimeMeasureWeights.cubic_splitting_height_rescale h hμ) i).1

private lemma local_component_difference (h : PositiveScaleParameters t lam e S k i₀ n om) (i : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    ((rescaled_error_bound t lam e om i μ - perturbed_bound e om i μ : ℝ≥0) : ℝ) =
      analytic_differentiability_condition_24.variable_degree_and_coeff_sum_le e (PrimeMeasureWeights.exists_bounded_projective_scaling t μ) (PrimeMeasureWeights.normalized_coordinate_ratio lam μ) (PrimeMeasureWeights.exists_polynomial_testing_sequence om μ) i - analytic_differentiability_condition_24.index_scale e (PrimeMeasureWeights.exists_polynomial_testing_sequence om μ) i := by
  rw [NNReal.coe_sub (perturbed_bound_le_rescaled_error h i hμ), coordinate_ratio_estimate, index_scale_estimate]

private lemma positive_scale_coordinate_estimate (h : PositiveScaleParameters t lam e S k i₀ n om) (i : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    (rescaled_error_profile t lam e om n i μ : ℝ) = analytic_differentiability_condition_24.local_component_lifting e (PrimeMeasureWeights.exists_bounded_projective_scaling t μ) (PrimeMeasureWeights.normalized_coordinate_ratio lam μ) (PrimeMeasureWeights.exists_polynomial_testing_sequence om μ) i := by
  obtain ⟨hp, hq, -⟩ := PrimeMeasureWeights.scaled_coefficients_eq h hμ i
  have hle := (analytic_differentiability_condition_24.splitting_index_bounds (PrimeMeasureWeights.cubic_splitting_height_rescale h hμ) i).2.1
  unfold rescaled_error_profile
  rw [NNReal.coe_sub (by rw [← NNReal.coe_le_coe, hp, hq]; exact hle), hp, hq]
  unfold analytic_differentiability_condition_24.p
  ring

private lemma local_component_scale (h : PositiveScaleParameters t lam e S k i₀ n om) (i : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    (rescaled_weight_family t lam e om n i μ : ℝ) = lam * (analytic_differentiability_condition_24.local_component_lifting e (PrimeMeasureWeights.exists_bounded_projective_scaling t μ) (PrimeMeasureWeights.normalized_coordinate_ratio lam μ) (PrimeMeasureWeights.exists_polynomial_testing_sequence om μ) i +
      analytic_differentiability_condition_24.variable_degree_and_coeff_sum_le e (PrimeMeasureWeights.exists_bounded_projective_scaling t μ) (PrimeMeasureWeights.normalized_coordinate_ratio lam μ) (PrimeMeasureWeights.exists_polynomial_testing_sequence om μ) i - analytic_differentiability_condition_24.index_scale e (PrimeMeasureWeights.exists_polynomial_testing_sequence om μ) i) := by
  unfold rescaled_weight_family
  rw [NNReal.coe_mul, Real.coe_toNNReal _ (eventually_lambda_pos h).le,
    NNReal.coe_sub ((perturbed_bound_le_rescaled_error h i hμ).trans le_add_self), NNReal.coe_add, positive_scale_coordinate_estimate h i hμ, coordinate_ratio_estimate, index_scale_estimate]

theorem theta_matrix_family_bounds (h : PositiveScaleParameters t lam e S k i₀ n om) :
    nonnegative_function_family_bound n (rescale_weights t om n) ∧ nonnegative_function_family_bound n (shift_profile_2 t om) ∧ nonnegative_function_family_bound n (extend_witt_coordinate_lift om n) ∧ nonnegative_function_family_bound n (theta_conjugation_inverse_matrix t lam e om n) := by
  obtain ⟨hm, ⟨B, hB⟩, ha, hz⟩ := h.concatenate_intervals
  have combine_arithmetic_bounds := cubic_index_add_three_le h
  obtain ⟨-, -, -, ⟨h_measurable_7, ⟨mem_top_of_mem_bot, hBA⟩, hAa, -⟩⟩ := PrimeMeasureWeights.coordinate_family_bounds h
  refine ⟨⟨fun m => ?_, ⟨t.toNNReal * (B + 1), fun m μ => ?_⟩, fun m μ => ?_, fun m hnm => ?_⟩,
    ⟨fun m => ?_, ⟨t.toNNReal * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hnm => ?_⟩,
    ⟨fun m => ?_, ⟨B + 1, fun m μ => ?_⟩, fun m μ => ?_, fun m hnm => ?_⟩,
    ⟨fun m => ?_, ⟨mem_top_of_mem_bot, fun m μ => ?_⟩, fun m μ => ?_, fun m hnm => ?_⟩⟩
  · have := hm m; unfold rescale_weights; by_cases hmn : m < n <;> simp only [hmn, ite_true, ite_false] <;> fun_prop
  · simp only [rescale_weights]; split_ifs <;> first | exact bot_le | (have := hB m μ; gcongr)
  · simp only [rescale_weights]; split_ifs <;> first | omega | exact bot_le | (have := ha m μ; gcongr)
  · funext μ; simp only [rescale_weights, Pi.zero_apply]; exact ite_eq_right_iff.2 fun h => absurd h (by omega)
  · have := hm m; unfold shift_profile_2; fun_prop
  · have := hB m μ; dsimp only [shift_profile_2]; gcongr
  · have := ha m μ; dsimp only [shift_profile_2]; gcongr
  · funext μ; simp [shift_profile_2, hz m (combine_arithmetic_bounds.trans hnm)]
  · have := hm m; unfold extend_witt_coordinate_lift; by_cases hmn : m < n <;> simp only [hmn, ite_true, ite_false] <;> fun_prop
  · simp only [extend_witt_coordinate_lift]; split_ifs <;> first | exact bot_le | (have := hB m μ; gcongr)
  · simp only [extend_witt_coordinate_lift]; split_ifs <;> first | omega | exact bot_le | (have := ha m μ; gcongr)
  · funext μ; simp only [extend_witt_coordinate_lift, Pi.zero_apply]; exact ite_eq_right_iff.2 fun h => absurd h (by omega)
  · have := h_measurable_7 m; unfold theta_conjugation_inverse_matrix; by_cases hmn : m < n <;> simp only [hmn, ite_true, ite_false] <;> fun_prop
  · simp only [theta_conjugation_inverse_matrix]; split_ifs <;> first | exact bot_le | exact hBA m μ
  · simp only [theta_conjugation_inverse_matrix]; split_ifs <;> first | omega | exact bot_le | exact hAa m μ
  · funext μ; simp only [theta_conjugation_inverse_matrix, Pi.zero_apply]; exact ite_eq_right_iff.2 fun h => absurd h (by omega)

theorem eventually_plane_integral_estimate (hw : pri_102) (h : PositiveScaleParameters t lam e S k i₀ n om) :
    (k : ℝ) * (sum_100 p n (fun i μ => rescale_weights t om n i μ + shift_profile_2 t om i μ) (perturbed_bound e om) +
        ∑ i ∈ Finset.range n, pri_101 p (com_125.mat_100 p (fun μ => shift_profile_2 t om i μ + lie_representation_of_adjoint_generation t μ))
          (com_125.mat_100 p (fun μ => rescaled_error_bound t lam e om i μ - perturbed_bound e om i μ))) -
      ∑ i ∈ Finset.range n, pri_101 p (com_125.mat_100 p (fun μ => rescaled_error_bound t lam e om i μ - perturbed_bound e om i μ)) (com_125.mat_100 p nonnegative_weight) -
      lam * analytic_differentiability_condition_24.exists_rational_intertwiner_of_weight_vanishing e * (paired_integrals_eq_diagonal p n (rescaled_error_bound t lam e om) + paired_integrals_eq_diagonal p n (perturbed_bound e om)) =
    lam * (sum_100 p n (rescaled_error_bound t lam e om) (rescaled_error_bound t lam e om) + sum_100 p n (perturbed_bound e om) (perturbed_bound e om)) := by
  obtain ⟨hA, hC, -, -⟩ := theta_matrix_family_bounds h
  obtain ⟨hbx, hby⟩ : nonnegative_function_family_bound n (rescaled_error_bound t lam e om) ∧ nonnegative_function_family_bound n (perturbed_bound e om) := PrimeMeasureWeights.induction_family_bounds h
  have bounded_variable_sub_1 := fun i => (admissible_weight.concatenate_intervals hbx i).bounded_rename_monomial_mul_var (p := p)
  have h_loc_7542 := fun i => (admissible_weight.concatenate_intervals hby i).bounded_rename_monomial_mul_var (p := p)
  have h_loc_8780 := fun i => ((admissible_weight.concatenate_intervals hA i).add (admissible_weight.concatenate_intervals hC i)).bounded_rename_monomial_mul_var (p := p)
  have h_loc_10319 : ∀ i, entries_mem_product_coordinate_model (fun μ => (com_125.mat_100 p (fun μ => shift_profile_2 t om i μ + lie_representation_of_adjoint_generation t μ) μ : ℝ)) :=
    fun i => ((admissible_weight.concatenate_intervals hC i).add (admissible_weight.lie_representation_of_adjoint_generation t)).bounded_rename_monomial_mul_var
  have add_le_of_power_bounds := fun i => ((admissible_weight.concatenate_intervals hbx i).fg_adjoin_and_is_transcendence_basis (admissible_weight.concatenate_intervals hby i)).bounded_rename_monomial_mul_var (p := p)
  unfold sum_100
  rw [sum_prime_profile_pairings h_loc_8780 h_loc_7542, sum_prime_profile_pairings h_loc_10319 add_le_of_power_bounds, sum_prime_profile_pairings add_le_of_power_bounds (fun _ => matrix_family_condition_of_prime_measure hw), weight_integral_eq_double_sum bounded_variable_sub_1, weight_integral_eq_double_sum h_loc_7542,
    sum_prime_profile_pairings bounded_variable_sub_1 bounded_variable_sub_1, sum_prime_profile_pairings h_loc_7542 h_loc_7542, integral_add_eq_integral_sum (integrable_finite_sum h_loc_8780 h_loc_7542) (integrable_finite_sum h_loc_10319 add_le_of_power_bounds), den_mul_matrix_eq_one p (k : ℝ),
    integral_add_eq_integral_sum (local_mean_sum_condition bounded_variable_sub_1) (local_mean_sum_condition h_loc_7542), den_mul_matrix_eq_one p (lam * analytic_differentiability_condition_24.exists_rational_intertwiner_of_weight_vanishing e),
    integral_sub_eq_integral_diff (((integrable_finite_sum h_loc_8780 h_loc_7542).add (integrable_finite_sum h_loc_10319 add_le_of_power_bounds)).expansion_const_mul _) (integrable_finite_sum add_le_of_power_bounds (fun _ => matrix_family_condition_of_prime_measure hw)),
    integral_sub_eq_integral_diff ((((integrable_finite_sum h_loc_8780 h_loc_7542).add (integrable_finite_sum h_loc_10319 add_le_of_power_bounds)).expansion_const_mul _).fg_adjoin_and_is_transcendence_basis (integrable_finite_sum add_le_of_power_bounds (fun _ => matrix_family_condition_of_prime_measure hw)))
      (((local_mean_sum_condition bounded_variable_sub_1).add (local_mean_sum_condition h_loc_7542)).expansion_const_mul _),
    integral_add_eq_integral_sum (integrable_finite_sum bounded_variable_sub_1 bounded_variable_sub_1) (integrable_finite_sum h_loc_7542 h_loc_7542), den_mul_matrix_eq_one p lam]
  refine integral_congr_ae (ae_of_all _ fun μ => ?_)
  simp only [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  by_cases hμ : μ ∈ Ari_102.Pri_101.ima_100 p
  · have h0 := pos_of_mem_prime_set hw hμ
    have hs := analytic_differentiability_condition_24.sum_index_difference_eq (PrimeMeasureWeights.cubic_splitting_height_rescale h h0)
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at hs
    simp only [com_125.mat_100, Set.indicator_of_mem hμ]
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← mul_zero lam, ← hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    simp only [NNReal.coe_add]
    rw [local_component_difference h i h0, coe_rescale_weights h hi', coe_shift_profile h, truncated_coordinate_eq_min h h0, coe_nnreal_of_pos h0, coordinate_ratio_estimate, index_scale_estimate]
    have stable_subspace_of_commuting_span := mul_projective_scaling_eq_min h h0
    have hph := mul_normalized_ratio h h0
    have hl := h.log_node_product_eq_sum
    generalize analytic_differentiability_condition_24.variable_degree_and_coeff_sum_le e (PrimeMeasureWeights.exists_bounded_projective_scaling t μ) (PrimeMeasureWeights.normalized_coordinate_ratio lam μ) (PrimeMeasureWeights.exists_polynomial_testing_sequence om μ) i = X
    generalize analytic_differentiability_condition_24.index_scale e (PrimeMeasureWeights.exists_polynomial_testing_sequence om μ) i = Y
    generalize PrimeMeasureWeights.exists_bounded_projective_scaling t μ = A at stable_subspace_of_commuting_span ⊢
    generalize PrimeMeasureWeights.normalized_coordinate_ratio lam μ = F at hph ⊢
    generalize PrimeMeasureWeights.exists_polynomial_testing_sequence om μ i = W
    generalize min μ t = m at stable_subspace_of_commuting_span ⊢
    linear_combination (-((2 * W + 1) * Y + W * (X - Y) + A * (X - Y))) * hl - ((k : ℝ) * (X - Y)) * stable_subspace_of_commuting_span +
      (X - Y) * hph
  · simp [com_125.mat_100, hμ]

theorem difference_eq_sum_self_pairings (hw : pri_102) (h : PositiveScaleParameters t lam e S k i₀ n om) :
    prime_weighted_sum p t lam e om n (theta_conjugation_inverse_matrix t lam e om n) (coordinate_subspace t lam e om n) - prime_weighted_sum p t lam e om n (extend_witt_coordinate_lift om n) om =
      sum_100 p n (pS t lam e om n) (pS t lam e om n) + sum_100 p n (rescaled_profile t lam e om n) (rescaled_profile t lam e om n) ∧
    sum_100 p n (pS t lam e om n) (pS t lam e om n) = subspace_comparison p n (coordinate_subspace t lam e om n) om ∧
    sum_100 p n (rescaled_profile t lam e om n) (rescaled_profile t lam e om n) = subspace_comparison p n (theta_conjugation_inverse_matrix t lam e om n) (extend_witt_coordinate_lift om n) := by
  obtain ⟨hp, hq, -, -⟩ := PrimeMeasureWeights.auxiliary_family_bounds h
  obtain ⟨-, -, hc, -⟩ := PrimeMeasureWeights.coordinate_family_bounds h
  obtain ⟨-, -, hO, hA⟩ := theta_matrix_family_bounds h
  have hT : ∀ i, entries_mem_product_coordinate_model (fun μ => (com_125.mat_100 p (rescaled_error_profile t lam e om n i) μ : ℝ)) := fun i =>
    (admissible_weight.fg_adjoin_and_is_transcendence_basis (admissible_weight.concatenate_intervals hp i) (admissible_weight.concatenate_intervals hq i)).bounded_rename_monomial_mul_var
  have transform_root_certificate := fun i => (admissible_weight.concatenate_intervals hp i).bounded_rename_monomial_mul_var (p := p)
  have bQ := fun i => (admissible_weight.concatenate_intervals hq i).bounded_rename_monomial_mul_var (p := p)
  have bounded_constant := fun i => (admissible_weight.concatenate_intervals hc i).bounded_rename_monomial_mul_var (p := p)
  have auxiliary_coefficient_bound := fun i => (admissible_weight.concatenate_intervals h.concatenate_intervals i).bounded_rename_monomial_mul_var (p := p)
  have extend_rational_matrix_algebra := fun i => (admissible_weight.concatenate_intervals hA i).bounded_rename_monomial_mul_var (p := p)
  have unit_subspace := fun i => (admissible_weight.concatenate_intervals hO i).bounded_rename_monomial_mul_var (p := p)
  have h_loc_8780 := fun i => ((admissible_weight.concatenate_intervals hA i).add (admissible_weight.concatenate_intervals hc i)).bounded_rename_monomial_mul_var (p := p)
  have h_loc_22723 := fun i => ((admissible_weight.concatenate_intervals hO i).add (admissible_weight.concatenate_intervals h.concatenate_intervals i)).bounded_rename_monomial_mul_var (p := p)
  refine ⟨?_, ?_, ?_⟩
  · unfold prime_weighted_sum sum_100
    rw [sum_prime_profile_pairings h_loc_8780 bQ, sum_prime_profile_pairings bounded_constant hT, sum_prime_profile_pairings h_loc_22723 bQ, sum_prime_profile_pairings auxiliary_coefficient_bound hT, sum_prime_profile_pairings transform_root_certificate transform_root_certificate, sum_prime_profile_pairings bQ bQ,
      integral_add_eq_integral_sum (integrable_finite_sum h_loc_8780 bQ) (integrable_finite_sum bounded_constant hT), integral_add_eq_integral_sum (integrable_finite_sum h_loc_22723 bQ) (integrable_finite_sum auxiliary_coefficient_bound hT), integral_add_eq_integral_sum (integrable_finite_sum transform_root_certificate transform_root_certificate) (integrable_finite_sum bQ bQ),
      integral_sub_eq_integral_diff ((integrable_finite_sum h_loc_8780 bQ).add (integrable_finite_sum bounded_constant hT)) ((integrable_finite_sum h_loc_22723 bQ).add (integrable_finite_sum auxiliary_coefficient_bound hT))]
    refine integral_congr_ae (ae_of_all _ fun μ => ?_)
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    by_cases hμ : μ ∈ Ari_102.Pri_101.ima_100 p
    · have h0 := pos_of_mem_prime_set hw hμ
      obtain ⟨hp', hq', hx, -⟩ := PrimeMeasureWeights.scaled_coefficients_eq h h0 i
      obtain ⟨-, -, -, -, hc'⟩ := hx hi'
      simp only [com_125.mat_100, Set.indicator_of_mem hμ, NNReal.coe_add]
      rw [normalized_profile_coordinate_formula h hi' h0, hc', hq', hp', positive_scale_coordinate_estimate h i h0, coordinate_lift_eq_add_one hi']
      unfold analytic_differentiability_condition_24.a' analytic_differentiability_condition_24.c' analytic_differentiability_condition_24.p; rw [show PrimeMeasureWeights.exists_polynomial_testing_sequence om μ i = (om i μ : ℝ) from rfl]; ring
    · simp [com_125.mat_100, hμ]
  · unfold sum_100
    rw [sum_prime_profile_pairings transform_root_certificate transform_root_certificate, integral_sum_local_transforms bounded_constant auxiliary_coefficient_bound]
    refine integral_congr_ae (ae_of_all _ fun μ => Finset.sum_congr rfl fun i hi => ?_)
    have hi' := Finset.mem_range.1 hi
    by_cases hμ : μ ∈ Ari_102.Pri_101.ima_100 p
    · have h0 := pos_of_mem_prime_set hw hμ
      obtain ⟨hp', -, hx, -⟩ := PrimeMeasureWeights.scaled_coefficients_eq h h0 i
      obtain ⟨-, -, -, -, hc'⟩ := hx hi'
      simp only [com_125.mat_100, Set.indicator_of_mem hμ]
      rw [hc', hp']
      unfold analytic_differentiability_condition_24.c'; rw [show PrimeMeasureWeights.exists_polynomial_testing_sequence om μ i = (om i μ : ℝ) from rfl]; ring
    · simp [com_125.mat_100, hμ]
  · unfold sum_100
    rw [sum_prime_profile_pairings bQ bQ, integral_sum_local_transforms extend_rational_matrix_algebra unit_subspace]
    refine integral_congr_ae (ae_of_all _ fun μ => Finset.sum_congr rfl fun i hi => ?_)
    have hi' := Finset.mem_range.1 hi
    by_cases hμ : μ ∈ Ari_102.Pri_101.ima_100 p
    · have h0 := pos_of_mem_prime_set hw hμ
      obtain ⟨-, hq', -, -⟩ := PrimeMeasureWeights.scaled_coefficients_eq h h0 i
      simp only [com_125.mat_100, Set.indicator_of_mem hμ]
      rw [normalized_profile_coordinate_formula h hi' h0, hq', coordinate_lift_eq_add_one hi']
      unfold analytic_differentiability_condition_24.a'; ring
    · simp [com_125.mat_100, hμ]

theorem sum_error_pairing_eq (hw : pri_102) (h : PositiveScaleParameters t lam e S k i₀ n om) :
    ∑ i ∈ Finset.range n, pri_101 p (com_125.mat_100 p (lie_representation_of_adjoint_generation t)) (com_125.mat_100 p (rescaled_error_profile t lam e om n i)) =
      ∑ i ∈ Finset.range n, pri_101 p (com_125.mat_100 p (rescaled_error_profile t lam e om n i)) (com_125.mat_100 p nonnegative_weight) := by
  obtain ⟨hp, hq, -, -⟩ := PrimeMeasureWeights.auxiliary_family_bounds h
  have hT : ∀ i, entries_mem_product_coordinate_model (fun μ => (com_125.mat_100 p (rescaled_error_profile t lam e om n i) μ : ℝ)) := fun i =>
    (admissible_weight.fg_adjoin_and_is_transcendence_basis (admissible_weight.concatenate_intervals hp i) (admissible_weight.concatenate_intervals hq i)).bounded_rename_monomial_mul_var
  rw [sum_prime_profile_pairings (fun _ => matrix_condition_scaled_profile t) hT, sum_prime_profile_pairings hT (fun _ => matrix_family_condition_of_prime_measure hw)]
  refine integral_congr_ae (ae_of_all _ fun μ => Finset.sum_congr rfl fun i _ => ?_)
  by_cases hμ : μ ∈ Ari_102.Pri_101.ima_100 p
  · have h0 := pos_of_mem_prime_set hw hμ
    simp only [com_125.mat_100, Set.indicator_of_mem hμ]
    rw [truncated_coordinate_eq_min h h0, coe_nnreal_of_pos h0, mul_comm]
    rcases (NNReal.coe_nonneg (rescaled_error_profile t lam e om n i μ)).eq_or_lt with h1 | h1
    · rw [← h1, zero_mul, zero_mul]
    · have h2 := analytic_differentiability_condition_24.weierstrass_bound_of_root_heights (PrimeMeasureWeights.cubic_splitting_height_rescale h h0) i
      rw [positive_scale_coordinate_estimate h i h0] at h1
      have h3 := mul_projective_scaling_eq_min h h0
      have ht := h.prime_measure_estimate_pos
      have h4 : min μ t < t := by rw [← h3]; nlinarith
      rw [min_eq_left ((min_lt_iff.1 h4).resolve_right (lt_irrefl t)).le]
  · simp [com_125.mat_100, hμ]

theorem rescaled_pairing_expansion (hw : pri_102) (h : PositiveScaleParameters t lam e S k i₀ n om) :
    (k : ℝ) * t * (sum_100 p n (fun i μ => rescaled_weights t lam e om n i μ + transform_weight t lam e om n i μ) (rescaled_profile t lam e om n) +
        ∑ i ∈ Finset.range n, pri_101 p (com_125.mat_100 p (rescaled_weights t lam e om n i)) (com_125.mat_100 p (rescaled_error_profile t lam e om n i))) -
      ∑ i ∈ Finset.range n, pri_101 p (com_125.mat_100 p (rescaled_error_profile t lam e om n i)) (com_125.mat_100 p nonnegative_weight) =
    lam * (sum_100 p n (fun i μ => pS t lam e om n i μ + rescaled_error_bound t lam e om i μ) (pS t lam e om n) +
      sum_100 p n (fun i μ => rescaled_profile t lam e om n i μ + perturbed_bound e om i μ) (rescaled_profile t lam e om n)) := by
  obtain ⟨hp, hq, hx, hy⟩ := PrimeMeasureWeights.auxiliary_family_bounds h
  obtain ⟨hbx, hby⟩ : nonnegative_function_family_bound n (rescaled_error_bound t lam e om) ∧ nonnegative_function_family_bound n (perturbed_bound e om) := PrimeMeasureWeights.induction_family_bounds h
  have hT : ∀ i, entries_mem_product_coordinate_model (fun μ => (com_125.mat_100 p (rescaled_error_profile t lam e om n i) μ : ℝ)) := fun i =>
    (admissible_weight.fg_adjoin_and_is_transcendence_basis (admissible_weight.concatenate_intervals hp i) (admissible_weight.concatenate_intervals hq i)).bounded_rename_monomial_mul_var
  have transform_root_certificate := fun i => (admissible_weight.concatenate_intervals hp i).bounded_rename_monomial_mul_var (p := p)
  have bQ := fun i => (admissible_weight.concatenate_intervals hq i).bounded_rename_monomial_mul_var (p := p)
  have variable_degree_and_coeff_sum_le := fun i => (admissible_weight.concatenate_intervals hx i).bounded_rename_monomial_mul_var (p := p)
  have h_loc_3937 := fun i => ((admissible_weight.concatenate_intervals hx i).add (admissible_weight.concatenate_intervals hy i)).bounded_rename_monomial_mul_var (p := p)
  have h_loc_10300 := fun i => ((admissible_weight.concatenate_intervals hp i).add (admissible_weight.concatenate_intervals hbx i)).bounded_rename_monomial_mul_var (p := p)
  have h_loc_21178 := fun i => ((admissible_weight.concatenate_intervals hq i).add (admissible_weight.concatenate_intervals hby i)).bounded_rename_monomial_mul_var (p := p)
  unfold sum_100
  rw [sum_prime_profile_pairings h_loc_3937 bQ, sum_prime_profile_pairings variable_degree_and_coeff_sum_le hT, sum_prime_profile_pairings hT (fun _ => matrix_family_condition_of_prime_measure hw), sum_prime_profile_pairings h_loc_10300 transform_root_certificate, sum_prime_profile_pairings h_loc_21178 bQ,
    integral_add_eq_integral_sum (integrable_finite_sum h_loc_3937 bQ) (integrable_finite_sum variable_degree_and_coeff_sum_le hT), integral_add_eq_integral_sum (integrable_finite_sum h_loc_10300 transform_root_certificate) (integrable_finite_sum h_loc_21178 bQ), den_mul_matrix_eq_one p ((k : ℝ) * t), den_mul_matrix_eq_one p lam,
    integral_sub_eq_integral_diff (((integrable_finite_sum h_loc_3937 bQ).add (integrable_finite_sum variable_degree_and_coeff_sum_le hT)).expansion_const_mul _) (integrable_finite_sum hT (fun _ => matrix_family_condition_of_prime_measure hw))]
  refine integral_congr_ae (ae_of_all _ fun μ => ?_)
  simp only [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  by_cases hμ : μ ∈ Ari_102.Pri_101.ima_100 p
  · have h0 := pos_of_mem_prime_set hw hμ
    obtain ⟨hp', hq', hxy, -⟩ := PrimeMeasureWeights.scaled_coefficients_eq h h0 i
    obtain ⟨h_loc_23044, h_loc_9271, -, -, -⟩ := hxy hi'
    simp only [com_125.mat_100, Set.indicator_of_mem hμ, NNReal.coe_add]
    have hτ := NNReal.coe_nonneg (rescaled_error_profile t lam e om n i μ)
    rw [h_loc_23044, h_loc_9271, hq', hp', positive_scale_coordinate_estimate h i h0, coe_nnreal_of_pos h0, coordinate_ratio_estimate, index_scale_estimate]
    rw [positive_scale_coordinate_estimate h i h0] at hτ
    have hk : analytic_differentiability_condition_24.local_component_lifting e (PrimeMeasureWeights.exists_bounded_projective_scaling t μ) (PrimeMeasureWeights.normalized_coordinate_ratio lam μ) (PrimeMeasureWeights.exists_polynomial_testing_sequence om μ) i *
        analytic_differentiability_condition_24.exists_integral_lift_of_integer e (PrimeMeasureWeights.exists_bounded_projective_scaling t μ) (PrimeMeasureWeights.normalized_coordinate_ratio lam μ) (PrimeMeasureWeights.exists_polynomial_testing_sequence om μ) i =
        analytic_differentiability_condition_24.local_component_lifting e (PrimeMeasureWeights.exists_bounded_projective_scaling t μ) (PrimeMeasureWeights.normalized_coordinate_ratio lam μ) (PrimeMeasureWeights.exists_polynomial_testing_sequence om μ) i * PrimeMeasureWeights.normalized_coordinate_ratio lam μ := by
      rcases hτ.eq_or_lt with h1 | h1
      · rw [← h1, zero_mul, zero_mul]
      · rw [(analytic_differentiability_condition_24.normalized_ratio_distance_le (PrimeMeasureWeights.cubic_splitting_height_rescale h h0) i hi' h1).1]
    have hph := mul_normalized_ratio h h0
    have hl := h.log_node_product_eq_sum
    unfold analytic_differentiability_condition_24.index_weight analytic_differentiability_condition_24.index_weight_2 analytic_differentiability_condition_24.p
    generalize analytic_differentiability_condition_24.local_component_lifting e (PrimeMeasureWeights.exists_bounded_projective_scaling t μ) (PrimeMeasureWeights.normalized_coordinate_ratio lam μ) (PrimeMeasureWeights.exists_polynomial_testing_sequence om μ) i = T at hk ⊢
    generalize analytic_differentiability_condition_24.exists_integral_lift_of_integer e (PrimeMeasureWeights.exists_bounded_projective_scaling t μ) (PrimeMeasureWeights.normalized_coordinate_ratio lam μ) (PrimeMeasureWeights.exists_polynomial_testing_sequence om μ) i = K at hk ⊢
    generalize PrimeMeasureWeights.normalized_coordinate_ratio lam μ = F at hk hph ⊢
    generalize analytic_differentiability_condition_24.q e (PrimeMeasureWeights.exists_bounded_projective_scaling t μ) F (PrimeMeasureWeights.exists_polynomial_testing_sequence om μ) n i = Q
    generalize analytic_differentiability_condition_24.variable_degree_and_coeff_sum_le e (PrimeMeasureWeights.exists_bounded_projective_scaling t μ) F (PrimeMeasureWeights.exists_polynomial_testing_sequence om μ) i = X
    generalize analytic_differentiability_condition_24.index_scale e (PrimeMeasureWeights.exists_polynomial_testing_sequence om μ) i = Y
    linear_combination ((k : ℝ) * t) * hk - (T * F + ((Q + T + X) * (Q + T) + (Q + Y) * Q)) * hl + T * hph
  · simp [com_125.mat_100, hμ]

theorem algebraic_root_basis_bound (hw : pri_102) (h : PositiveScaleParameters t lam e S k i₀ n om) :
    sum_100 p n (fun i μ => lam.toNNReal * (rescaled_weights t lam e om n i μ + transform_weight t lam e om n i μ))
        (fun i μ => lam.toNNReal * (rescaled_weights t lam e om n i μ + transform_weight t lam e om n i μ)) / 2 +
      sum_100 p n (rescaled_weight_family t lam e om n) (rescaled_weight_family t lam e om n) / 2 =
    lam ^ 2 * (sum_100 p n (fun i μ => pS t lam e om n i μ + rescaled_error_bound t lam e om i μ)
        (fun i μ => pS t lam e om n i μ + rescaled_error_bound t lam e om i μ) +
      sum_100 p n (fun i μ => rescaled_profile t lam e om n i μ + perturbed_bound e om i μ) (fun i μ => rescaled_profile t lam e om n i μ + perturbed_bound e om i μ)) := by
  obtain ⟨hp, hq, hx, hy⟩ := PrimeMeasureWeights.auxiliary_family_bounds h
  obtain ⟨hbx, hby⟩ : nonnegative_function_family_bound n (rescaled_error_bound t lam e om) ∧ nonnegative_function_family_bound n (perturbed_bound e om) := PrimeMeasureWeights.induction_family_bounds h
  have bG : ∀ i, entries_mem_product_coordinate_model (fun μ => (com_125.mat_100 p (rescaled_weight_family t lam e om n i) μ : ℝ)) := fun i =>
    (((admissible_weight.fg_adjoin_and_is_transcendence_basis (admissible_weight.concatenate_intervals hp i) (admissible_weight.concatenate_intervals hq i)).add (admissible_weight.concatenate_intervals hbx i)).fg_adjoin_and_is_transcendence_basis (admissible_weight.concatenate_intervals hby i)).expansion_const_mul _ |>.bounded_rename_monomial_mul_var
  have bL : ∀ i, entries_mem_product_coordinate_model (fun μ => (com_125.mat_100 p
      (fun μ => lam.toNNReal * (rescaled_weights t lam e om n i μ + transform_weight t lam e om n i μ)) μ : ℝ)) :=
    fun i => (((admissible_weight.concatenate_intervals hx i).add (admissible_weight.concatenate_intervals hy i)).expansion_const_mul _).bounded_rename_monomial_mul_var
  have h_loc_10300 := fun i => ((admissible_weight.concatenate_intervals hp i).add (admissible_weight.concatenate_intervals hbx i)).bounded_rename_monomial_mul_var (p := p)
  have h_loc_21178 := fun i => ((admissible_weight.concatenate_intervals hq i).add (admissible_weight.concatenate_intervals hby i)).bounded_rename_monomial_mul_var (p := p)
  unfold sum_100
  rw [sum_prime_profile_pairings bL bL, sum_prime_profile_pairings bG bG, sum_prime_profile_pairings h_loc_10300 h_loc_10300, sum_prime_profile_pairings h_loc_21178 h_loc_21178, div_eq_inv_mul, div_eq_inv_mul,
    den_mul_matrix_eq_one p (2 : ℝ)⁻¹, den_mul_matrix_eq_one p (2 : ℝ)⁻¹,
    integral_add_eq_integral_sum ((integrable_finite_sum bL bL).expansion_const_mul _) ((integrable_finite_sum bG bG).expansion_const_mul _), integral_add_eq_integral_sum (integrable_finite_sum h_loc_10300 h_loc_10300) (integrable_finite_sum h_loc_21178 h_loc_21178),
    den_mul_matrix_eq_one p (lam ^ 2)]
  refine integral_congr_ae (ae_of_all _ fun μ => ?_)
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  by_cases hμ : μ ∈ Ari_102.Pri_101.ima_100 p
  · have h0 := pos_of_mem_prime_set hw hμ
    obtain ⟨hp', hq', hxy, -⟩ := PrimeMeasureWeights.scaled_coefficients_eq h h0 i
    obtain ⟨h_loc_23044, h_loc_9271, -, -, -⟩ := hxy hi'
    simp only [com_125.mat_100, Set.indicator_of_mem hμ, NNReal.coe_add, NNReal.coe_mul]
    rw [local_component_scale h i h0, h_loc_23044, h_loc_9271, hq', hp', coordinate_ratio_estimate, index_scale_estimate, Real.coe_toNNReal _ (eventually_lambda_pos h).le]
    unfold analytic_differentiability_condition_24.index_weight analytic_differentiability_condition_24.index_weight_2 analytic_differentiability_condition_24.p; ring
  · simp [com_125.mat_100, hμ]

end com_125.PrimeIntegrals_1
