import P.FinitePrimeHypothesis_M34622

noncomputable section
namespace w_arith.AllDegreesForm_1.CMFieldProperties_1.WittCoordinates
open Ari_102.Pri_101.PolynomialElimination_2 Ari_102.Pri_101.PolynomialElimination_2.PolynomialExpansion w_arith.AllDegreesForm_1 MvPolynomial

theorem prime_finite_bound_of_zero_bound (h1 : exists_residue_character_linear_transfer) (h2 : polynomial_zero_bound) (h3 : constant_coeff_residue_character_eq_one) : finite_prime_hypothesis := by
  intro p _ ι _ _ dep c hc
  choose π₀ is_unit_of_matrix_base_change trace_bound_of_entry_bounds using fun (N : ℝ) (hN : N ≤ p) =>
    h1 p dep (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) c hc N hN
  have has_independent_restrictions : ∀ N hN τ γ, (weight_filtration_submodule_1 p dep (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) τ γ).map (π₀ N hN) =
      exists_bounded_integral_polynomial p dep (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) N (weight_filtration p dep (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) τ γ) := fun N hN τ γ => by
    simpa only [weight_filtration_submodule_1, weight_filtration, weighted_span_eq_vector_weight, label_weight_eq_vector_weight, not_le] using is_unit_of_matrix_base_change N hN fun w => γ ≤ vector_weight_1 p dep τ w
  have hle : ∀ N hN τ γ, (weighted_filtration p dep (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) τ γ).map (π₀ N hN) =
      exists_bounded_integral_polynomial p dep (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) N (weighted_polynomial_space p dep (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) τ γ) := fun N hN τ γ => by
    simpa only [weighted_filtration, weighted_polynomial_space, weighted_span_eq_vector_weight, label_weight_eq_vector_weight, not_le] using is_unit_of_matrix_base_change N hN fun w => vector_weight_1 p dep τ w ≤ γ
  have hlt : ∀ N hN, (weighted_polynomial_space_1 p dep (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) 1 N).map (π₀ N hN) = ⊤ := fun N hN => by
    rw [← image_weighted_submodule_eq_top]
    simpa only [weighted_polynomial_space_1, weighted_polynomial_submodule_1, weighted_span_eq_vector_weight, label_weight_eq_vector_weight, not_lt] using is_unit_of_matrix_base_change N hN fun w => vector_weight_1 p dep 1 w < N
  have h_le_5128 : ∀ (y : WittCoordinateLift p ι (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p)) N hN (T : Finset ι) (θ : ℝ),
      ((weighted_filtration p dep (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) θ).map
          (LinearMap.mulLeft (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (residue_character dep c (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) y))).map (π₀ N hN) =
        exists_bounded_integral_polynomial p dep (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) N (weight_filtration_submodule dep (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) y (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) θ) :=
    fun y N hN T θ => trace_bound_of_entry_bounds N hN y _ _ (hle N hN _ θ)
  refine ⟨fun N => if hN : N ≤ p then π₀ N hN else 0, ⟨fun N hN => ?_, fun N hN => ?_, fun z => ?_,
    fun N hN z T θ => ?_, fun N hN τ _ γ => ?_⟩, fun y => ⟨h3 p dep c _ y hc.zero, fun N hN T θ => ?_⟩⟩
  · simp only [dite_eq_left hN]
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hlt N hN]
    exact LinearMap.map_le_range
  · simp only [dite_eq_left hN]
    exact ker_eq_weight_filtration _ (hlt N hN) ((has_independent_restrictions N hN 1 N).trans image_weight_filtration_eq_bot)
  · rw [← h2 p dep c _ z]
    exact h3 p dep c _ _ hc.zero
  · simp only [dite_eq_left hN]
    rw [← h2 p dep c _ z]
    exact h_le_5128 _ N hN T θ
  · simp only [dite_eq_left hN]
    exact has_independent_restrictions N hN τ γ
  · simp only [dite_eq_left hN]
    exact h_le_5128 y N hN T θ

end w_arith.AllDegreesForm_1.CMFieldProperties_1.WittCoordinates
