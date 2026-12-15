import P.UnimodularTupleDegreeLowerBound_M06702

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets Ari_102.weighted_atlas_transform

namespace successor_degree_estimate

theorem generated_sublattice_of_unimodular (A : MaskedCoefficientBounds) {k : ℕ} (E : A.B.IntegralUnimodularTuple k) (e : ℕ) : A.B.toNormalizedMeasureAction.GeneratedSublattice (E.map_111 e) :=
  (E.generated_polynomial_filtrations (fun v => (E.fin v).2) e e).2

theorem eval_zero_eq_binary_monomial_row (F : Type) [Field F] (e : ℕ) : cast_int_matrix F (PolynomialMatrixMethods.ev 0 e) = binary_monomial_row ((0 : F), 1) e := by
  ext k i
  simp [binary_monomial_row]

theorem linear_form_identity_matrix (F : Type) [Field F] (e : ℕ) : cast_int_matrix F (PolynomialMatrixMethods.total_degree_rename_mul_var_le e) = linear_form_mul_matrix (1 : F) 0 e := by
  ext i j
  simp [linear_form_mul_matrix]

theorem cast_integer_matrix_map (A : MaskedCoefficientBounds) {k : ℕ} (E : A.B.IntegralUnimodularTuple k) (h₀ : E.uniform_polynomial_criterion (0, 1)) (e : ℕ) :
    E.map_111 (e + 1) ⊓ (⊥ : A.M.Sub Unit).exi_108 (cast_int_matrix A.F (PolynomialMatrixMethods.ev 0 (e + 1))) =
      (E.map_111 e).map (cast_int_matrix A.F (PolynomialMatrixMethods.total_degree_rename_mul_var_le e)) := by
  have off : E.uniform_polynomial_criterion (0, -1) := ⟨by simp, fun v => by simpa [Data_1.polynomial_expression_bound_map_of_monomials] using h₀.2 v⟩
  rw [eval_zero_eq_binary_monomial_row, linear_form_identity_matrix, binary_monomial_bound_of_ne_zero (by simp), neg_zero, ← E.pullback_degree_filtration_eq off e, int_102.Sub.map_inf_preimage_eq,
    inf_comm]

theorem exceptional_step_bound (A : MaskedCoefficientBounds) {k : ℕ} (E : A.B.IntegralUnimodularTuple k) (h₀ : E.uniform_polynomial_criterion (0, 1)) (e : ℕ) :
    (E.map_111 (e + 1)).map (cast_int_matrix A.F (PolynomialMatrixMethods.ev 0 (e + 1))) = (E.exi_113 (0, 1)).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - e) := by
  have hidx : E.exists_common_coordinate_indexing ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - e) = e + 1 := by
    show ((E.arithmetic_compatibility_of_three_comparisons : ℤ) - ⌈(E.arithmetic_compatibility_of_three_comparisons : ℝ) - e⌉ + 1).toNat = e + 1
    have : ⌈(E.arithmetic_compatibility_of_three_comparisons : ℝ) - e⌉ = (E.arithmetic_compatibility_of_three_comparisons : ℤ) - e := by
      rw [show (E.arithmetic_compatibility_of_three_comparisons : ℝ) - e = (((E.arithmetic_compatibility_of_three_comparisons : ℤ) - e : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    omega
  rw [E.step_eq_map_binary_monomial h₀, hidx, eval_zero_eq_binary_monomial_row]

end successor_degree_estimate

open successor_degree_estimate in
theorem successor_degree_estimate_of_standard : ∀ (_ : number_field_prime_hypothesis) (_ : standard_map_degree_bound), successor_degree_estimate := by
  intro h_loc_13674 hMul A k E h₀ s e
  have part : ∑ ℓ ∈ s, (A.B.local_matrix_error ℓ (PolynomialMatrixMethods.ev 0 (e + 1)) (E.map_111 (e + 1))).toReal * Real.log ℓ ≤
      A.B.local_component_lifting (PolynomialMatrixMethods.ev 0 (e + 1)) (E.map_111 (e + 1)) := by
    have sum := ENNReal.summable_toReal (A.dg.summable (PolynomialMatrixMethods.ev 0 (e + 1)) _ (generated_sublattice_of_unimodular A E (e + 1)))
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)] at sum
    simp only [mul_comm _ (Real.log _)]
    exact sum.sum_le_tsum s fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have h₁ := h_loc_13674 A _ (generated_sublattice_of_unimodular A E (e + 1))
  have h₂ := hMul A _ (generated_sublattice_of_unimodular A E e)
  rw [cast_integer_matrix_map A E h₀, exceptional_step_bound A E h₀] at h₁
  have h₄ : scaled_observable_preserves_invariant_tensors (e + 1 + 1) ≤ scaled_observable_preserves_invariant_tensors (2 * e + 2) := integral_bound_mono_1 (by omega)
  have h₅ : scaled_observable_preserves_invariant_tensors (2 * e + 1) ≤ scaled_observable_preserves_invariant_tensors (2 * e + 2) := integral_bound_mono_1 (by omega)
  unfold MaskedCoefficientBounds.finrank_adjoin_le_card_of_galois_labels
  linarith

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions
