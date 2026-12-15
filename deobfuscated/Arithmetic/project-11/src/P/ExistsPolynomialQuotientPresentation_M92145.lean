module
public import P.FactorialMemPrimeOfLogNormBound_M17682
public import P.AevalMapSubring_M19582
import P.ExistsProjectiveDataAtBlowupStage_M93783

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

open PolynomialExpansion in
theorem exists_polynomial_quotient_presentation {c : ℕ → ℕ} (hc : WittExponentialCoefficients p c) (K : Type) [Field K] [CharP K p] [Infinite K] :
    ∃ π, PolynomialQuotientPresentation p dep K π (integer_weight_polynomial p dep c K) := by
  classical
  choose π₀ is_unit_of_matrix_base_change trace_bound_of_entry_bounds using fun (N : ℝ) (hN : N ≤ p) => exists_projective_data_at_blowup_stage (dep := dep) (K := K) hc hN
  have has_independent_restrictions : ∀ N hN τ γ, (weight_filtration_submodule_1 p dep K τ γ).map (π₀ N hN) = exists_bounded_integral_polynomial p dep K N (weight_filtration p dep K τ γ) := fun N hN τ γ => by
    simpa only [weight_filtration_submodule_1, weight_filtration, weighted_span_eq_vector_weight, label_weight_eq_vector_weight, not_le] using is_unit_of_matrix_base_change N hN fun w => γ ≤ vector_weight_1 p dep τ w
  have hle : ∀ N hN τ γ, (weighted_filtration p dep K τ γ).map (π₀ N hN) = exists_bounded_integral_polynomial p dep K N (weighted_polynomial_space p dep K τ γ) := fun N hN τ γ => by
    simpa only [weighted_filtration, weighted_polynomial_space, weighted_span_eq_vector_weight, label_weight_eq_vector_weight, not_le] using is_unit_of_matrix_base_change N hN fun w => vector_weight_1 p dep τ w ≤ γ
  have hlt : ∀ N hN, (weighted_polynomial_space_1 p dep K 1 N).map (π₀ N hN) = ⊤ := fun N hN => by
    rw [← image_weighted_submodule_eq_top]
    simpa only [weighted_polynomial_space_1, weighted_polynomial_submodule_1, weighted_span_eq_vector_weight, label_weight_eq_vector_weight, not_lt] using is_unit_of_matrix_base_change N hN fun w => vector_weight_1 p dep 1 w < N
  refine ⟨fun N => if hN : N ≤ p then π₀ N hN else 0, fun N hN => ?_, fun N hN => ?_, constant_coeff_integer_weight hc.zero,
    fun N hN z T θ => ?_, fun N hN τ _ γ => ?_⟩ <;> simp only [dite_eq_left hN]
  · rw [← LinearMap.range_eq_top, eq_top_iff, ← hlt N hN]
    exact LinearMap.map_le_range
  · exact ker_eq_weight_filtration _ (hlt N hN) ((has_independent_restrictions N hN 1 N).trans image_weight_filtration_eq_bot)
  · exact trace_bound_of_entry_bounds N hN z _ _ (hle N hN _ θ)
  · exact has_independent_restrictions N hN τ γ

end Ari_102.Pri_101.PolynomialElimination_2
