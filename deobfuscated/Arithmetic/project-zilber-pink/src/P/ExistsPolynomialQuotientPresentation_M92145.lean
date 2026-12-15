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
  choose π hS trace_bound_of_entry_bounds using fun (N : ℝ) (hN : N ≤ p) => exists_projective_data_at_blowup_stage (dep := dep) (K := K) hc hN
  have hb : ∀ N hN τ (P : ℝ → Prop),
      (restrictSupport K {a : Mat_100 dep | P (weighted_span_value p τ a)}).map (π N hN) =
        exists_bounded_integral_polynomial p dep K N (restrictSupport K {a : Mat_100 dep | ¬ P (finrank_adjoin_le_card_of_galois_labels p τ a)}) := fun N hN τ P => by
    simpa only [weighted_span_eq_vector_weight, label_weight_eq_vector_weight] using hS N hN fun w => P (vector_weight_1 p dep τ w)
  have has_independent_restrictions : ∀ N hN τ γ, (weight_filtration_submodule_1 p dep K τ γ).map (π N hN) = exists_bounded_integral_polynomial p dep K N (weight_filtration p dep K τ γ) :=
    fun N hN τ γ => by simpa only [weight_filtration_submodule_1, weight_filtration, not_le] using hb N hN τ (γ ≤ ·)
  have htop : ∀ N hN, (weighted_polynomial_space_1 p dep K 1 N).map (π N hN) = ⊤ := fun N hN => by
    rw [← image_weighted_submodule_eq_top]; simpa only [weighted_polynomial_space_1, weighted_polynomial_submodule_1, not_lt] using hb N hN 1 (· < N)
  refine ⟨fun N => if hN : N ≤ p then π N hN else 0, fun N hN => ?_, fun N hN => ?_,
    constant_coeff_integer_weight hc.zero, fun N hN z T θ => ?_, fun N hN τ _ γ => ?_⟩ <;>
    simp only [dif_pos hN]
  · exact LinearMap.range_eq_top.1 (top_unique ((htop N hN).symm.trans_le LinearMap.map_le_range))
  · exact ker_eq_weight_filtration _ (htop N hN) ((has_independent_restrictions N hN 1 N).trans image_weight_filtration_eq_bot)
  · exact trace_bound_of_entry_bounds N hN z _ _ (by simpa only [weighted_filtration, weighted_polynomial_space, not_le] using hb N hN _ (· ≤ θ))
  · exact has_independent_restrictions N hN τ γ

end Ari_102.Pri_101.PolynomialElimination_2
