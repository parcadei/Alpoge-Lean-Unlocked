module
public import P.PolynomialLocalCondition_M36394

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.height_bound_with_error.ModelLiftingPrinciples
open MvPolynomial NumberField
open w_arith.translated_modular_norm (lie_hom_of_commutator)

namespace polynomial_local_condition

theorem commutator_map_zero {F : Type} [Field F] [NumberField F] : lie_hom_of_commutator (0 : 𝓞 F) = 0 := by
  simp [lie_hom_of_commutator, NumberField.house]

theorem coeff_sum_monomial_of_injective {σ μ R : Type} [Fintype μ] [CommSemiring R] (mon : μ → σ →₀ ℕ)
    (h_monic_17 : Function.Injective mon) (c : μ → R) (b : μ) :
    (∑ i, monomial (mon i) (c i)).coeff (mon b) = c b := by
  classical
  rw [coeff_sum, Finset.sum_eq_single b]
  · simp
  · intro i _ hi
    simp [coeff_monomial, h_monic_17.ne hi]
  · simp

theorem coeff_sum_monomials_zero {σ μ R : Type} [Fintype μ] [CommSemiring R] (mon : μ → σ →₀ ℕ) (c : μ → R)
    (a : σ →₀ ℕ) (ha : ∀ b, mon b ≠ a) : (∑ i, monomial (mon i) (c i)).coeff a = 0 := by
  classical
  rw [coeff_sum]
  exact Finset.sum_eq_zero fun i _ => by simp [coeff_monomial, ha i]

end polynomial_local_condition

open polynomial_local_condition in
theorem polynomial_local_condition_holds : polynomial_local_condition := by
  intro σ μ _ κ mon h_monic_17 exists_weighted_homogeneous_monic_relation F _ _ y L c hL hc hc0 hrel
  refine ⟨∑ b, monomial (mon b) (c b), ?_, ?_, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := Function.ne_iff.mp hc0
    intro h
    exact hb (by rw [← coeff_sum_monomial_of_injective mon h_monic_17 c b, h]; simp)
  · exact IsHomogeneous.sum _ _ _ fun b _ => isHomogeneous_monomial (c b) (exists_weighted_homogeneous_monic_relation b)
  · intro a
    by_cases ha : ∃ b, mon b = a
    · obtain ⟨b, rfl⟩ := ha
      rw [coeff_sum_monomial_of_injective mon h_monic_17 c b]
      exact hc b
    · push Not at ha
      rw [coeff_sum_monomials_zero mon c a ha, commutator_map_zero]
      exact hL
  · simpa [map_sum, eval_monomial] using hrel

end w_arith.Variants_1.height_bound_with_error.ModelLiftingPrinciples
