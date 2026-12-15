import P.PolynomialCoefficientBound_M55684

noncomputable section
namespace w_arith.Variants_1.FieldPointFunctor.exponential_arithmetic_degree_bound_1
open MvPolynomial w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)

namespace polynomial_coefficient_bound_8

theorem eval_nested_algebra_map {F γ ι S : Type} [Field F] [CommRing S] [Algebra F S] (c : γ → F) (t : ι → S)
    (f : MvPolynomial (γ ⊕ ι) ℤ) : eval_nested_mv_polynomial (algebraMap F S ∘ c) t f = aeval t (subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [eval_nested_mv_polynomial, subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    rcases k with k | k <;> simp [eval_nested_mv_polynomial, subst] at hp ⊢ <;> rw [hp]

theorem nested_eval_zero_under_base_change {F γ ι K S : Type} [Field F] [Field K] [Algebra F K] [CommRing S] [Algebra F S]
    (c : γ → F) {T : ι → K} (hT : AlgebraicIndependent F T) (t : ι → S) {f : MvPolynomial (γ ⊕ ι) ℤ}
    (hf : eval_nested_mv_polynomial (algebraMap F K ∘ c) T f = 0) : eval_nested_mv_polynomial (algebraMap F S ∘ c) t f = 0 := by
  rw [eval_nested_algebra_map] at hf ⊢
  rw [hT.eq_zero_of_aeval_eq_zero _ hf, map_zero]

theorem eval_eq_eval_mod_by_monic {γ ι R : Type} [CommRing R] (c : γ → R) (t : ι → R) (θ : R)
    (W P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (h0 : eval_polynomial_mv_polynomial c t θ W = 0) :
    eval_polynomial_mv_polynomial c t θ P = eval_polynomial_mv_polynomial c t θ (P %ₘ W) := by
  conv_lhs => rw [← Polynomial.modByMonic_add_div P W]
  simp only [eval_polynomial_mv_polynomial, Polynomial.eval₂_add, Polynomial.eval₂_mul] at h0 ⊢
  rw [h0, zero_mul, add_zero]

theorem nested_eval_zero_of_coeff_zero {γ ι S : Type} [CommRing S] (c : γ → S) (t : ι → S) (θ : S)
    (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (h : ∀ k, eval_nested_mv_polynomial c t (P.coeff k) = 0) : eval_polynomial_mv_polynomial c t θ P = 0 := by
  rw [eval_polynomial_mv_polynomial, Polynomial.eval₂_eq_sum_range]
  exact Finset.sum_eq_zero fun k _ => by rw [h k, zero_mul]

end polynomial_coefficient_bound_8

open polynomial_coefficient_bound_8 in
theorem polynomial_coefficient_bound_holds_2 : polynomial_coefficient_bound_8 := by
  intro F γ ι K S _ _ _ _ _ c T Θ W P hT hW stable_subspace_of_commuting_span h_ne_zero_699 hP t θ hθ
  have hR := stable_subspace_of_commuting_span (P %ₘ W) (Polynomial.degree_modByMonic_lt _ hW)
    (by rw [← eval_eq_eval_mod_by_monic _ _ _ W P h_ne_zero_699]; exact hP)
  rw [eval_eq_eval_mod_by_monic _ _ _ W P hθ]
  exact nested_eval_zero_of_coeff_zero _ _ _ _ fun k => nested_eval_zero_under_base_change c hT t (hR k)

end w_arith.Variants_1.FieldPointFunctor.exponential_arithmetic_degree_bound_1
