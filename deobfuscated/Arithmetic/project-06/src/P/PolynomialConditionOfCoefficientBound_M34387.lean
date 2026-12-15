import P.PolynomialCoefficientBound_M55684
import P.MapEvalNestedMvPolynomial_M23190

noncomputable section
namespace w_arith.Variants_1.FieldPointFunctor.exponential_arithmetic_degree_bound_1
open MvPolynomial w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.CoprimeSumHypotheses.ArithmeticPolynomials_8

theorem polynomial_condition_of_coefficient_bound (hg : polynomial_coefficient_bound_8) : number_field_polynomial_bound_98 := by
  intro F γ σ K _ _ _ _ s r _ _ 𝒮 ρ c e x' h_loc_19482 hT stable_subspace_of_commuting_span h_ne_zero_699 hB hA hρ S' _ _ t ϑ hreg
  obtain ⟨hW, -, eva_108⟩ := hreg
  have hBs : ∀ l : σ ⊕ Fin r, eval_polynomial_mv_polynomial (algebraMap F S' ∘ c) t ϑ 𝒮.B ≠ 0 := fun l h =>
    eva_108 l (by rw [MonicPolynomialSystem.exists_geometric_bound_of_generators, h, div_zero])
  have hx' : (fun l => eval_polynomial_mv_polynomial (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) h_loc_19482 (𝒮.A l) /
      eval_polynomial_mv_polynomial (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) h_loc_19482 𝒮.B) = x' := by
    funext l; rw [← hA l, mul_div_cancel_left₀ _ hB]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have hgen : eval_polynomial_mv_polynomial (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) h_loc_19482 (cyc_100 𝒮.B 𝒮.A (ρ i)) = 0 := by
      rw [cyclotomic_eval_eq_aeval _ _ _ _ _ _ hB, hx', hρ i, mul_zero]
    have h := hg F γ (Fin s) K S' c _ h_loc_19482 𝒮.W _ hT 𝒮.monic stable_subspace_of_commuting_span h_ne_zero_699 hgen t ϑ hW
    rw [cyclotomic_eval_eq_aeval _ _ _ _ _ _ (hBs (.inr i))] at h
    exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (hBs (.inr i)))
  · have hgen : eval_polynomial_mv_polynomial (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) h_loc_19482
        (𝒮.A (.inl (e j)) - 𝒮.B * Polynomial.C (X (.inr j))) = 0 := by
      simp only [eval_polynomial_mv_polynomial, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at hA ⊢
      rw [← hA]; simp [eval_nested_mv_polynomial]
    have h := hg F γ (Fin s) K S' c _ h_loc_19482 𝒮.W _ hT 𝒮.monic stable_subspace_of_commuting_span h_ne_zero_699 hgen t ϑ hW
    simp only [eval_polynomial_mv_polynomial, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at h
    rw [MonicPolynomialSystem.exists_geometric_bound_of_generators, div_eq_iff (hBs (.inl (e j))), eval_polynomial_mv_polynomial, eval_polynomial_mv_polynomial, sub_eq_zero.1 h]
    simp [eval_nested_mv_polynomial, mul_comm]
end w_arith.Variants_1.FieldPointFunctor.exponential_arithmetic_degree_bound_1
