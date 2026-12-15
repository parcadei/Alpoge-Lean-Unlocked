module
public import P.IsScalarMatrix_M39924
public import P.ValuationEvalLePow_M49128
public import P.TranslatedPolynomialEvaluation_M17365

@[expose] public section

namespace Corollaries_1.SubspaceDegree


open Polynomial
open scoped NNReal

theorem monic_polynomial_valuation_bound {K : Type*} [Field K] (v : Valuation K ℝ≥0)
    (Q : Polynomial (MvPolynomial (Fin 2) K)) (hQ : Q.Monic) (x₀ a x₁ : K) (w e M : ℕ) (hw : 0 < w)
    (r : ℝ≥0) (hr : 0 < r) (hr1 : r ≤ 1) (ha : v (a - x₀) ≤ r) (hx : v (x₁ - x₀) ≤ r)
    (hint : ∀ i m, v ((MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C x₀)
      (Q.coeff i)).coeff m) ≤ 1)
    (hei_109 : ∀ i m, (MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C x₀)
      (Q.coeff i)).coeff m ≠ 0 → (Q.natDegree - i) * M ≤ w * m 0 + w * m 1)
    (height_ratio_le : ∀ i, (X - C x₁) ^ ((Q.natDegree - i) * e) ∣ (specialize_bivariate_coeffs_1 (RingHom.id K) Q a).coeff i)
    (y : K) (hy : (specialized_coefficient_polynomial (specialize_bivariate_coeffs_1 (RingHom.id K) Q a) x₁ e).IsRoot y) :
    v y ≤ r ^ ((M : ℝ) / w - e) := by
  have hS : (specialize_bivariate_coeffs_1 (RingHom.id K) Q a).Monic := hQ.map _
  have exists_weighted_homogeneous_monic_relation : (specialize_bivariate_coeffs_1 (RingHom.id K) Q a).natDegree = Q.natDegree := hQ.natDegree_map _
  refine nonarchimedean_specialization_bound v _ hS x₀ x₁ e ((M : ℝ) / w) r hr hr1 hx
    (fun i => exists_weighted_homogeneous_monic_relation ▸ height_ratio_le i) (fun i m => ?_) y hy
  have h := translated_polynomial_evaluation_2 v (Q.coeff i) x₀ a w ((Q.natDegree - i) * M) hw r hr1
    (hint i) (hei_109 i) ha m
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (((Q.natDegree - i) * M : ℕ) : ℝ) / w = ((Q.natDegree - i : ℕ) : ℝ) * ((M : ℝ) / w) := by
    push_cast; ring
  rw [exists_weighted_homogeneous_monic_relation, ← parabolic_lie_automorphism_exp_of_nilpotent_ad]
  simpa only [specialize_bivariate_coeffs_1, coeff_map] using h

end Corollaries_1.SubspaceDegree
