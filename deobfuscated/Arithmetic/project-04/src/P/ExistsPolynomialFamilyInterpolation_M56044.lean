import P.ExistsLocalEvaluationCharts_M18942

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

namespace MvPolynomialMeasure

theorem exists_polynomial_family_interpolation {n d : ℕ} {S : Set (Space_1 n)} {F : Space_1 n → ℂ → ℂ}
    (hF : ∀ ξ ∈ S, ∃ y : Fin d → ℂ, ∀ s, F ξ s = ∏ i, (s - y i))
    (hQ : ∀ s, ∃ Q : MvPolynomial (Fin n) ℂ, ∀ ξ ∈ S, F ξ s = MvPolynomial.eval ξ Q) :
    ∃ P : Polynomial (MvPolynomial (Fin n) ℂ), ∀ ξ ∈ S, ∀ s, P.eval₂ (MvPolynomial.eval ξ) s = F ξ s := by
  classical
  choose Q hQ using hQ
  set v : Fin (d + 1) → ℂ := fun j => (j : ℕ)
  have wed_100 : Set.InjOn v (Finset.univ : Finset (Fin (d + 1))) := fun i _ j _ h =>
    Fin.ext (Nat.cast_injective (R := ℂ) h)
  refine ⟨∑ j, Polynomial.C (Q (v j)) * (Lagrange.basis Finset.univ v j).map MvPolynomial.C, fun ξ hξ s => ?_⟩
  obtain ⟨y, hy⟩ := hF ξ hξ
  set G : Polynomial ℂ := ∏ i, (Polynomial.X - Polynomial.C (y i)) with hG
  have h_loc_10555 : ∀ t, G.eval t = F ξ t := fun t => by simp [hG, hy, Polynomial.eval_prod]
  have exists_weighted_homogeneous_monic_relation : G.degree < (Finset.univ : Finset (Fin (d + 1))).card := by
    rw [hG, Polynomial.degree_prod]
    simp only [Polynomial.degree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one]
    exact_mod_cast Nat.lt_succ_self d
  have hC : (MvPolynomial.eval ξ).comp MvPolynomial.C = RingHom.id ℂ := RingHom.ext fun c => by simp
  rw [← h_loc_10555 s, Lagrange.eq_interpolate wed_100 exists_weighted_homogeneous_monic_relation, Lagrange.interpolate_apply, Polynomial.eval₂_finsetSum,
    Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_map, hC, Polynomial.eval₂_id, Polynomial.eval_mul,
    Polynomial.eval_C, h_loc_10555, hQ _ ξ hξ]

end MvPolynomialMeasure

theorem polynomial_measure_derivative_property : analytic_derivative_condition_91 := by
  intro sh li n X _ U hU
  refine ⟨differentiable_polynomial_eval_2, fun f g hf hg => ⟨is_differentiable_function_add hf hg, admissible_mul_discriminant hf hg⟩, fun f g => differentiable_congr_on,
    fun f hf => ?_⟩
  obtain ⟨integral_of_derivation_valuation_bounds, a, C, hC⟩ := hf
  refine ⟨a, MvPolynomialMeasure.exists_polynomial_family_interpolation (d := U.finrank_adjoin_le_card_of_galois_labels) (S := {ξ | MvPolynomial.eval ξ U.Δ ≠ 0})
    (F := fun ξ s => ∏ᶠ x ∈ U.exists_nearby_value_with_bounded_finset ξ, (s - MvPolynomial.eval ξ U.Δ ^ a * f x)) (fun ξ hξ => ?_) fun s => ?_⟩
  · obtain ⟨r, hr, σ, -, -, hσ⟩ := exists_local_evaluation_charts sh hU hξ
    exact ⟨fun i => MvPolynomial.eval ξ U.Δ ^ a * f (σ i ξ), fun s =>
      finprod_eq_prod_of_bij_on (hσ ξ (mem_ball_self hr)) _⟩
  · obtain ⟨Q, hQ⟩ := exists_polynomial_of_fiber_product sh li hU
      (f := fun x => s - MvPolynomial.eval (U.p x) U.Δ ^ a * f x)
      (differentiable_point_germ_sub (differentiable_point_germ_const s) (differentiable_point_germ_mul_1 (differentiable_germ_pow_1 (differentiable_germ_eval U.Δ) a) integral_of_derivation_valuation_bounds)) (m := a * (U.Δ.totalDegree + 1))
      (C := ‖s‖ + C) fun x hx => by
        have h₁ : 1 ≤ (1 + exists_bounded_radical_certificate (U.p x)) ^ (a * (U.Δ.totalDegree + 1)) := one_le_pow₀ (one_le_one_add_radical_bound _)
        have h₂ := hC x hx
        have h₃ := norm_sub_le s (MvPolynomial.eval (U.p x) U.Δ ^ a * f x)
        rw [norm_mul, norm_pow] at h₃
        nlinarith [norm_nonneg s]
    refine ⟨Q, fun ξ hξ => (finprod_mem_congr rfl fun x hx => ?_).trans (hQ ξ hξ)⟩
    rw [show U.p x = ξ from hx.2]

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
