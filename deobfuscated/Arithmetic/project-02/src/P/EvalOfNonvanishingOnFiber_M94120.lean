import P.ExistsLocalEvaluationCharts_M18942
import P.TangentMinorCrossIdentity_M22012

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

namespace PolynomialMeasure_4

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : BoundaryClosedFlags X n}

theorem eval_of_nonvanishing_on_fiber (sh : extend_family_off_zero_locus) (li : Liouville) (hU : U.radial_contraction_condition) {f : X → ℂ} (hf : U.is_differentiable_function f) :
    ∃ (Q : MvPolynomial (Fin n) ℂ) (a : ℕ), ∃ C > (0 : ℝ),
      (∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 → (∀ x ∈ U.exists_nearby_value_with_bounded_finset ξ, f x ≠ 0) → MvPolynomial.eval ξ Q ≠ 0) ∧
      ∀ x ∈ U.Ω, tangent_minor_cross_identity U.Δ (U.p x) ^ a * ‖MvPolynomial.eval (U.p x) Q‖ ≤ C * ‖f x‖ := by
  obtain ⟨integral_of_derivation_valuation_bounds, a, C₀, hC₀⟩ := hf
  set m := a * (U.Δ.totalDegree + 1)
  set F : X → ℂ := fun x => MvPolynomial.eval (U.p x) U.Δ ^ a * f x with hF
  have hC : (1 : ℝ) ≤ max C₀ 1 := le_max_right _ _
  set C := max C₀ 1
  have h_le_3971 : ∀ x ∈ U.Ω, ‖F x‖ ≤ C * (1 + exists_bounded_radical_certificate (U.p x)) ^ m := fun x hx => by
    rw [hF, norm_mul, norm_pow]
    exact (hC₀ x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_pos (one_add_radical_bound_pos _) _).le)
  obtain ⟨Q, hQ⟩ := exists_polynomial_of_fiber_product sh li hU (differentiable_point_germ_mul_1 (differentiable_germ_pow_1 (differentiable_germ_eval U.Δ) a) integral_of_derivation_valuation_bounds) h_le_3971
  obtain ⟨C', hC', hΔ⟩ := exists_polynomial_norm_bound U.Δ
  obtain ⟨K, hK, h_le_1590⟩ := exists_uniform_weighted_radical_bound U.Δ
  refine ⟨Q, m * U.finrank_adjoin_le_card_of_galois_labels + U.Δ.totalDegree * a, K ^ (m * U.finrank_adjoin_le_card_of_galois_labels + U.Δ.totalDegree * a) * (C ^ U.finrank_adjoin_le_card_of_galois_labels * C' ^ a),
    by positivity, fun ξ hξ eva_108 => ?_, fun x hx => ?_⟩
  · obtain ⟨r, hr, σ, -, -, hb⟩ := exists_local_evaluation_charts sh hU hξ
    have hbij := hb ξ (mem_ball_self hr)
    rw [← hQ ξ hξ, finprod_eq_prod_of_bij_on hbij]
    refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    have hi := hbij.mapsTo (mem_univ i)
    exact mul_ne_zero (pow_ne_zero _ (hU.2.1 _ hi.1)) (eva_108 _ hi)
  · have hξ := hU.2.1 x hx
    obtain ⟨r, hr, σ, -, -, hb⟩ := exists_local_evaluation_charts sh hU hξ
    have hbij := hb _ (mem_ball_self hr)
    obtain ⟨j, -, hj⟩ := hbij.surjOn (show x ∈ U.exists_nearby_value_with_bounded_finset (U.p x) from ⟨hx, rfl⟩)
    set T := 1 + exists_bounded_radical_certificate (U.p x)
    have hT : 1 ≤ T := one_le_one_add_radical_bound _
    have hB : 1 ≤ C * T ^ m := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hT)
    have h_mem_588 : ∏ i ∈ Finset.univ.erase j, ‖F (σ i (U.p x))‖ ≤ (C * T ^ m) ^ U.finrank_adjoin_le_card_of_galois_labels := by
      refine (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (g := fun _ => C * T ^ m) fun i _ => ?_).trans ?_
      · have hi := hbij.mapsTo (mem_univ i)
        have := h_le_3971 _ hi.1
        rwa [show U.p (σ i (U.p x)) = U.p x from hi.2] at this
      · rw [Finset.prod_const]
        exact pow_le_pow_right₀ hB ((Finset.card_le_univ _).trans (Fintype.card_fin _).le)
    have h_mem_608 : ‖MvPolynomial.eval (U.p x) Q‖ ≤ (C' * T ^ U.Δ.totalDegree) ^ a * ‖f x‖ * (C * T ^ m) ^ U.finrank_adjoin_le_card_of_galois_labels := by
      rw [← hQ _ hξ, finprod_eq_prod_of_bij_on hbij, norm_prod,
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), show σ j (U.p x) = x from hj]
      refine mul_le_mul ?_ h_mem_588 (Finset.prod_nonneg fun i _ => norm_nonneg _) (by positivity)
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hΔ _) _) (norm_nonneg _)
    have hρ := shifted_ratio_nonneg U.Δ (U.p x)
    calc tangent_minor_cross_identity U.Δ (U.p x) ^ (m * U.finrank_adjoin_le_card_of_galois_labels + U.Δ.totalDegree * a) * ‖MvPolynomial.eval (U.p x) Q‖
        ≤ tangent_minor_cross_identity U.Δ (U.p x) ^ (m * U.finrank_adjoin_le_card_of_galois_labels + U.Δ.totalDegree * a) *
          ((C' * T ^ U.Δ.totalDegree) ^ a * ‖f x‖ * (C * T ^ m) ^ U.finrank_adjoin_le_card_of_galois_labels) :=
          mul_le_mul_of_nonneg_left h_mem_608 (pow_nonneg hρ _)
      _ = (tangent_minor_cross_identity U.Δ (U.p x) * T) ^ (m * U.finrank_adjoin_le_card_of_galois_labels + U.Δ.totalDegree * a) * (C ^ U.finrank_adjoin_le_card_of_galois_labels * C' ^ a * ‖f x‖) := by
          simp only [mul_pow, pow_add, pow_mul]; ring
      _ ≤ K ^ (m * U.finrank_adjoin_le_card_of_galois_labels + U.Δ.totalDegree * a) * (C ^ U.finrank_adjoin_le_card_of_galois_labels * C' ^ a * ‖f x‖) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (h_le_1590 _) _) (by positivity)
      _ = _ := by ring

end PolynomialMeasure_4

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
