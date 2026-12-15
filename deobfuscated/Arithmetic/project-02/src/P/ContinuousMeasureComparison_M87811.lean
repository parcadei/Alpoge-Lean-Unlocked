import P.IteratedDerivZeroOfGrowth_M96316

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

theorem continuous_measure_comparison_1 : disjoint_index_blocks_hypothesis := by
  intro k _ rem n m Δ f C hΔ hf hC
  have hd := dense_eval_ne_zero hΔ
  have hS : {ξ ∈ (univ : Set (Space_1 n)) | MvPolynomial.eval ξ Δ ≠ 0} = {ξ | MvPolynomial.eval ξ Δ ≠ 0} := by simp
  have hw : Continuous fun ξ : Space_1 n => C * (1 + exists_bounded_radical_certificate ξ) ^ m :=
    continuous_const.mul ((continuous_const.add continuous_complex_coordinate_function).pow m)
  obtain ⟨g, hg, hgf⟩ := rem n univ (fun ξ => MvPolynomial.eval ξ Δ) f isOpen_univ
    (differentiable_mv_polynomial_eval Δ).differentiableOn (by rw [hS, hd.closure_eq]) (by rwa [hS]) (by
      intro ξ _
      obtain ⟨b, hb⟩ := (isCompact_closedBall ξ 1).bddAbove_image hw.continuousOn
      refine ⟨1, one_pos, ?_⟩
      rw [hS]
      calc ∫⁻ z in ball ξ 1 ∩ {ξ | MvPolynomial.eval ξ Δ ≠ 0}, ‖f z‖ₑ ^ 2
          ≤ ∫⁻ _ in ball ξ 1 ∩ {ξ | MvPolynomial.eval ξ Δ ≠ 0}, ENNReal.ofReal b := by
            refine setLIntegral_mono' (isOpen_ball.inter (is_open_polynomial_nonvanishing Δ)).measurableSet fun z hz => ?_
            rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
            exact ENNReal.ofReal_le_ofReal ((hC z hz.2).trans (hb ⟨z, ball_subset_closedBall hz.1, rfl⟩))
        _ < ⊤ := by
            rw [setLIntegral_const]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
              ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top))
  rw [hS] at hgf
  have hb : ∀ ξ, ‖g ξ‖ ^ 2 ≤ C * (1 + exists_bounded_radical_certificate ξ) ^ m := fun ξ =>
    closure_minimal (t := {ξ | ‖g ξ‖ ^ 2 ≤ C * (1 + exists_bounded_radical_certificate ξ) ^ m})
      (fun z hz => (congrArg (‖·‖ ^ 2) (hgf hz)).trans_le (hC z hz))
      (isClosed_le ((differentiableOn_univ.1 hg).continuous.norm.pow 2) hw) (hd ξ)
  obtain ⟨Q, hQ, h_loc_7537⟩ := AnalyticDerivative_9.polynomial_of_polynomial_growth (k.analytic_ball_subalgebra n univ isOpen_univ |>.1 g hg).1 hb
  exact ⟨Q, hQ, fun ξ hξ => (hgf hξ).symm.trans (h_loc_7537 ξ)⟩

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
