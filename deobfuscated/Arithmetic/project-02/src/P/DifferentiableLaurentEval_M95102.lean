import P.LaurentEvalMul_M47489
import P.TendstoScaledLaurentSeries_M86612
import P.SiegelEvaluationRelation_M99649

noncomputable section

open scoped LaurentSeries
open Metric Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.DifferentialExactness.DifferentialIntegration.laurent_series_evaluation.ComplexSeriesDerivative

open w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.DifferentialIntegration.archimedean_height_hypothesis IntegerSet

theorem eventually_ne_zero_of_laurent {y : ℂ⸨X⸩} (hy : y ∈ laurent_subalgebra) (hy0 : y ≠ 0) :
    ∃ ε > 0, ∀ s : ℂ, s ≠ 0 → ‖s‖ < ε → eval_nested_mv_polynomial y s ≠ 0 := by
  have hk : ∀ n < y.order, y.coeff n = 0 := fun n hn => HahnSeries.coeff_eq_zero_of_lt_order hn
  have hT := ComplexDifferential.tendsto_scaled_laurent_series hy y.order hk
  have exi_115 := hT.eventually_ne
    (HahnSeries.coeff_orderTop_ne (HahnSeries.order_eq_orderTop_of_ne_zero hy0).symm)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at exi_115
  obtain ⟨ε, hε, eva_108⟩ := exi_115
  refine ⟨ε, hε, fun s hs h_lt_263 h => ?_⟩
  have := eva_108 (by rwa [dist_zero_right]) hs
  exact this (by rw [show (∑' n : ℤ, y.coeff n * s ^ n) = eval_nested_mv_polynomial y s from rfl, h, zero_mul])

theorem eq_zero_of_eval_vanishes {y : ℂ⸨X⸩} (hy : y ∈ laurent_subalgebra) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ s : ℂ, s ≠ 0 → ‖s‖ < ε → eval_nested_mv_polynomial y s = 0) : y = 0 := by
  by_contra hy0
  obtain ⟨δ, hδ, eva_108⟩ := eventually_ne_zero_of_laurent hy hy0
  set t : ℝ := min ε δ / 2 with ht
  have exc_101 : 0 < t := by positivity
  have h_loc_7013 : t < ε := by have := min_le_left ε δ; linarith
  have h_lt_1323 : t < δ := by have := min_le_right ε δ; linarith
  have polynomial_criterion_of_level_bounds : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg exc_101.le]
  have hs0 : (t : ℂ) ≠ 0 := by exact_mod_cast exc_101.ne'
  exact eva_108 t hs0 (by rw [polynomial_criterion_of_level_bounds]; exact h_lt_1323) (h t hs0 (by rw [polynomial_criterion_of_level_bounds]; exact h_loc_7013))

theorem differentiable_laurent_eval {y : ℂ⸨X⸩} (hy : y ∈ laurent_subalgebra) :
    DifferentiableOn ℂ (eval_nested_mv_polynomial y) (ball 0 1 \ {0}) := fun _ hs =>
  (ComplexDifferential.has_deriv_at_laurent_series hy hs.2
    (mem_ball_zero_iff.mp hs.1)).differentiableAt.differentiableWithinAt

theorem countable_eval_zeros {y : ℂ⸨X⸩} (hy : y ∈ laurent_subalgebra) (hy0 : y ≠ 0) :
    {s ∈ ball (0 : ℂ) 1 \ {0} | eval_nested_mv_polynomial y s = 0}.Countable := by
  have hiso := AnalyticDifferentiation_3.siegel_evaluation_relation one_pos (differentiable_laurent_eval hy)
    (eventually_ne_zero_of_laurent hy hy0)
  have hc := AnalyticDifferentiation_3.countable_ball_inter_discrete (r := 1) (S := {t | eval_nested_mv_polynomial y t = 0})
    fun s hs => hiso s hs
  refine hc.mono ?_
  intro s hs
  exact ⟨hs.1.1, hs.2⟩

theorem differentiable_on_eval_update {y : ℂ⸨X⸩} (hy : y ∈ laurent_subalgebra)
    (h0 : ∀ n < 0, y.coeff n = 0) :
    DifferentiableOn ℂ (Function.update (eval_nested_mv_polynomial y) 0 (y.coeff 0)) (ball 0 1) := by
  have hT : Tendsto (eval_nested_mv_polynomial y) (𝓝[≠] 0) (𝓝 (y.coeff 0)) := by
    have := ComplexDifferential.tendsto_scaled_laurent_series hy 0 h0
    simp only [neg_zero, zpow_zero, mul_one] at this
    exact this
  have hS : ∀ s ∈ ball (0 : ℂ) 1, ∃ ε > 0, ∀ t ∈ ball s ε, t ≠ s → t ∉ ({0} : Set ℂ) := by
    intro s _
    by_cases hs : s = 0
    · exact ⟨1, one_pos, fun t _ polynomial_criterion_of_level_bounds => by rw [hs] at polynomial_criterion_of_level_bounds; exact polynomial_criterion_of_level_bounds⟩
    · refine ⟨‖s‖, norm_pos_iff.mpr hs, fun t ht _ h_loc_7232 => ?_⟩
      rw [Set.mem_singleton_iff] at h_loc_7232
      rw [h_loc_7232, mem_ball, dist_zero_left] at ht
      exact lt_irrefl _ ht
  have hb : ∀ s ∈ ball (0 : ℂ) 1 ∩ {0}, ∃ ε > 0, ∃ C, ∀ t ∈ ball s ε, t ≠ s → ‖eval_nested_mv_polynomial y t‖ ≤ C := by
    rintro s ⟨-, hs⟩
    rw [Set.mem_singleton_iff] at hs
    subst hs
    have exi_115 := hT.norm.eventually (gt_mem_nhds (lt_add_one ‖y.coeff 0‖))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at exi_115
    obtain ⟨ε, hε, hle⟩ := exi_115
    exact ⟨ε, hε, ‖y.coeff 0‖ + 1, fun t ht polynomial_criterion_of_level_bounds => (hle ht polynomial_criterion_of_level_bounds).le⟩
  obtain ⟨g, hg, hgf⟩ := AnalyticDifferentiation_3.removable_singularities_of_local_bound hS
    (differentiable_laurent_eval hy) hb
  have hg0 : g 0 = y.coeff 0 := by
    have hc : Tendsto g (𝓝[≠] 0) (𝓝 (g 0)) :=
      ((hg 0 (mem_ball_self one_pos)).continuousWithinAt.continuousAt
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))).tendsto.mono_left nhdsWithin_le_nhds
    have heq : eval_nested_mv_polynomial y =ᶠ[𝓝[≠] 0] g := by
      filter_upwards [inter_mem_nhdsWithin _ (ball_mem_nhds (0 : ℂ) one_pos), self_mem_nhdsWithin]
        with t ht h_loc_7232
      exact (hgf t ⟨ht.2, h_loc_7232⟩).symm
    exact tendsto_nhds_unique hc (hT.congr' heq)
  refine hg.congr fun s hs => ?_
  by_cases hs0 : s = 0
  · subst hs0
    rw [Function.update_self, hg0]
  · rw [Function.update_of_ne hs0]
    exact (hgf s ⟨hs, hs0⟩).symm

end w_arith.PolynomialLinearAlgebra_1.DifferentialExactness.DifferentialIntegration.laurent_series_evaluation.ComplexSeriesDerivative
