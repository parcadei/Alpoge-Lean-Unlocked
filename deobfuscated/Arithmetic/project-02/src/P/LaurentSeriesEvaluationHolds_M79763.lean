import P.ModelLiftingPrinciples_M49747
import P.LaurentEvalMul_M47489
import P.TendstoScaledLaurentSeries_M86612
import P.DifferentiableLaurentEval_M95102
import P.NormRootLeDegreeMul_M79698

noncomputable section

open scoped LaurentSeries
open Metric Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.DifferentialExactness

open w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.DifferentialIntegration.archimedean_height_hypothesis IntegerSet
open DifferentialIntegration.laurent_series_evaluation.ComplexSeriesDerivative DifferentialIntegration.laurent_series_evaluation.DifferentiableContinuity_1

private def disc_evaluation (s : ℂ) : laurent_subalgebra →ₐ[ℂ] ℂ :=
  if h : s ≠ 0 ∧ ‖s‖ < 1 then affine_point_eval s h.1 h.2 else affine_point_eval (1 / 2) (by norm_num) (by norm_num)

private lemma disk_eval_eq_series {s : ℂ} (hs : s ∈ ball (0 : ℂ) 1 \ {0}) (y : laurent_subalgebra) :
    disc_evaluation s y = eval_nested_mv_polynomial y.1 s := by
  have h : s ≠ 0 ∧ ‖s‖ < 1 := ⟨hs.2, mem_ball_zero_iff.mp hs.1⟩
  simp [disc_evaluation, h.1, h.2, affine_eval_eq_nested]

theorem laurent_series_evaluation_holds : laurent_series_evaluation := by
  refine ⟨laurent_subalgebra, disc_evaluation, fun f hf => laurent_condition_of_coeff_norm_le_one f hf,
    fun f hf ⟨c, hc, hc0, hcf⟩ => mem_laurent_subalgebra_of_mul hf hc hc0 hcf, fun f => ?_⟩
  have hopen : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  refine ⟨fun s hs => ?_, ?_, fun eq_zero_of_rat_mul_integral => ?_, fun hneg => ?_⟩
  · rw [disk_eval_eq_series hs]
    exact (f.2 s hs.2 (mem_ball_zero_iff.mp hs.1)).of_norm.hasSum
  · refine ⟨⟨LaurentSeries.derivative ℂ f.1, fun s hs hs1 => ComplexDifferential.laurent_eval_of_summable f.2 hs hs1⟩,
      rfl, fun s hs => ?_⟩
    rw [disk_eval_eq_series hs]
    have hd := ComplexDifferential.has_deriv_at_laurent_series f.2 hs.2 (mem_ball_zero_iff.mp hs.1)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hs] with t ht
    exact disk_eval_eq_series ht f
  · have eva_108 : f.1 ≠ 0 := fun h => eq_zero_of_rat_mul_integral (Subtype.ext h)
    refine (countable_eval_zeros f.2 eva_108).mono ?_
    rintro s ⟨hs, hs0⟩
    refine ⟨hs, ?_⟩
    rw [← disk_eval_eq_series hs f]
    exact hs0
  · refine (differentiable_on_eval_update f.2 hneg).congr fun s hs => ?_
    by_cases h0 : s = 0
    · subst h0
      simp
    · rw [Function.update_of_ne h0, Function.update_of_ne h0]
      exact disk_eval_eq_series ⟨hs, h0⟩ f

end w_arith.PolynomialLinearAlgebra_1.DifferentialExactness
