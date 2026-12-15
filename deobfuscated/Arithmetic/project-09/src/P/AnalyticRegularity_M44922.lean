import Mathlib
import P.SubstitutionOfIntegralPolynomialTests_M61363
import P.ContDiffPolynomialEval_M13091
import P.SecondDerivativeSmulNormSq_M20048
import P.TotalDegreePderivLeOfLeSucc_M46207
import P.IntegralPolarCoordinates_M93688
import P.EvalSmulOfHomogeneousTernary_M18110
import P.ExistsTorsionScalarTranslate_M38518

open MeasureTheory Metric Set MvPolynomial
open scoped ContDiff
open w_arith.Hyperbolic_1.analytic_map_regularity.PolynomialMeasure_9 w_arith.Hyperbolic_1.analytic_map_regularity.EuclideanExtrema
  w_arith.Hyperbolic_1.analytic_map_regularity.PolynomialMeasure_2 w_arith.Hyperbolic_1.analytic_map_regularity.EuclideanIntegration
  w_arith.Hyperbolic_1.analytic_map_regularity.HomogeneousDerivatives w_arith.Hyperbolic_1.analytic_map_regularity.ContinuousPushforward

namespace w_arith.Hyperbolic_1

theorem analytic_regularity_2 : analytic_map_regularity := by
  intro d w b hw hb hsub
  have hB0 : volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ 0 := (measure_ball_pos _ _ one_pos).ne'
  have hBt : volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ ⊤ := measure_ball_lt_top.ne
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hconst : ∀ y : EuclideanSpace ℝ (Fin 0), w y = w 0 := fun y => by rw [Subsingleton.elim y 0]
    simp only [hconst]
    rw [setAverage_const hB0 hBt]
  rw [setAverage_eq, smul_eq_mul, le_inv_mul_iff₀ (by rw [measureReal_def]; exact ENNReal.toReal_pos hB0 hBt)]
  refine polynomial_test_on_closed_ball w hw hb fun P hP => ?_
  have hPc := (cont_diff_polynomial_eval_2 P).continuous
  have hint : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) => eval (fun i => y i) P) (ball 0 1) :=
    hPc.continuousOn.integrableOn_compact (isCompact_closedBall 0 1) |>.mono_set ball_subset_closedBall
  have hsplit : ∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) 1, eval (fun i => y i) P =
      (∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) 1, (eval (fun i => y i) P - w 0)) +
        w 0 * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    rw [integral_sub hint (integrableOn_const hBt), setIntegral_const, smul_eq_mul]; ring
  rw [hsplit, mul_comm (volume.real _)]
  refine le_add_of_nonneg_left ?_
  rw [integral_unit_ball_polar hd (fun y => eval (fun i => y i) P - w 0)
    (hPc.sub continuous_const)]
  refine setIntegral_nonneg measurableSet_Ioo fun t ht => mul_nonneg (pow_nonneg ht.1.le _) ?_
  obtain ⟨h, hh, h_mem_8⟩ := exists_harmonic_polynomial_on_sphere hd P ht.1
  have hS : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      t • x.1 ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) t := by
    intro x; simp [norm_smul, abs_of_pos ht.1]
  have hcmp : w 0 ≤ eval (fun i => (0 : EuclideanSpace ℝ (Fin d)) i) h :=
    smooth_test_function_ball hd w _ ht.1
      (hw.mono (closedBall_subset_closedBall ht.2.le))
      (fun y hy => hsub y (ball_subset_ball ht.2.le hy)) (cont_diff_polynomial_eval_2 h)
      (fun y => by rw [second_derivative_eval_single, hh, map_zero])
      (fun y hy => by
        rw [h_mem_8 y hy]
        exact hP y (sphere_subset_closedBall.trans (closedBall_subset_closedBall ht.2.le) hy))
      0 (mem_closedBall_self ht.1.le)
  have hcont : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
      eval (fun i => (t • x.1) i) h :=
    (cont_diff_polynomial_eval_2 h).continuous.comp (continuous_subtype_val.const_smul t)
  have hI : Integrable (fun x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 => eval (fun i => (t • x.1) i) h)
      volume.toSphere :=
    (hcont.continuousOn.integrableOn_compact isCompact_univ).integrable_of_forall_notMem_eq_zero
      (fun x hx => absurd (mem_univ x) hx)
  have heq : ∫ x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (fun y => eval (fun i => y i) P - w 0) (t • x.1) ∂volume.toSphere =
      (volume.toSphere : Measure (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)).real univ *
        (eval 0 h - w 0) := by
    calc _ = ∫ x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (eval (fun i => (t • x.1) i) h - w 0) ∂volume.toSphere :=
          integral_congr_ae (ae_of_all _ fun x => by simp only [h_mem_8 _ (hS x)])
      _ = _ := by
          rw [integral_sub hI (integrable_const _), spherical_mean_scaled_harmonic hd h hh t,
            integral_const, smul_eq_mul]
          ring
  rw [heq]
  exact mul_nonneg measureReal_nonneg (sub_nonneg.2 (by simpa using hcmp))

end w_arith.Hyperbolic_1
