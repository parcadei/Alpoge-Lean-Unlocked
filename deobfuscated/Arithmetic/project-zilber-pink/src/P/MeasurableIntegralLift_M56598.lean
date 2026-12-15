module
public import P.CubicSplittingHeightBounds_M52367
public import P.NumberFieldCoordinateConditions_M14197

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
namespace com_125.FiniteCounting_4
open com_125.analytic_differentiability_condition_24

variable {e : ℝ} {n : ℕ}

section h_arg_14539

variable {A P : ℝ → ℝ} {W : ℝ → ℕ → ℝ}

theorem measurable_threshold_sequence (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => analytic_differentiability_condition_24.T e (A μ) (P μ) (W μ) i := by
  induction i with
  | zero =>
    simp only [analytic_differentiability_condition_24.T, analytic_differentiability_condition_24.absolute_constant]
    exact (measurable_const.min ((measurable_const.sub hA).add hP)).min
      (((hW 0).add_const _).sub_const _)
  | succ i ih =>
    simp only [analytic_differentiability_condition_24.T]
    exact measurable_const.max ((ih.min (((hW _).add_const _).sub_const _)).min
      (((ih.add (hW i)).add (hW _)).sub_const _))

theorem measurable_integral_lift (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => analytic_differentiability_condition_24.exists_integral_lift_of_integer e (A μ) (P μ) (W μ) i := by
  have hT : Measurable fun μ => analytic_differentiability_condition_24.T e (A μ) (P μ) (W μ) i := measurable_threshold_sequence hA hP hW i
  unfold analytic_differentiability_condition_24.exists_integral_lift_of_integer
  exact Measurable.ite (measurableSet_lt (hA.sub hP) hT) hT (hT.min hP)

theorem measurable_quotient_profile (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => analytic_differentiability_condition_24.q e (A μ) (P μ) (W μ) n i := by
  unfold analytic_differentiability_condition_24.q
  exact (measurable_integral_lift hA hP hW i).add
    (Finset.measurable_sum _ fun l _ => (measurable_threshold_sequence hA hP hW l).add (measurable_integral_lift hA hP hW l))

theorem measurable_profile_sequence (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => analytic_differentiability_condition_24.p e (A μ) (P μ) (W μ) n i := by
  unfold analytic_differentiability_condition_24.p analytic_differentiability_condition_24.local_component_lifting
  exact (measurable_quotient_profile hA hP hW i).add ((measurable_threshold_sequence hA hP hW i).sub (measurable_integral_lift hA hP hW i))

theorem measurable_auxiliary_coefficient (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => analytic_differentiability_condition_24.a' e (A μ) (P μ) (W μ) n i := by
  unfold analytic_differentiability_condition_24.a'
  exact ((hW i).add_const 1).add (measurable_quotient_profile hA hP hW i)

theorem measurable_coefficient_profile (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => analytic_differentiability_condition_24.c' e (A μ) (P μ) (W μ) n i := by
  unfold analytic_differentiability_condition_24.c'
  exact (hW i).add (measurable_profile_sequence hA hP hW i)

theorem measurable_running_minimum (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => analytic_differentiability_condition_24.running_minimum e (A μ) (P μ) (W μ) n i := by
  cases i with
  | zero =>
    simp only [analytic_differentiability_condition_24.running_minimum]
    exact measurable_auxiliary_coefficient hA hP hW 0
  | succ i =>
    simp only [analytic_differentiability_condition_24.running_minimum, analytic_differentiability_condition_24.mul_volume_ball_le_lintegral_of_circle_average]
    exact (measurable_auxiliary_coefficient hA hP hW _).min (((measurable_auxiliary_coefficient hA hP hW _).add (measurable_coefficient_profile hA hP hW i)).div_const 2)

theorem measurable_siegel_family (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => analytic_differentiability_condition_24.evaluate_siegel_family e (A μ) (P μ) (W μ) n i := by
  unfold analytic_differentiability_condition_24.evaluate_siegel_family analytic_differentiability_condition_24.mul_volume_ball_le_lintegral_of_circle_average
  exact (measurable_coefficient_profile hA hP hW i).max (((measurable_auxiliary_coefficient hA hP hW _).add (measurable_coefficient_profile hA hP hW i)).div_const 2)

theorem pointwise_polynomial_bound (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => analytic_differentiability_condition_24.variable_degree_and_coeff_sum_le e (A μ) (P μ) (W μ) i := by
  unfold analytic_differentiability_condition_24.variable_degree_and_coeff_sum_le RealMeasure_1.function_adjusted_bound RealMeasure_1.weighted_sequence_term analytic_differentiability_condition_24.recursive_weight_bound
  exact (((((Measurable.ite (MeasurableSet.const (i = 0))
    ((hW 0).add ((((hA.const_mul 2).sub_const 1).sub (hP.const_mul 2)).max measurable_const))
    (hW (i - 1))).add (hW i)).div_const 2).sub_const e).max measurable_const)

theorem measurable_index_weight (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => analytic_differentiability_condition_24.index_weight e (A μ) (P μ) (W μ) n i := by
  have hb : Measurable fun μ => analytic_differentiability_condition_24.variable_degree_and_coeff_sum_le e (A μ) (P μ) (W μ) i := pointwise_polynomial_bound hA hP hW i
  unfold analytic_differentiability_condition_24.index_weight
  exact ((measurable_profile_sequence hA hP hW i).add hb).add (measurable_integral_lift hA hP hW i)

theorem measurable_secondary_index_weight (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => analytic_differentiability_condition_24.index_weight_2 e (A μ) (P μ) (W μ) n i := by
  have hb : Measurable fun μ => analytic_differentiability_condition_24.index_scale e (W μ) i := by
    unfold analytic_differentiability_condition_24.index_scale RealMeasure_1.adjusted_scale_bound
    exact ((((hW i).add (hW (i + 1))).div_const 2).sub_const e).max measurable_const
  unfold analytic_differentiability_condition_24.index_weight_2
  exact ((measurable_quotient_profile hA hP hW i).add hb).sub (measurable_integral_lift hA hP hW i)

end h_arg_14539

end com_125.FiniteCounting_4
