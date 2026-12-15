module
public import P.ExistsAevalCompatibleSpecialization_M56185
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import P.RingWeightNonneg_M37170

@[expose] public section

noncomputable section
namespace com_125.RealMeasure_1

theorem auxiliary_parameter_nonneg (γ e : ℝ) (N i : ℕ) : 0 ≤ exists_uniform_auxiliary_parameters γ e N i :=
  ArithmeticHypotheses.auxiliary_parameter_nonneg γ e N i

theorem auxiliary_parameters_antitone {γ e : ℝ} (he : 0 ≤ e) (N : ℕ) : Antitone (exists_uniform_auxiliary_parameters γ e N) :=
  ArithmeticHypotheses.auxiliary_parameters_antitone he N

theorem auxiliary_parameter_le_succ_add_1 {γ e : ℝ} (he : 0 ≤ e) (N i : ℕ) : exists_uniform_auxiliary_parameters γ e N i ≤ exists_uniform_auxiliary_parameters γ e N (i + 1) + max γ 0 :=
  ArithmeticHypotheses.auxiliary_parameter_le_succ_add_1 he N i

theorem auxiliary_parameter_le_quarter_1 {γ e : ℝ} (hγ : γ ≤ 1) (he : 0 ≤ e) (N i : ℕ) : exists_uniform_auxiliary_parameters γ e N i ≤ N / 4 :=
  ArithmeticHypotheses.auxiliary_parameter_le_quarter_1 hγ he N i

theorem auxiliary_parameters_eq_zero_1 {γ e : ℝ} (hγ : γ ≤ 0) (he : 0 ≤ e) (N : ℕ) : exists_uniform_auxiliary_parameters γ e N = 0 :=
  ArithmeticHypotheses.auxiliary_parameters_eq_zero_1 hγ he N

theorem measurable_auxiliary_parameter {γ : ℝ → ℝ} (hγ : Measurable γ) (e : ℝ) (N i : ℕ) :
    Measurable fun μ => exists_uniform_auxiliary_parameters (γ μ) e N i :=
  ArithmeticHypotheses.measurable_auxiliary_parameter hγ e N i

theorem auxiliary_parameter_bounds_1 {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 ≤ e) (N i : ℕ) :
    γ * exists_uniform_auxiliary_parameters 1 0 N i - e * N ≤ exists_uniform_auxiliary_parameters γ e N i ∧ exists_uniform_auxiliary_parameters γ e N i ≤ γ * exists_uniform_auxiliary_parameters 1 0 N i :=
  ArithmeticHypotheses.auxiliary_parameter_bounds_1 hγ he N i

theorem half_le_auxiliary_parameter_difference (j : ℕ) {i : ℕ} (hi : i < j) :
    1 / 2 ≤ exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) i - exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) (i + 1) :=
  ArithmeticHypotheses.half_le_auxiliary_parameter_difference j hi

theorem auxiliary_parameter_lipschitz {γ γ' e : ℝ} (he : 0 ≤ e) (N i : ℕ) :
    |exists_uniform_auxiliary_parameters γ e N i - exists_uniform_auxiliary_parameters γ' e N i| ≤ N / 4 * |max γ 0 - max γ' 0| :=
  ArithmeticHypotheses.auxiliary_parameter_lipschitz he N i

end com_125.RealMeasure_1
