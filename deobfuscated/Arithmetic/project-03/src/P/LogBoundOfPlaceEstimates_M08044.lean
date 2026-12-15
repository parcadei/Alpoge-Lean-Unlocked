import P.FiniteSetLogBound_M62387
import P.LogarithmicScale_M58217
import P.IntegralPolynomialTests_M18430

namespace w_arith.triple_place_condition
open E translated_modular_norm MultivariatePolynomialCoefficients
def logarithmic_partition_size (n m : ℕ) : ℕ := (100 * m ^ 3) ^ (200 * PrimePowerResidues.logarithmic_growth_index_1 n)
def prime_power_level_bound (a k : ℕ) : ℕ := logarithmic_partition_size a (2 * k * ConstantFamily_1.comparisonConstant_1 (a ^ 2) a (20 * k ^ 4))
def log_card_bound (a k : ℕ) : ℕ := (2 * k + 2) ^ (20 * (a + 1) ^ 4)
def prime_level_bound_of_quaternary_bound (F : ℕ → ℕ → ℕ) (a k : ℕ) : ℕ := (F (5 * a ^ 2) (log_card_bound a k) + 1) * log_card_bound a k
def prime_residue_bound_of_binary_bound : ℕ → ℕ → ℕ := Tow_100.recursive_index_bound (prime_level_bound_of_quaternary_bound prime_power_level_bound)
def size (d t : ℕ) : ℕ := blockSize_1 (directional_order ValuationOperatorBounds.dependent_of_analytic_membership ValuationOperatorBounds.level_bound polynomial_complexity_bound_9 d t)
def finite_family_bound_of_bounds (B : ℕ → ℕ → ℕ) (d t : ℕ) : ℕ :=
  theta_conjugation_inverse_matrix F.ideal_complexity_bound d t (B (Tow_100.affine_chart_of_stalk_condition d t) (size d t)) ((B (Tow_100.affine_chart_of_stalk_condition d t) (size d t) + 1) * size d t)
end w_arith.triple_place_condition

noncomputable section
namespace w_arith.triple_place_condition
open E translated_modular_norm Ari_102 Tow_100 MultivariatePolynomialCoefficients E.PrimePowerResidues

def logarithmic_sum_condition : Prop := ∀ {A : DenseRationalPlaceSystem} (d : SubspaceDegree A), d.UniformBoxBounds 2000 → ∀ (n : ℕ) (J t : ℝ) (𝔖 : Finset ℝ), 0 < n →
  10 ^ 6 * ((mem_sup_multiples_iff 2000 n : ℝ) + 1) ^ 3 ≤ t → t ^ logarithmic_growth_index_1 n ≤ J → Real.log J ≤ t → (∀ z ∈ 𝔖, t ^ 2 ≤ z ∧ z ≤ 2 * J) →
  100 * (n : ℝ) * 𝔖.card ≤ t ^ 3 → ∃ S : ThresholdIndexedPath d n, FiniteScaleParameters S (logarithmic_scale n) J t ∧
    ContainsSpecialLinear_1 n (logarithmic_scale n) (logarithmic_scale n * log_growth_index n) S.c₀ J t ∧ S.sizes = 𝔖
def finite_log_condition_2 : Prop := logarithmic_bound_condition_2 → logarithmic_sum_condition
def finite_log_bound_2 : Prop := logarithmic_sum_condition → iteration_bound_condition prime_power_level_bound
def logarithmic_sum_bound : Prop := bounded_period_expansion four_parameter_polynomial_complexity_bound → ∀ F, iteration_bound_condition F → uniform_cardinality_bound finite_atlas_condition (triple_place_condition.prime_level_bound_of_quaternary_bound F)
def finite_log_condition_4 : Prop := finite_family_growth_condition_1 ValuationOperatorBounds.dependent_of_analytic_membership ValuationOperatorBounds.level_bound polynomial_complexity_bound_9 → ∀ B, uniform_cardinality_bound DifferentialHypotheses B →
  ∀ d t : ℕ, AbcStatement_1.EtaleSolution d (1 / (t + 1)) (triple_place_condition.finite_family_bound_of_bounds B d t)
def finite_set_log_bound : Prop := ∀ d t : ℕ, triple_place_condition.finite_family_bound_of_bounds triple_place_condition.prime_residue_bound_of_binary_bound d t < AbcStatement_1.tower_1 2 (5 * 10 ^ 5 * 2 ^ d * (t + 2) - 1)
def finite_log_estimate : Prop := ∀ n A x : ℕ, A < AbcStatement_1.tower_1 2 x → AbcStatement_1.EtaleSolution 1 (1 / (n + 1)) A →
  AbcStatement_1.NaturalInequalityAt_1 (1 / (n + 1)) (AbcStatement_1.tower_1 3 (x + 1) : ℕ)

theorem log_bound_of_place_estimates (hS : bounded_period_expansion four_parameter_polynomial_complexity_bound) (hC : finite_family_growth_condition_1 ValuationOperatorBounds.dependent_of_analytic_membership ValuationOperatorBounds.level_bound polynomial_complexity_bound_9) (hL : logarithmic_bound_condition_2)
    (h₀ : finite_log_condition_2) (h₁ : triple_place_condition.finite_log_bound_2) (h₂ : triple_place_condition.logarithmic_sum_bound) (h₃ : finite_log_condition_1) (h₄ : triple_place_condition.finite_log_condition_4) (h₅ : triple_place_condition.finite_set_log_bound)
    (h₆ : triple_place_condition.finite_log_estimate) (n : ℕ) :
    AbcStatement_1.NaturalInequalityAt_1 (1 / (n + 1)) (AbcStatement_1.tower_1 3 (5 * 10 ^ 5 * 2 ^ 1 * (n + 2) - 1 + 1) : ℕ) :=
  h₆ n _ _ (h₅ 1 n) (h₄ hC _ (h₃ _ (h₂ hS _ (h₁ (h₀ hL)))) 1 n)

end w_arith.triple_place_condition
