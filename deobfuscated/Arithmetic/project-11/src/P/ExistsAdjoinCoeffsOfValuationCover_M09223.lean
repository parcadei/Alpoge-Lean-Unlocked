import P.Place_M41697
import P.ConstantH_M44363
import P.Tower_M26075
import P.ExponentGrowth_M14770
import P.PrimeIndexCountEqCard_M04007
import P.FilteredSpanBound_M60705
import P.PolynomialAtlasHypotheses_M38138
import P.AdBracketEigenvalueAdd_M17587
import P.ModularPrimeConditionHolds_M78325
import P.SixteenMulPowLe_M15264
import P.PrimeModularRelation_M28769
import P.FiniteResidueCriterion_M33051
import P.PrimeResidueClassTheorem_M68042
import P.TotalDegreeConstAndCoeffLe_M28530
import P.LiftMonoBounds_M40786
import P.IntegralPolynomialTests_M18430

namespace w_arith.weighted_order_bound
open E
def log_card_bound (a s n k : ℕ) : ℕ := (2 * k + 2) ^ ((4 * s + 14) * ((2 * s + 3) * a * n) + 10 * (s + 2))
def recursive_index_bound (F : ℕ → ℕ → ℕ → ℕ → ℕ) (a s n k : ℕ) : ℕ :=
  (10 ^ 4 * k ^ 8 * (F ((4 * s + 2) * a) s n (1000 * k ^ 8) + 1)) ^ 2

def log_index (j : ℕ) : ℕ := 4 * j - j / 11 - 2
def depth (j : ℕ) : ℕ := 2 ^ log_index j
def fiber_count_rigidity (j : ℕ) : ℕ := 600 * j
def exists_adjoin_coeffs_of_valuation_cover (j : ℕ) : ℕ := 40 * (depth j + 1) ^ 2
def logarithmic_index (j : ℕ) : ℕ := 10 * exists_adjoin_coeffs_of_valuation_cover j * (2 * log_index j + 5)
def growth_index_2 (j : ℕ) : ℕ := 2 * logarithmic_index j + 77 * exists_adjoin_coeffs_of_valuation_cover j
def size (j : ℕ) : ℕ := cubic_place_bound (fiber_count_rigidity j) (growth_index_2 j) (MultivariatePolynomialCoefficients.polynomial_rank_bound 2 (depth j) (growth_index_2 j))
def height_error_term (B : ℕ → ℕ → ℕ → ℕ → ℕ) (j : ℕ) : ℕ := B (3 * fiber_count_rigidity j + 5) 2 (depth j + 1) (size j) + 2
end w_arith.weighted_order_bound

noncomputable section
namespace w_arith.weighted_order_bound
open E Ari_102

def uniform_cardinality_bound (C : ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ], ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (F : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ), Fintype.card ι ≤ a → Fintype.card κ ≤ a →
    Fintype.card φ ≤ a → 0 < a → a ≤ k → 0 < n → n ≤ k → s ≤ k → C ι κ φ n s k (F a s n k) (F a s n k)

def finite_log_condition_1 : Prop := ∀ F, uniform_cardinality_bound finite_atlas_condition F → uniform_cardinality_bound DifferentialHypotheses (recursive_index_bound F)

def finite_measure_scale_bounds_of_large_param : Prop := ∀ h t : ℕ, 1000 ≤ t →
  witt_lift_polynomial_condition.FiniteMeasureScaleBounds 3 (2 ^ h) (10 * t * (2 * h + 5)) (5 * t) (2 * (10 * t * (2 * h + 5)) + 77 * t) (20 * t / Real.log 2)
def parameter_size_condition_1 : Prop := ∀ j : ℕ, 2 ≤ j → BoundedSpecialization j (fiber_count_rigidity j) (depth j) (logarithmic_index j) (growth_index_2 j) ∧ 1000 ≤ exists_adjoin_coeffs_of_valuation_cover j ∧
  3 * fiber_count_rigidity j + 5 ≤ size j ∧ depth j + 1 ≤ size j
def finite_logarithmic_condition : Prop := finite_measure_scale_bounds_of_large_param → parameter_size_condition_1 → theta_value_table_of_measure_scale_bounds → polynomial_bound_of_theta_value_table →
  ∀ B, uniform_cardinality_bound DifferentialHypotheses B → ∀ j, 2 ≤ j → place_polynomial_bound_condition j (height_error_term B j)
def finite_log_bound : Prop := ∀ j : ℕ, 2 ≤ j → size j ≤ 2 ^ (48 * j * (depth j + 1))
def natural_inequality_of_tower_bound : Prop := ∀ n B x : ℕ, B ≤ AbcStatement_1.tower_1 2 x → place_polynomial_bound_condition (n + 2) B →
  AbcStatement_1.NaturalInequalityAt_1 (1 / (n + 1)) (AbcStatement_1.tower_1 3 (x + 1) : ℕ)
def logarithmic_bound_condition (A C : ℝ) : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → 4 ≤ c →
  C < Real.logb 2 (Real.logb 2 (Real.logb 2 c)) → Real.log c - Real.log (AbcStatement_1.naturalRadical_1 (a * b * c)) ≤
    A * Real.log c / (Real.logb 2 (Real.logb 2 (Real.logb 2 c)) - C)
def finite_log_condition_6 : Prop := ∀ A C : ℕ, 0 < A → (∀ j, 2 ≤ j → ∃ B ≤ AbcStatement_1.tower_1 2 (A * j + C), place_polynomial_bound_condition j B) →
  logarithmic_bound_condition A (A + C + 1 : ℕ)

end w_arith.weighted_order_bound
