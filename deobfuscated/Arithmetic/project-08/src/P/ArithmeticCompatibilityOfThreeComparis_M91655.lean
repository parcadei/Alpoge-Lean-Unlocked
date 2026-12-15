module

public import P.ExistsFiniteFiberOffExceptionalSet_M96835

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace weighted_atlas_transform
variable {K : Type} [Field K] {M : Fin_101.{0} K}

structure Data_1 (M : Fin_101.{0} K) (k : ℕ) where
  g : Fin k → Matrix (Fin 2) (Fin 2) K
  det : ∀ v, (g v).det ≠ 0
  exists_uniform_weight_relation : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0
  z : Fin k → M.F
  R : Fin k → ℕ
  int : ∀ v, is_bounded_integral_filtration (z v) (R v)

namespace Data_1
variable {k : ℕ} (D : Data_1 M k)
def arithmetic_compatibility_of_three_comparisons : ℕ := ∑ v, D.R v
def polynomial_expression_bound_map_of_monomials (v : Fin k) (p : K × K) : K := D.g v 0 0 * p.1 + D.g v 0 1 * p.2
def uniform_polynomial_criterion (p : K × K) : Prop := p ≠ 0 ∧ ∀ v, D.polynomial_expression_bound_map_of_monomials v p ≠ 0
def map_111 (e : ℕ) : M.Sub (Fin e) :=
  ⨅ v, (deriv_eq_sum_of_weighted_sum fun j : Fin e => (D.z v).step (D.R v - j)).map (symmetric_power_matrix (D.g v) e)
def map_product_le_add_degree (e e' : ℕ) : M.Sub (Fin e') := ⨆ i : Fin (e' - e + 1), (D.map_111 e).map (rectangular_polynomial_matrix (X ^ (i : ℕ)) e e')
def composite_factor_eq_mul : K[X] := ∏ v, matrix_row_polynomial (D.g v) 0 ^ (2 * D.R v)
def map_product_le_add_degree_1 (e : ℕ) : Inv_100 M := fun e' =>
  (D.map_product_le_add_degree (min e (2 * D.arithmetic_compatibility_of_three_comparisons + 1)) (e' + 2 * D.arithmetic_compatibility_of_three_comparisons)).exi_108 (rectangular_polynomial_matrix D.composite_factor_eq_mul e' (e' + 2 * D.arithmetic_compatibility_of_three_comparisons))
def lie_representation_of_adjoint_generation (e : ℕ) : ℝ := Fin_101.eta_100 (D.map_111 e) - Fin_101.eta_100 (D.map_111 (e - 1))
def exists_common_coordinate_indexing (a : ℝ) : ℕ := ((D.arithmetic_compatibility_of_three_comparisons : ℤ) - ⌈a⌉ + 1).toNat

def model_configuration_size (𝔟 : SaturatedSiegelFamilyData M) : ℝ := ∑ v, 𝔟.matrix_action_weight (D.g v) (D.z v) (D.R v) - 𝔟.coefficient_bound_of_algebraic_independence
def PolynomialGrowthFiltration (c : FixedPairDecomposition M) : ℝ := ∑ v, c.matrix_action_weight (D.g v) (D.z v) (D.R v) - c.coefficient_bound_of_algebraic_independence
end Data_1
end weighted_atlas_transform
end Ari_102
