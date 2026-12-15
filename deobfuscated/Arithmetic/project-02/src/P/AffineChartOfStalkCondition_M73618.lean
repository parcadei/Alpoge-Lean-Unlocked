import P.ExistsBoundedUltrascale_M88792
import P.TotalDegreeConstAndCoeffLe_M28530
import P.PrimitiveElementConstant_M44652
import P.EtaleSolutionCombinedBound_M98778
import P.Bounded_M85888

namespace w_arith.Tow_100
open E translated_modular_norm

def log_card_bound (a k : ℕ) : ℕ := (2 * k + 2) ^ 3 ^ (a ^ 2 + a + 8)

def prime_level_bound_of_quaternary_bound (F : ℕ → ℕ → ℕ) (a k : ℕ) : ℕ := (F (5 * a ^ 2) (log_card_bound a k) + 1) * log_card_bound a k

def recursive_index_bound (F : ℕ → ℕ → ℕ) (a k : ℕ) : ℕ := (10 ^ 4 * k ^ 8 * (F (6 * a ^ 2) (1000 * k ^ 8) + 1)) ^ 2

def prime_residue_bound_of_binary_bound : ℕ → ℕ → ℕ := recursive_index_bound (prime_level_bound_of_quaternary_bound RationalUltrascale.exponential_growth_index_of_comparison)

def affine_chart_of_stalk_condition (d t : ℕ) : ℕ := max ((17 + 3 * height_degree_bound_3 d t ^ 2) * d) (ValuationOperatorBounds.level_bound (height_one_prime_weight ValuationOperatorBounds.dependent_of_analytic_membership d t) + 1)

def size (d t : ℕ) : ℕ := blockSize_1 (directional_order ValuationOperatorBounds.dependent_of_analytic_membership ValuationOperatorBounds.level_bound ValuationOperatorBounds.auxiliary_scale d t)

def finite_family_bound_of_bounds (B : ℕ → ℕ → ℕ) (d t : ℕ) : ℕ :=
  theta_conjugation_inverse_matrix F.ideal_complexity_bound d t (B (affine_chart_of_stalk_condition d t) (size d t)) ((B (affine_chart_of_stalk_condition d t) (size d t) + 1) * size d t)

def degree_step_bound (d t : ℕ) : ℕ := finite_family_bound_of_bounds prime_residue_bound_of_binary_bound d t

end w_arith.Tow_100
