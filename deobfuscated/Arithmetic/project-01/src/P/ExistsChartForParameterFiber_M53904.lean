import P.TangentMinorCrossIdentity_M82031
import P.IntegralPolynomialTests_M18430
import P.HomogeneousEliminationData_M34780
import Q.AdditionFormulaDerivatives_M49862
import Q.AdBracketEigenvalueAdd_M15210
import Q.ArithmeticAction_M54411

namespace w_arith.witt_lift_polynomial_condition
def pow_four_half_size_sub_one (l : ℕ) : ℕ := 2 ^ (l - 3)
def growth_index_2 (l : ℕ) : ℕ := (16 * l + 34) * (pow_four_half_size_sub_one l + 1) ^ 2
def degree_parameter (l : ℕ) : ℕ := MultivariatePolynomialCoefficients.polynomial_rank_bound 2 (pow_four_half_size_sub_one l) (growth_index_2 l)
end w_arith.witt_lift_polynomial_condition

open MvPolynomial
noncomputable section
namespace w_arith.witt_lift_polynomial_condition
open Ari_102.Pri_101.PolynomialElimination_2

section Defs
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)
def configuration_matrix_condition (B' : Matrix (Fin 2) (Fin 2) (WittVector p K)) : Pol_101 K (exponent_vector 2 (m + 1)) →ₐ[K] Pol_101 K (exponent_vector 2 (m + 1)) :=
  ev K _ (MultivariatePolynomial_2.arithmeticAction_1 B' (exists_universal_support_polynomial p (exponent_vector 2 (m + 1)) K))
def exists_chart_for_parameter_fiber (e : ℕ) : Pol_101 K (exponent_vector 2 (m + 1)) →ₐ[K] Pol_101 K (exponent_vector 2 (m + 1)) :=
  ev K _ ![WittVector.teichmuller p ((exists_universal_support_polynomial p (exponent_vector 2 (m + 1)) K 0).coeff 0) *
      MultivariatePolynomial_2.map_one_intertwine_iff p (exists_universal_support_polynomial p (exponent_vector 2 (m + 1)) K 0).coeff ^ e, exists_universal_support_polynomial p (exponent_vector 2 (m + 1)) K 1]
def binary_witt_polynomials (e : ℕ) : WittCoordinateLift p (Fin 2) (Pol_101 K (exponent_vector 3 (m + 1))) :=
  ![exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K 1 ^ e * exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K 2, exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K 0]
def polynomial_atlas_bound (e g : ℕ) (Q : Pol_101 K (exponent_vector 2 (m + 1))) : Prop :=
  ∀ a ∈ (exists_chart_for_parameter_fiber p K m e Q).support, g + exists_ring_maps_with_nilpotent_images p a 0 ≤ (e + 1) * a ⟨(0, 0), Nat.succ_pos m⟩
end Defs

def exponent_weight (p m : ℕ) (a : Mat_100 (exponent_vector 2 (m + 1))) : ℕ :=
  Finsupp.weight (fun v : RelationTerm (exponent_vector 2 (m + 1)) => v.1.2 * p ^ v.1.2) a

def matrix_transform_support_weight_bound : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) (B' : Matrix (Fin 2) (Fin 2) (WittVector p K))
  (a : Mat_100 (exponent_vector 2 (m + 1))), ∀ b ∈ (configuration_matrix_condition p K m B' (monomial a 1)).support,
    exists_ring_maps_with_nilpotent_images p b 0 + exists_ring_maps_with_nilpotent_images p b 1 = exists_ring_maps_with_nilpotent_images p a 0 + exists_ring_maps_with_nilpotent_images p a 1 ∧ exponent_weight p m b ≤ exponent_weight p m a

def weighted_degree_condition_1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) (e : ℕ) (a : Mat_100 (exponent_vector 2 (m + 1))),
  (∀ b ∈ (exists_chart_for_parameter_fiber p K m e (monomial a 1)).support, b ⟨(0, 0), Nat.succ_pos m⟩ = exists_ring_maps_with_nilpotent_images p a 0 ∧ exists_ring_maps_with_nilpotent_images p b 1 = exists_ring_maps_with_nilpotent_images p a 1 ∧
    exponent_weight p m b ≤ exponent_weight p m a) ∧ polynomial_atlas_bound p K m 1 0 (monomial a 1)

def elimination_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) (q D i N : ℕ) (T : ℝ)
  (B' : Fin q → Matrix (Fin 2) (Fin 2) (WittVector p K)), 2 ≤ q → 0 < T → 1 ≤ m → 1 ≤ i → FiniteMeasureScaleBounds q m D i N T →
  ∃ P : Pol_101 K (exponent_vector 2 (m + 1)), P ≠ 0 ∧ P ∈ weighted_polynomial_subspace p _ K 1 N ∧ ∀ v, configuration_matrix_condition p K m (B' v) P ∈ weighted_polynomial_submodule_1 p _ K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {0}) (D + i) ∧
    ∀ e, 1 ≤ e → polynomial_atlas_bound p K m e ((e - 1) * (D * p ^ m)) (configuration_matrix_condition p K m (B' v) P)

def chart_polynomial_specialization_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) (e g : ℕ) (Q : Pol_101 K (exponent_vector 2 (m + 1))),
  ¬ p ∣ e → polynomial_atlas_bound p K m e g Q → X (relation_term_value m) ^ g ∣ ev K _ (binary_witt_polynomials p K m e) Q

def parameter_fiber_polynomial_elimination : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) (B B' : Matrix (Fin 2) (Fin 2) (WittVector p K))
  (e g : ℕ) (P : Pol_101 K (exponent_vector 2 (m + 1))) (I : Mat_100 (exponent_vector 2 (m + 1))), B' * B = 1 →
  X (relation_term_value m) ^ g ∣ ev K _ (MultivariatePolynomial_2.arithmeticAction_1 B' (binary_witt_polynomials p K m e)) P →
  X (relation_term_value m) ^ g ∣ X (relation_term_value m) ^ ((e + m) * (exists_ring_maps_with_nilpotent_images p I 0 + exists_ring_maps_with_nilpotent_images p I 1)) * ev K _ (MultivariatePolynomial_2.arithmeticAction_1 B' (binary_witt_polynomials p K m e)) (D p K I P)

def multivariate_polynomial_hypothesis_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) (D i N : ℕ) (T : ℝ), 0 < T → 1 ≤ m →
  1 ≤ i → FiniteMeasureScaleBounds 3 m D i N T → ∃ P : Pol_101 K (exponent_vector 2 (m + 1)), P ≠ 0 ∧ P ∈ weighted_polynomial_subspace p _ K 1 N ∧
    (∀ j : Fin 2, P ∈ weight_filtration_1 p _ K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {j}) (N - D - i)) ∧
    ∀ (v : Fin 3) (e : ℕ), ¬ p ∣ e → P ∈ weighted_exponent_subspace p K m v e ((e - 1) * D)

def elimination_of_system_and_weighted_degree : Prop := extended_nonnegative_bound → matrix_transform_support_weight_bound → weighted_degree_condition_1 → elimination_condition
def mv_polynomial_of_elimination_and_specialization : Prop := elimination_condition → chart_polynomial_specialization_condition → parameter_fiber_polynomial_elimination → multivariate_polynomial_hypothesis_3
def reduction_polynomial_generation_condition : Prop := extended_nonnegative_bound_2 → multivariate_polynomial_hypothesis_3 → MultivariatePolynomialCoefficients.IntegralPolynomialTests → finite_family_growth_condition_1 4 pow_four_half_size_sub_one degree_parameter

theorem polynomial_criterion_of_dependence (mean : extended_norm_bound_1) (tail : nonnegative_norm_comparison) (pole : extended_nonnegative_comparison) (count : extended_nonnegative_convergence)
    (log_terms_le_fractional_powers : extended_nonnegative_bound_2) (frame : matrix_transform_support_weight_bound) (exists_chart_for_parameter_fiber : weighted_degree_condition_1) (ex : elimination_of_system_and_weighted_degree) (binary_witt_polynomials : chart_polynomial_specialization_condition)
    (deriv : parameter_fiber_polynomial_elimination) (aux : mv_polynomial_of_elimination_and_specialization) (cert : reduction_polynomial_generation_condition) :
    multivariate_polynomial_hypothesis_3 ∧ (MultivariatePolynomialCoefficients.IntegralPolynomialTests → finite_family_growth_condition_1 4 pow_four_half_size_sub_one degree_parameter) :=
  have h := aux (ex (count mean (pole tail)) frame exists_chart_for_parameter_fiber) binary_witt_polynomials deriv
  ⟨h, cert log_terms_le_fractional_powers h⟩

end w_arith.witt_lift_polynomial_condition
