module
public import P.PolynomialEstimateOfPrimeIdeal_M04309
public import P.DyadicScaleBounds_M53251

@[expose] public section

noncomputable section
namespace w_arith.Roth_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

def polynomial_relation_condition_10 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (d ν : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ), ridout_form_condition d F → 3 ≤ d → 1 ≤ ν →
    (d + ν + 2) ^ 5 < p → NaturalScalarFamilyCondition.bivariate_degree_condition p 1 1 F → ¬ (p : ℤ) ∣ x * y * exists_partial_specialization_lift F x y →
    ∃ (E : ℝ) (B : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair 2)),
      E ≤ (d + ν + 2) ^ 3 + Real.sqrt (2 * d) * (ν + 1 / 2) + 1 ∧
      B ∈ weight_filtration_1 p (constant_pair 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (E - ((d + ν + 2) ^ 3 : ℕ)) ∧
      disjoint_average_norm_dist_bounds p (constant_pair 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X 1) ^ ((d + ν + 2) ^ 3) * B ∈ weighted_polynomial_subspace p (constant_pair 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 E ∧
      disjoint_average_norm_dist_bounds p (constant_pair 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X 1) ^ ((d + ν + 2) ^ 3) * B ∈
        witt_coordinate_ideal p (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair 2) 2 (eval_bivariate_int_polynomial_witt p 2 F) ν ∧
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair 2) (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) ![x, y])
        (disjoint_average_norm_dist_bounds p (constant_pair 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X 1) ^ ((d + ν + 2) ^ 3) * B) ≠ 0

def witt_lift_eval_eq_zero : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n k R : ℕ) (F : MvPolynomial (Fin 2) ℤ) (z : level_polynomial_data R → ℤ)
    (P : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : level_polynomial_data R => n), 1 ≤ n → (∀ j, eval z (level_polynomial F R j) = 0) →
    P ∈ associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k (bivariate_witt_lift p n R F) * weight_filtration_1 p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k →
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : level_polynomial_data R => n) (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) z) P = 0

def witt_lift_eval_substitution : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n r : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) (A : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)),
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : level_polynomial_data (r ^ 2 + 1) => n) (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) (bivariate_coefficient_vector r F x y))
      (padic_polynomial_substitution_1 p n (r ^ 2 + 1) A) = ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n) (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) ![x, y]) A

def polynomial_reduction_condition_24 : Prop :=
  NaturalScalarFamilyCondition.auxiliary_coefficient_condition → polynomial_relation_condition_10 → witt_substitution_filtered_reduction → witt_power_mul_filtered_membership → witt_level_weight_filtered_membership → witt_lift_eval_eq_zero → witt_lift_eval_substitution → iterate_weight_inequality_condition → polynomial_conversion_condition → polynomial_relation_property →
    prime_pow_dvd_eval_one_zero_condition → ∀ (d k r ν e h : ℕ), 3 ≤ d → 3 ≤ ν → (d + ν + 2) ^ 5 ≤ k → 8 * d * (d + 1) ≤ k → 2 ≤ r →
      (r ^ 2 + 1) * ((d + ν + 2) ^ 3 + e) ≤ k → Real.sqrt (2 * d) * (ν + 1 / 2) + 1 ≤ e →
      effective_polynomial_bound 2 d k r ((d + ν + 2) ^ 3) h e ν

def polynomial_lifting_condition_18 : Prop :=
  ∀ d t : ℕ, 3 ≤ d → ∀ κ : ℝ, Real.sqrt (2 * d) ≤ κ → 2 * (1 / ((t : ℝ) + 1)) ≤ d - κ →
    ∃ h e ν : ℕ, effective_polynomial_estimate_1 2 d (level_elimination_degree_bound 2 d t) (level_degree_growth_bound 2 d t) ((d + ν + 2) ^ 3) h e ν (κ + 1 / ((t : ℝ) + 1))
        (1 / ((t : ℝ) + 1)) ∧
      3 ≤ ν ∧ (d + ν + 2) ^ 5 ≤ level_elimination_degree_bound 2 d t ∧ 8 * d * (d + 1) ≤ level_elimination_degree_bound 2 d t ∧
      Real.sqrt (2 * d) * (ν + 1 / 2) + 1 ≤ e

theorem real_bound_of_prime_estimates (hN : polynomial_lifting_condition_18) (hA : polynomial_reduction_condition_24) (hB : NaturalScalarFamilyCondition.auxiliary_coefficient_condition) (hR : polynomial_relation_condition_10)
    (hS : witt_substitution_filtered_reduction) (hY : witt_power_mul_filtered_membership) (hE : witt_level_weight_filtered_membership) (int_109 : witt_lift_eval_eq_zero) (hM : witt_lift_eval_substitution) (h1 : iterate_weight_inequality_condition)
    (h2 : polynomial_conversion_condition) (h3 : polynomial_relation_property) (h4 : prime_pow_dvd_eval_one_zero_condition) : polynomial_coefficient_condition_9 := by
  intro d t hd κ hκ hβ
  obtain ⟨h, e, ν, hG, hν, h5, h_loc_9582, he⟩ := hN d t hd κ hκ hβ
  exact ⟨_, h, e, ν, hG, hA hB hR hS hY hE int_109 hM h1 h2 h3 h4 d _ _ ν e h hd hν h5 h_loc_9582 hG.2.2.2.2.2.2.2.2.2.2.2.1
    hG.2.2.2.2.2.2.2.2.2.1 he⟩

end w_arith.Roth_1
