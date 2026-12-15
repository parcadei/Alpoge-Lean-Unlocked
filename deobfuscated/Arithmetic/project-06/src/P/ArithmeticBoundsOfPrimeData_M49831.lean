module
public import P.DifferentialGenericPoint_M06456

@[expose] public section

noncomputable section
namespace w_arith.V.ArithmeticReduction
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 NumberField Module AbcStatement_1
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion)

def framed_exponent_bounds_1 {γ Φ B : Type} {s : ℕ} (𝓜 : ProjectiveImageCriterion γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (𝒞 : Set (AdmissiblePolynomialFamily Φ B s)) (l D n k p₀ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ c : γ → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p), graded_configuration_bound I c →
    ∃ Q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Fin s => n, Q ≠ 0 ∧ Q ∈ weight_filtration_1 p _ _ 1 k ∧
      ∀ κ ∈ 𝒞, ∃ R, R ∈ weight_filtration_1 p _ _ 1 k ∧ κ.CommonFormallyEtaleHypersurfaceChart 𝓜 l D p n c Q R

def framed_exponent_bounds_of_projective_ideal : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ProjectiveImageCriterion γ s Φ B), 0 < s →
  ∃ D c : ℕ, ∀ l : ℕ, ∃ n W k : ℕ, 0 < n ∧ ∀ (A : ℕ) (I : Ideal (MvPolynomial γ ℤ)), projective_ideal_condition 𝓜 I →
    framed_exponent_bounds_1 𝓜 I {κ | κ.BoundedAdjointLattice l c W A} l D n k (max k A)

def prime_data_arithmetic_polynomial_condition : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ProjectiveImageCriterion γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
    projective_ideal_condition 𝓜 I → projective_ideal_condition_1 𝓜 I → ∀ n k : ℕ, 0 < n → ∀ C : ℝ, ∃ e : ℕ,
    ∀ (𝒞 : Set (AdmissiblePolynomialFamily Φ B s)) (l D p₀ d : ℕ) (C' : ℝ), 𝒞.Finite → framed_exponent_bounds_1 𝓜 I 𝒞 l D n k p₀ →
    ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ)
          (a : InfinitePlace F → AdmissiblePolynomialFamily Φ B s) (b : FinitePlace F → AdmissiblePolynomialFamily Φ B s),
          1 + Real.log |(discr F : ℝ)| ≤ ρ * J → graded_configuration_bound I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J →
          (∀ f, ht (v f) ≤ C * J) → (∀ j, ht (u j : F) ≤ C' * J) → eval_nested_mv_polynomial c t 𝓜.dl ≠ 0 → eval_polynomial_mv_polynomial c t ϑ 𝓜.W = 0 →
          (∀ f, eval_nested_mv_polynomial c t 𝓜.dl * v f = eval_polynomial_mv_polynomial c t ϑ (𝓜.el f)) →
          (∀ w, a w ∈ 𝒞 ∧ ∀ i, w ((a w).tower_1 𝓜 v u i) ≤ 1) → (∀ w, b w ∈ 𝒞 ∧ ∀ i, w ((b w).tower_1 𝓜 v u i) ≤ 1) →
          d * J ≤ place_selection_height (fun κ : AdmissiblePolynomialFamily Φ B s => κ.local_exponent_sum_sub_correction 𝓜 l D v u) a b → bounded_field_coordinates e (r * J) t

def polynomial_zero_condition_1 : Prop := uniform_algebra_model_existence → exists_filtered_etale_chart_at_succ →
  (∀ (p : ℕ) [Fact p.Prime], w_arith.exists_symplectic_action_with_shift.DifferentialExactness.comparison_map_specialization_condition p (PrimeLocalAnalysis.padic_matrix_set_transform p)) → framed_exponent_bounds_of_projective_ideal

def arithmetic_polynomial_of_local_congruence : Prop :=
  local_taylor_congruence.exists_filtered_scaled_etale_chart → nested_polynomial_ratio_representation → etale_chart_absolute_value_condition → (nat_predicate_condition fun _ => True) → prime_data_arithmetic_polynomial_condition

def number_field_condition_28 : Prop := framed_exponent_bounds_of_projective_ideal → prime_data_arithmetic_polynomial_condition → number_field_absolute_value_condition_76 → archimedean_bound_4 → admissible_number_field_degrees Set.univ

theorem arithmetic_bounds_of_prime_data (padic_matrix_local_exactness : ∀ (p : ℕ) [Fact p.Prime], w_arith.exists_symplectic_action_with_shift.DifferentialExactness.comparison_map_specialization_condition p (PrimeLocalAnalysis.padic_matrix_set_transform p))
    (family : local_taylor_congruence.exists_filtered_scaled_etale_chart) (exists_universal_chart_overlap : uniform_algebra_model_existence) (selected_monomial_transform : exists_filtered_etale_chart_at_succ) (cover : nested_polynomial_ratio_representation)
    (finite : number_field_absolute_value_condition_76) (sizes : etale_chart_absolute_value_condition) (values : finite_place_eq_norm_zpow_of_ne_zero) (below : finite_place_norm_and_log_sum_bounds) (loc : absolute_value_condition_44)
    (height : nat_cast_and_inv_height_le_log) (eventually_norm_sub_fderiv_le_second_variable : absolute_value_reduction) (choice : archimedean_bound_of_absolute_value_conditions) (filtered_piece_le_homogeneous_image : polynomial_zero_condition_1)
    (formula : arithmetic_polynomial_of_local_congruence) (gate : number_field_condition_28) : intermediate_field_hypothesis := fun product =>
  gate (filtered_piece_le_homogeneous_image exists_universal_chart_overlap selected_monomial_transform padic_matrix_local_exactness) (formula family cover sizes product) finite
    (choice sizes values (eventually_norm_sub_fderiv_le_second_variable below) loc height)

end w_arith.V.ArithmeticReduction
