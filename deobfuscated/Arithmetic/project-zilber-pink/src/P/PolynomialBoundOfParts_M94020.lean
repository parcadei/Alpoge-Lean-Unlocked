module
public import P.WittDenominatorNeZero_M49419

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.height_bound_with_error.ModelLiftingPrinciples
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module AbcStatement_1 w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.V.is_adapted_family
open w_arith.translated_modular_norm (lie_hom_of_commutator number_field_log_bound)
open w_arith.V (eval_nested_mv_polynomial)

def auxiliary_relation_coefficient_bound : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (k d a E : ℕ)
  (μ : Type) [Fintype μ] [DecidableEq μ] (mon : μ → σ →₀ ℕ) (r : ℝ), 0 < r → ∃ C : ℝ, 0 ≤ C ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (ρ J : ℝ) (c : γ → 𝓞 F) (z : α ⊕ β → 𝓞 F) (τ : α ⊕ β → ℝ) (M : ℤ), 0 < ρ → ρ ≤ 1 →
  ArithmeticCoordinateBounds den num k ρ J c z τ M →
  (∀ b : μ → 𝓞 F, (∀ i, lie_hom_of_commutator (b i) ≤ r * J) → ∑ i, b i * (mon i).prod (fun j m => z (.inl (e j)) ^ m) = 0 → b = 0) →
  ∃ (x : parameter_index_type α β μ → 𝓞 F) (w : ℕ), (∀ l, x (.inl l) = z l) ∧
    (∀ q, eval x (auxiliary_relation_polynomial (specialize c den) (fun l => specialize c (num l)) e u a E mon q) = 0) ∧
    x (.inr (.inl 1)) = x (.inr (.inl 0)) * eval_nested_mv_polynomial c (z ∘ .inl) den ∧
    x (.inr (.inl 2)) = z (.inl u) ^ a * x (.inr (.inl 1)) ^ E ∧ x (.inr (.inl 3)) = w ∧ 0 < w ∧
    x (.inr (.inl 0)) ≠ 0 ∧ (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det ≠ 0 ∧
    (∀ l, lie_hom_of_commutator (x l) ≤ C * J) ∧ Real.log w ≤ (r + C) * J ∧
    (∀ b j, lie_hom_of_commutator (x (.inr (.inr (.inr (b, j, true))))) ≤ Real.log w - r * J / 2 + C * number_field_log_bound F) ∧
    d * lie_hom_of_commutator (x (.inr (.inl 1))) ≤ derivation_finset_prod (Algebra.norm ℤ (x (.inr (.inl 1)))) + C * number_field_log_bound F ∧
    lie_hom_of_commutator (x (.inr (.inl 1)) * eval_nested_mv_polynomial c (z ∘ .inl) den * x (.inr (.inl 3)) *
      (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det) ≤ C * J ∧
    ∀ q, ((auxiliary_relation_polynomial (specialize c den) (fun l => specialize c (num l)) e u a E mon q).totalDegree : ℝ) ≤ C ∧
      ∀ m, lie_hom_of_commutator ((auxiliary_relation_polynomial (specialize c den) (fun l => specialize c (num l)) e u a E mon q).coeff m) ≤ C * ρ * J

def auxiliary_coefficient_bound_of_parts : Prop :=
  integer_log_size_infinite_place_laws → arithmetic_polynomial_data_1 → nested_polynomial_evaluation_bounds → number_field_polynomial_condition_20 → eval_specialize_eq_map_nested_eval → auxiliary_relation_coefficient_bound

def model_lifting_of_polynomial_bounds : Prop := integer_log_size_infinite_place_laws → fueter_polya_parameter_condition → number_field_polynomial_condition_126 → nested_polynomial_evaluation_bounds →
  auxiliary_relation_coefficient_bound → polynomial_local_condition → witt_denominator_ne_zero → constant_coeff_ne_zero_of_norm_not_dvd → eval_specialize_eq_map_nested_eval → ModelLiftingPrinciples

theorem polynomial_bound_of_parts (form : polynomial_local_condition) (coeff : constant_coeff_ne_zero_of_norm_not_dvd) (h_arg_5108 : local_number_field_polynomial_bound)
    (finite_embedding_card_bound : local_number_field_polynomial_condition_1) (h_arg_1878 : eval_specialize_eq_map_nested_eval) (sum_coordinate_data : witt_denominator_ne_zero)
    (local_pair_bound : arithmetic_polynomial_bound_47) (point : auxiliary_coefficient_bound_of_parts) (parts : model_lifting_of_polynomial_bounds) : arithmetic_polynomial_presentation :=
  fun exists_bihomogeneous_coordinates wide algebra short bound witt_variable_renaming_of_polynomial_bounds =>
    parts exists_bihomogeneous_coordinates wide (local_pair_bound algebra coeff h_arg_5108 h_arg_1878) bound
      (point exists_bihomogeneous_coordinates short bound (finite_embedding_card_bound exists_bihomogeneous_coordinates witt_variable_renaming_of_polynomial_bounds) h_arg_1878) form sum_coordinate_data coeff h_arg_1878

end w_arith.Variants_1.height_bound_with_error.ModelLiftingPrinciples
