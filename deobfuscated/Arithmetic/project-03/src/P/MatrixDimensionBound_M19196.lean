module
public import P.ComplexTransformMatrixEstimate_M94934
public import P.Kappa30_M50334
public import P.LogHeightLinearFamily_M41196

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def uniform_degree_condition_2 (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d s u : ℕ), 2 ≤ n → ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (h₁ : ℝ), linear_forms_height_bound L h₁ → 0 ≤ h₁ →
    ∀ (T : Finset (FinitePlace K)) (h_loc_6440 : InfinitePlace K → Fin n → Fin R)
      (arithmetic_parameter_bound_3 : FinitePlace K → Fin n → Fin R), Fra_100 L T h_loc_6440 arithmetic_parameter_bound_3 →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
      (x : Fin n → Fin n → K) (lam : Fin n → ℝ), adelic_basis_condition (DerivationEmbeddingInvariance.relations_of_local_forms L T h_loc_6440 arithmetic_parameter_bound_3) a b x lam →
    ∀ (h S₀ : ℝ), 0 ≤ S₀ → (∀ w i, b w i ≤ h + S₀) →
      -adelic_theta_height (DerivationEmbeddingInvariance.relations_of_local_forms L T h_loc_6440 arithmetic_parameter_bound_3) a b ≤ (d : ℝ) * ((R : ℝ) * h + S₀) →
    ∀ (k : ℕ) (hk : k < n), 1 ≤ k →
      Real.log (finite_place_finset_weight T) / d + h / ((s : ℝ) + 1) ≤ Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) →
      (G n R d s u : ℝ) * (number_field_height_bound_2 K h₁ + S₀) ≤ h →
      affineHeight_1 (plucker_coordinates (first_rows x k hk.le)) ≤ ((n : ℝ) + R + 1) * h / ((u : ℝ) + 1)

def arithmetic_matrix_condition_5 : Prop :=
  ∀ (complex_transform_condition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ h_arg_1109 : ℕ → ℕ → ℕ → ℕ), fueter_polya_bound_spec complex_transform_condition → absolute_value_bound_condition_3 C₃ →
    ternary_uniform_bound_condition h_arg_1109 → absolute_value_height_condition_7 → number_field_height_condition_6 → archimedean_bound_condition_1 → absolute_height_hypothesis_2 → uniform_degree_condition_2 (kappa37_1 complex_transform_condition C₃ h_arg_1109)

def matrix_dimension_bound_2 (n : ℕ) : ℕ := 4 ^ n * n * (n + 1)

def combined_independence_bound_criterion : Prop :=
  ∀ (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (h_arg_10363 : ℕ → ℕ), linear_forms_place_witness_condition →
    absolute_value_bound_condition_3 C₃ → plucker_coordinate_span_principle C₇ → number_field_submodule_condition → number_field_norm_condition_1 → arithmetic_bound_function_condition Cₛ → uniform_height_bound_3 h_arg_10363 →
    uniform_degree_condition_2 G → combined_independence_bound (kappa38_1 G C₃ C₇ Cₛ h_arg_10363) matrix_dimension_bound_2

def arithmetic_matrix_condition : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] [NumberField K] (T : Submodule K (Fin n → K)),
    linear_forms_subspace_condition (successor_vector_family (K := K) n) T → ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 →
      (fun j : Fin n => x j.succ) ∈ T → ¬ integer_exponent_condition x

def linear_independence_bound_criterion : Prop :=
  ∀ (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ : ℕ → ℕ → ℕ → ℕ) (h_arg_10363 : ℕ → ℕ), linear_forms_place_witness_condition →
    absolute_value_bound_condition_3 C₃ → plucker_coordinate_span_principle C₇ → uniform_height_bound_3 h_arg_10363 → uniform_degree_condition_2 G → arithmetic_matrix_condition →
    linear_independence_bound_spec fun n d t => kappa38_1 G C₃ C₇ (fun _ _ _ => 0) h_arg_10363 n (n + 1) d t

end w_arith.Roth_1.Subspace_1
