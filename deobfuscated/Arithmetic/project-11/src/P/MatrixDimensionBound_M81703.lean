import P.ComplexTransformMatrixEstimate_M16428
import P.Kappa30_M50334
import P.LogHeightLinearFamily_M41196
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1
open _root_.NumberField Matrix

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
  ∀ (complex_transform_condition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ h_arg_1109 : ℕ → ℕ → ℕ → ℕ), fueter_polya_bound_spec complex_transform_condition → uniform_absolute_bound_condition C₃ →
    uniform_height_estimate_1 h_arg_1109 → absolute_value_condition_8 → archimedean_bound_hypothesis → absolute_value_bound_condition_7 →
        absolute_value_extension_condition_3 → uniform_degree_condition_2 (kappa37_1 complex_transform_condition C₃ h_arg_1109)

def matrix_dimension_bound_2 (n : ℕ) : ℕ := 4 ^ n * n * (n + 1)

def combined_independence_bound_criterion : Prop :=
  ∀ (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (h_arg_10363 : ℕ → ℕ), exists_adelic_basis_of_local_frames →
    uniform_absolute_bound_condition C₃ → uniform_ternary_bound_spec C₇ → number_field_submodule_condition → local_absolute_value_condition_1 →
        uniform_height_bound_1 Cₛ → admissible_height_bound h_arg_10363 →
    uniform_degree_condition_2 G → combined_independence_bound (kappa38_1 G C₃ C₇ Cₛ h_arg_10363) matrix_dimension_bound_2

def not_integer_exponent_of_sum_zero_and_tail_mem : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] [NumberField K] (T : Submodule K (Fin n → K)),
    linear_forms_subspace_condition (successor_vector_family (K := K) n) T → ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 →
      (fun j : Fin n => x j.succ) ∈ T → ¬ integer_exponent_condition x

def linear_independence_bound_criterion : Prop :=
  ∀ (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ : ℕ → ℕ → ℕ → ℕ) (h_arg_10363 : ℕ → ℕ), exists_adelic_basis_of_local_frames →
    uniform_absolute_bound_condition C₃ → uniform_ternary_bound_spec C₇ → admissible_height_bound h_arg_10363 → uniform_degree_condition_2 G →
        not_integer_exponent_of_sum_zero_and_tail_mem →
    linear_independence_bound_spec fun n d t => kappa38_1 G C₃ C₇ (fun _ _ _ => 0) h_arg_10363 n (n + 1) d t

end ExplicitBounds_1.EffectiveSubspace_1
