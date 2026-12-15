module
public import Mathlib

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def infiniteNorm_1 (w : InfinitePlace K) (x : Fin n → K) : ℝ := ⨆ i : Fin n, w (x i)

def finite_place_vector_value (v : FinitePlace K) (x : Fin n → K) : ℝ := ⨆ i : Fin n, v (x i)

def relativeLogHeight_1 (x : Fin n → K) : ℝ :=
  (∏ w : InfinitePlace K, infiniteNorm_1 w x ^ w.mult) * ∏ᶠ v : FinitePlace K, finite_place_vector_value v x

def affineHeight_1 (x : Fin n → K) : ℝ := Real.log (relativeLogHeight_1 x) / (Module.finrank ℚ K : ℝ)

def formHeight_1 (l : Fin n → K) : ℝ := affineHeight_1 (Fin.cons 1 l : Fin (n + 1) → K)

def listHeight_1 {R : ℕ} (L : Fin R → Fin n → K) : ℝ := ⨆ r : Fin R, formHeight_1 (L r)

def finite_place_finset_weight (T : Finset (FinitePlace K)) : ℝ :=
  ∏ v ∈ T, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)

def transfer_derivation_bounds {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K)) : ℝ :=
  1 + listHeight_1 L + Real.log |(discr K : ℝ)| + Real.log (finite_place_finset_weight T)

def lhs {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (h_loc_6440 : InfinitePlace K → Fin n → Fin R) (arithmetic_parameter_bound_3 : FinitePlace K → Fin n → Fin R) (x : Fin n → K) : ℝ :=
  (∏ w : InfinitePlace K, ∏ i : Fin n, (w (L (h_loc_6440 w i) ⬝ᵥ x) / infiniteNorm_1 w x) ^ w.mult) *
    ∏ v ∈ T, ∏ i : Fin n, v (L (arithmetic_parameter_bound_3 v i) ⬝ᵥ x) / finite_place_vector_value v x

def Fra_100 {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (h_loc_6440 : InfinitePlace K → Fin n → Fin R) (arithmetic_parameter_bound_3 : FinitePlace K → Fin n → Fin R) : Prop :=
  (∀ w, LinearIndependent K fun i => L (h_loc_6440 w i)) ∧ ∀ v ∈ T, LinearIndependent K fun i => L (arithmetic_parameter_bound_3 v i)

def effective_subspace_bound_1 (n R d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
      (h_loc_6440 : InfinitePlace K → Fin n → Fin R) (arithmetic_parameter_bound_3 : FinitePlace K → Fin n → Fin R), Fra_100 L T h_loc_6440 arithmetic_parameter_bound_3 →
    ∀ x : Fin n → K, x ≠ 0 →
      lhs L T h_loc_6440 arithmetic_parameter_bound_3 x ≤ relativeLogHeight_1 x ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) → (A : ℝ) * transfer_derivation_bounds L T < affineHeight_1 x →
      ∃ y : Fin n → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ affineHeight_1 y ≤ A * transfer_derivation_bounds L T

def exists_effective_subspace_bound_of_two_le : Prop := ∀ n R d t : ℕ, 2 ≤ n → ∃ A : ℕ, effective_subspace_bound_1 n R d t A

def effective_subspace_bound_2 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n R d t : ℕ, 2 ≤ n → effective_subspace_bound_1 n R d t (A n R d t)

def effective_subspace_condition : Prop :=
  ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧ effective_subspace_bound_2 fun n R d t => A (n, R, d, t)

def effective_subspace_uniform_bound (n R d t A B : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
      (h_loc_6440 : InfinitePlace K → Fin n → Fin R) (arithmetic_parameter_bound_3 : FinitePlace K → Fin n → Fin R), Fra_100 L T h_loc_6440 arithmetic_parameter_bound_3 →
    ∀ x : Fin n → K, x ≠ 0 →
      lhs L T h_loc_6440 arithmetic_parameter_bound_3 x ≤ relativeLogHeight_1 x ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) → (A : ℝ) * transfer_derivation_bounds L T < affineHeight_1 x →
      ∃ y : Fin n → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ affineHeight_1 y ≤ B * (1 + listHeight_1 L)

def exists_uniform_effective_subspace_bound : Prop := ∃ B : ℕ → ℕ, ∀ n R d t : ℕ, 2 ≤ n → ∃ A : ℕ, effective_subspace_uniform_bound n R d t A (B n)

def uniform_effective_subspace_bounds (A : ℕ → ℕ → ℕ → ℕ → ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ n R d t : ℕ, 2 ≤ n → effective_subspace_uniform_bound n R d t (A n R d t) (B n)

def effective_subspace_theorem : Prop :=
  ∃ (A : ℕ × ℕ × ℕ × ℕ → ℕ) (B : ℕ → ℕ), Computable A ∧ Computable B ∧
    uniform_effective_subspace_bounds (fun n R d t => A (n, R, d, t)) B

def integer_vector_height (x : Fin n → ℤ) : ℝ := ⨆ i : Fin n, |(x i : ℝ)|

def linear_forms_height_1 {F : Type} [Field F] [NumberField F] {R : ℕ} (L : Fin R → Fin n → F) : ℝ :=
  1 + listHeight_1 L + Real.log |(discr F : ℝ)|

def analytic_hypersurface_estimate (n R d t A : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ (σ : F →+* ℂ)
    (L : Fin R → Fin n → F) (f : Fin n → Fin R), LinearIndependent F (fun i => L (f i)) →
    ∀ x : Fin n → ℤ, x ≠ 0 →
      ∏ i : Fin n, ‖∑ j : Fin n, σ (L (f i) j) * (x j : ℂ)‖ ≤ integer_vector_height x ^ (-(1 / ((t : ℝ) + 1))) →
      (A : ℝ) * linear_forms_height_1 L < Real.log (integer_vector_height x) →
      ∃ y : Fin n → ℤ, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ Real.log (integer_vector_height y) ≤ A * linear_forms_height_1 L

def effective_subspace_bound_3 : Prop := ∀ n R d t : ℕ, 2 ≤ n → ∃ A : ℕ, analytic_hypersurface_estimate n R d t A

def effective_subspace_bound (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n R d t : ℕ, 2 ≤ n → analytic_hypersurface_estimate n R d t (A n R d t)

def exists_computable_subspace_bound : Prop :=
  ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧ effective_subspace_bound fun n R d t => A (n, R, d, t)

end w_arith.Roth_1.Subspace_1
