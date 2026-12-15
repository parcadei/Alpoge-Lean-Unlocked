module
public import P.RecursiveIndependenceBound_M48537

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField

def augmented_matrix {F : Type} [Field F] {n : ℕ} (α : Fin n → F) : Fin (n + 1) → Fin (n + 1) → F :=
  Fin.cons (Pi.single 0 1) fun i => Fin.cons (α i) (-Pi.single i 1)

def integer_approximation_vector {F : Type} [Field F] {n : ℕ} (σ : F →+* ℝ) (α : Fin n → F) (q : ℤ) : Fin (n + 1) → ℤ :=
  Fin.cons q fun i => round ((q : ℝ) * σ (α i))

def linear_independence_degree_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (α : Fin n → F) (σ : F →+* ℝ) (q : ℤ),
    LinearIndependent F (fun i => augmented_matrix α (id i)) ∧ linear_forms_height_1 (augmented_matrix α) ≤ field_tuple_height α ∧
      ∏ i : Fin (n + 1), ‖∑ j : Fin (n + 1), (Complex.ofRealHom.comp σ) (augmented_matrix α (id i) j) *
          (integer_approximation_vector σ α q j : ℂ)‖ = |(q : ℝ)| * ∏ i, abc_error_term (q * σ (α i))

def linear_independence_height_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (α : Fin n → F) (σ : F →+* ℝ) (q : ℤ), q ≠ 0 →
    integer_vector_height (integer_approximation_vector σ α q) ≤ 2 * Real.exp ((Module.finrank ℚ F : ℝ) * formHeight_1 α) * |(q : ℝ)|

def linear_independence_bound_condition_1 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (α : Fin n → F) (σ : F →+* ℝ),
    LinearIndependent ℚ (Fin.cons 1 α : Fin (n + 1) → F) → ∀ q : ℤ, q ≠ 0 → ∀ i,
      Real.exp (-((Module.finrank ℚ F : ℝ) * (formHeight_1 α + Real.log (2 * integer_vector_height (integer_approximation_vector σ α q))))) ≤
        abc_error_term (q * σ (α i))

def linear_independence_condition_4 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (α : Fin n → F) (σ : F →+* ℝ),
    LinearIndependent ℚ (Fin.cons 1 α : Fin (n + 1) → F) → ∀ q : ℤ, q ≠ 0 →
    ∀ y : Fin (n + 1) → ℤ, y ≠ 0 → y ⬝ᵥ integer_approximation_vector σ α q = 0 →
      Real.log |(q : ℝ)| ≤ Real.log ((n : ℝ) + 1) + Real.log (integer_vector_height y) +
        (Module.finrank ℚ F : ℝ) * (formHeight_1 α + Real.log (((n : ℝ) + 1) * integer_vector_height y))

def augmented_matrix_bound_of_shifted_parameters (A : ℕ → ℕ → ℕ → ℕ → ℕ) (n d t : ℕ) : ℕ :=
  (1 + d) + n * d * (3 + d + ((n + 1) + A (n + 1) (n + 1) d (2 * t + 1) +
    d * (n + 2 + A (n + 1) (n + 1) d (2 * t + 1))))

end w_arith.Roth_1.Subspace_1
