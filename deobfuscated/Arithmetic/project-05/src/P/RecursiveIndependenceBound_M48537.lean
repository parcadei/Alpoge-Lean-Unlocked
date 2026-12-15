module
public import P.AbcPolynomialBound_M44426

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField

def height_independence_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (σ : F →+* ℂ) (β : F), β ≠ 0 →
    Real.exp (-((Module.finrank ℚ F : ℝ) * formHeight_1 ![β])) ≤ ‖σ β‖

def form_height_integer_linear_combination_le : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (α : Fin n → F) (x : Fin n → ℤ), x ≠ 0 →
    formHeight_1 ![∑ i, α i * (x i : F)] ≤ formHeight_1 α + Real.log (n * integer_vector_height x)

def linear_forms_bound_spec : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (m : ℕ) (α : Fin (m + 1) → F) (y x : Fin (m + 1) → ℤ),
    y ≠ 0 → y ⬝ᵥ x = 0 → ∃ (α' : Fin m → F) (x' : Fin m → ℤ),
      ∑ i, α' i * (x' i : F) = ∑ i, α i * (x i : F) ∧ integer_vector_height x' ≤ integer_vector_height x ∧
        formHeight_1 α' ≤ formHeight_1 α + Real.log (2 * integer_vector_height y)

def augmented_coordinate_family {F : Type} [Field F] {n : ℕ} (α : Fin n → F) : Fin (n + 1) → Fin n → F :=
  Fin.cons α fun j => Pi.single j 1

def insert_index {n : ℕ} (i₀ : Fin n) : Fin n → Fin (n + 1) := fun i => if i = i₀ then 0 else i.succ

def independence_condition_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (α : Fin n → F) (i₀ : Fin n), α i₀ ≠ 0 →
    LinearIndependent F (fun i => augmented_coordinate_family α (insert_index i₀ i)) ∧ linear_forms_height_1 (augmented_coordinate_family α) = field_tuple_height α ∧
      ∀ (σ : F →+* ℂ) (x : Fin n → ℤ),
        ∏ i : Fin n, ‖∑ j : Fin n, σ (augmented_coordinate_family α (insert_index i₀ i) j) * (x j : ℂ)‖ ≤
          ‖∑ j, σ (α j) * (x j : ℂ)‖ * integer_vector_height x ^ (n - 1)

def form_and_integer_vector_height_bounds : Prop :=
  (∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (α : Fin n → F), 0 ≤ formHeight_1 α ∧ 1 + formHeight_1 α ≤ field_tuple_height α) ∧
    ∀ (n : ℕ) (x : Fin n → ℤ), x ≠ 0 → 1 ≤ integer_vector_height x

def recursive_independence_bound (A : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | 1, d, _ => d
  | m + 2, d, t =>
    max (d * (m + 3 + A (m + 2) (m + 3) d t)) (recursive_independence_bound A (m + 1) d t * (2 + A (m + 2) (m + 3) d t))

end w_arith.Roth_1.Subspace_1
