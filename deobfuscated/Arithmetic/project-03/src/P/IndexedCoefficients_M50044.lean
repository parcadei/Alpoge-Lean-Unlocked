module
public import P.RecursiveIndependenceBound_M48537

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField

def power_vector {F : Type} [Field F] (k : ℕ) (α : F) : Fin (k + 1) → F := fun j => α ^ (j : ℕ)

def indexed_coefficients (k : ℕ) (P : Polynomial ℤ) : Fin (k + 1) → ℤ := fun j => P.coeff j

def number_field_polynomial_condition_219 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (k : ℕ) (α : F), formHeight_1 (power_vector k α) ≤ k * formHeight_1 ![α]

def polynomial_height_estimate_4 : Prop :=
  ∀ (F : Type) [Field F] (σ : F →+* ℂ) (k : ℕ) (α : F) (P : Polynomial ℤ), P.natDegree ≤ k →
    Polynomial.aeval (σ α) P = ∑ j, σ (power_vector k α j) * (indexed_coefficients k P j : ℂ)

def univariate_height_condition : Prop :=
  ∀ (k : ℕ) (P : Polynomial ℤ), P ≠ 0 → P.natDegree ≤ k →
    1 ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure ∧
      integer_vector_height (indexed_coefficients k P) ≤ 2 ^ k * (P.map (Int.castRingHom ℂ)).mahlerMeasure

def polynomial_degree_estimate_18 : Prop :=
  ∀ (k : ℕ) (P : Polynomial ℤ), P.natDegree ≤ k → ∀ a β : ℂ, Polynomial.aeval β P = 0 →
    ‖Polynomial.aeval a P‖ ≤ ‖a - β‖ * 2 ^ k * max 1 ‖a‖ ^ k * (P.map (Int.castRingHom ℂ)).mahlerMeasure

def uniform_polynomial_bound_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (σ : F →+* ℂ) (α : F),
    max 1 ‖σ α‖ ≤ Real.exp ((Module.finrank ℚ F : ℝ) * formHeight_1 ![α])

def number_field_polynomial_property_14 : Prop :=
  ∀ (k : ℕ) (P : Polynomial ℤ), P ≠ 0 → P.natDegree ≤ k → ∀ a b : ℂ, Polynomial.aeval a P = 0 →
    Polynomial.aeval b P = 0 → a ≠ b →
      Real.exp (-((k : ℝ) * (k + 2))) * (P.map (Int.castRingHom ℂ)).mahlerMeasure ^ (-(k : ℝ)) ≤ ‖a - b‖

def successor_index_growth_bound (A : ℕ → ℕ → ℕ → ℕ) (k d t : ℕ) : ℕ := A (k + 1) d t * (k + 1) + k * d + 2 * k * (k + 2) + 1

end w_arith.Roth_1.Subspace_1
