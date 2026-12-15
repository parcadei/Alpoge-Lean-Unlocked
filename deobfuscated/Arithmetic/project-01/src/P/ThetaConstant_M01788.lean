import P.NumberFieldIdealCondition_M38924

namespace NumberFieldEmbeddings_1

open NumberField Height Matrix Module Eff_100

variable {g : ℕ}

noncomputable def theta_constant (Ω : Matrix (Fin g) (Fin g) ℂ) (c : (Fin g → Fin 8) × (Fin g → Fin 8)) : ℂ :=
  ∑' n : Fin g → ℤ, Complex.exp (Real.pi * Complex.I * ((fun i => n i + (c.1 i : ℂ) / 8) ⬝ᵥ
    (Ω *ᵥ (fun i => n i + (c.1 i : ℂ) / 8) + fun i => (c.2 i : ℂ) / 4)))

def period_matrix_height_condition (H : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) : Prop := ∃ (L : Equ_100) (_ : NumberField L) (i : L →+* ℂ) (y : _ → L)
  (κ : ℂ), theta_constant Ω = κ • (i ∘ y) ∧ finrank ℚ L ≤ H ∧ mulHeight y ≤ H

def period_matrix_relations (R : List (List ℤ)) (Ω : Matrix (Fin g) (Fin g) ℂ) : Prop := ∀ c c', ∃ l ∈ R, (∃ a ∈ l, a ≠ 0) ∧
  l.foldr (fun (a : ℤ) s => a + theta_constant Ω c / theta_constant Ω c' * s) 0 = 0

def uniform_binary_condition (P : ℕ → ℕ → Prop) : Prop := ∃ (H : ℕ → ℕ) (R : ℕ → List (List ℤ)), Computable H ∧ Computable R ∧
  ∀ (n : ℕ) (K : Equ_100) [NumberField K] (A : Abe_100 K) (σ : K →+* ℂ) (U : _) (t : Fin (dim A) → _) (u : _ →+ WittCoordinateLift A σ),
    P (dim A) (finrank ℚ K) → finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n → dim A ≤ n →
    (∀ (w : Pad_200 K) (E : TaggedMatrixPreservation w), n < E.p → iterated_derivative_bound A w) → AbelianUniformizationCondition (U := U) t u →
    ∃ (Ω : Matrix (Fin (8 * dim A)) (Fin (8 * dim A)) ℂ) (N : Matrix _ (Fin (dim A)) ℂ) (Q : Matrix _ _ ℂ),
      ComplexArithmetic.K.Adj_101 Ω ∧ (∀ z, u (Q *ᵥ N *ᵥ z) = u z) ∧
      (∀ m : _ ⊕ Fin (8 * dim A) → ℤ, u (Q *ᵥ fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) = 0) ∧
      (∀ z, u z = 0 ↔ ∃ m : _ ⊕ Fin (8 * dim A) → ℤ, N *ᵥ z = fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) ∧
      period_matrix_height_condition (H n) Ω ∧ period_matrix_relations (R n) Ω

def period_matrix_height_and_relations : Prop := ∃ (H : ℕ → ℕ) (R : ℕ → List (List ℤ)), Computable H ∧ Computable R ∧
  ∀ (n : ℕ) (K : Equ_100) [NumberField K] (A : Abe_100 K) (σ : K →+* ℂ) (U : _) (t : Fin (dim A) → _) (u : _ →+ WittCoordinateLift A σ)
    (Ω N : Matrix (Fin (dim A)) (Fin (dim A)) ℂ), finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n → dim A ≤ n →
    (∀ (w : Pad_200 K) (E : TaggedMatrixPreservation w), n < E.p → iterated_derivative_bound A w) → AbelianUniformizationCondition (U := U) t u → ComplexArithmetic.K.Adj_101 Ω → N.det ≠ 0 →
    (∀ z, u (N *ᵥ z) = 0 → ∃ m : _ ⊕ Fin (dim A) → ℤ, z = fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) →
    (∀ m : _ ⊕ Fin (dim A) → ℤ, n.factorial • u (N *ᵥ fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) = 0) →
    period_matrix_height_condition (H n) Ω ∧ period_matrix_relations (R n) Ω

def number_field_matrix_condition_3 : Prop :=
  (divisible_level_degree_height_bounds → ∀ g d, uniform_binary_condition fun g' d' => g' = g ∧ d' ≤ d) ∧ (number_field_ideal_condition_7 → uniform_binary_condition fun _ _ => True) ∧
    ∀ M C, computable_uniform_ideal_bound → Computable M → Computable₂ C → polynomial_growth_bounds_compatible M C → period_matrix_height_and_relations

end NumberFieldEmbeddings_1
