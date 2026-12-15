import P.PolynomialSizeBounds_M73592

noncomputable section

namespace w_arith.HeightTransfer_1

open MvPolynomial NumberField Module Height V.EffectiveForm_1

variable {M r N : ℕ}

def EquivariantResidueModel.residue_model_polynomial_vector_condition (X : EquivariantResidueModel M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (m k : ℕ) (v : Fin N → X.K) : Prop :=
  ∃ (s : ℕ) (q : X.K), 0 < s ∧ q ≠ 0 ∧ ∀ i, X.Wei_100 B (m * s) (k * s) (v i ^ s * q)

def EquivariantResidueModel.residue_model_polynomial_condition_2 (X : EquivariantResidueModel M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (a b : ℕ) (v : Fin N → X.K) : Prop :=
  ∀ t, X.residue_model_polynomial_vector_condition B (a * t) (b * t + 1) fun i => v i ^ t

def packing_polynomial_relation_1 : Prop := ∀ (M r N m k : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) (X : EquivariantResidueModel M)
  (v : Fin N → X.K), (∀ j, (B j).IsHomogeneous (e j)) → (∃ j, aeval X.x (B j) ≠ 0) → X.residue_model_polynomial_vector_condition B m k v →
    ∃ q ≠ (0 : X.K), ∀ i, X.Wei_100 B (m + 1) (k + (X.n + 1)) (v i * q)

variable (G : ℕ → ℕ)

def number_field_mv_polynomial_hypothesis : Prop := ∀ (g M r N a b : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
  (p : Fin N → MvPolynomial (Fin (M + 1)) ℤ) (X : EquivariantResidueModel M), Data_1 g B e p → X.Pol_100 g → a + b ≤ g →
  (∃ j, aeval X.x (B j) ≠ 0) → (X.residue_model_polynomial_condition_2 B a b fun i => aeval X.x (p i)) →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), Specialises_1 X.x y →
    Exceptional_1 (G (g + finrank ℚ F)) (y ∘ X.T) ∨ logHeight (fun i => aeval y (p i)) ≤
      (a + 1 / (g + 1) : ℝ) * (count_1 B e y + Real.log |(discr F : ℝ)|) + (b + 1 / (g + 1) : ℝ) * logHeight y +
        G (g + finrank ℚ F)

def number_field_polynomial_condition_198 : Prop := ∀ (g M r N a b : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
  (p : Fin N → MvPolynomial (Fin (M + 1)) ℤ), Data_1 g B e p → a + b ≤ g →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), y 0 = 1 → (∃ j, aeval y (B j) ≠ 0) →
    (∀ X : EquivariantResidueModel M, 0 < X.n → Specialises_1 X.x y → (∀ ρ, Bounded_1 g ρ → aeval y ρ = 0 → aeval X.x ρ = 0) →
      X.residue_model_polynomial_condition_2 B a b fun i => aeval X.x (p i)) →
    logHeight (fun i => aeval y (p i)) ≤ (a + 1 / (g + 1) : ℝ) * (count_1 B e y + Real.log |(discr F : ℝ)|) +
      (b + 1 / (g + 1) : ℝ) * logHeight y + G (g + finrank ℚ F)

def number_field_polynomial_condition_218 : Prop := Computable (jump_1 const) ∧ number_field_mv_polynomial_hypothesis (jump_1 const) ∧ number_field_polynomial_condition_198 (jump_1 const)

end w_arith.HeightTransfer_1
