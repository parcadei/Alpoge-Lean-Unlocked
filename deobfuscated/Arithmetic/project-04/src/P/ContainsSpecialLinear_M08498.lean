import P.PolynomialSizeBounds_M73592

noncomputable section

namespace w_arith.ArithmeticExtensions_1

open MvPolynomial NumberField Module Height V.SchemeSetting_1 V.EffectiveForm_1 HeightTransfer_1

variable {M : ℕ}

def complement_jacobian (X : EquivariantResidueModel M) (u : Fin X.n → X.K) : X.K := (Matrix.of fun i j => X.D j (u i)).det

def Regular_1 (X : EquivariantResidueModel M) (m : ℕ) (f : X.K) : Prop := ∀ O : ValuationSubring X.K, IsDivisorial_1 ℚ X.n O →
  ∃ u : Fin X.n → X.K, (∀ l, u l ∈ O) ∧ complement_jacobian X u ≠ 0 ∧ f / complement_jacobian X u ^ m ∈ O

def ContainsSpecialLinear_1 (X : EquivariantResidueModel M) (m : ℕ) : Prop := ∃ q : X.K, q ≠ 0 ∧ ∀ i, Regular_1 X m (X.x i * q)

def eq_zero_of_infinite_zeros_fwd_diff (E : Set (MvPolynomial (Fin (M + 1)) ℤ)) (ρ : MvPolynomial (Fin (M + 1)) ℤ) (F : Type) [Field F] :
    Set (Fin (M + 1) → F) := {z | z 0 = 1 ∧ (∀ P ∈ E, aeval z P = 0) ∧ aeval z ρ ≠ 0}

variable (G : ℕ → ℕ)

def valuation_condition_on_number_fields_1 : Prop := ∀ (g M r N m k : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
  (p : Fin N → MvPolynomial (Fin (M + 1)) ℤ) (X : EquivariantResidueModel M) (q : X.K), Data_1 g B e p → X.Pol_100 g → m + k ≤ g →
  (∃ j, aeval X.x (B j) ≠ 0) → q ≠ 0 → (∀ i, X.Wei_100 B m k (aeval X.x (p i) * q)) →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), Specialises_1 X.x y →
    Exceptional_1 (G g) (y ∘ X.T) ∨ logHeight (fun i => aeval y (p i)) ≤ m * count_1 B e y +
      (k + 1 / (g + 1) : ℝ) * logHeight y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def log_height_bound_in_terms_of_discriminant : Prop := ∀ (g M : ℕ) (E : Set (MvPolynomial (Fin (M + 1)) ℤ)) (ρ : MvPolynomial (Fin (M + 1)) ℤ),
  M ≤ g → (∀ P ∈ E, Bounded_1 g P) → (∀ (F : Type) [Field F] [NumberField F], (eq_zero_of_infinite_zeros_fwd_diff E ρ F).Finite) →
  (∀ X : EquivariantResidueModel M, 2 ≤ X.n → X.x ∈ eq_zero_of_infinite_zeros_fwd_diff E ρ X.K → ∃ m ≤ g, ContainsSpecialLinear_1 X m) →
  ∀ (F : Type) [Field F] [NumberField F], ∀ y ∈ eq_zero_of_infinite_zeros_fwd_diff E ρ F,
    logHeight y ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def ExplicitInequalities_1 : Prop := (valuation_condition_on_number_fields_1 fun g => ack 18 (g + 5)) ∧ log_height_bound_in_terms_of_discriminant fun g => ack 20 (g + 5)

end w_arith.ArithmeticExtensions_1
