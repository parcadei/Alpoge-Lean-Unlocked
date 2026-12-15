import P.Hyperbolic_M65227
import P.BombieriLangConjecture_M17540

noncomputable section

namespace w_arith.ValuedPolynomialExtensions

open MvPolynomial NumberField Module Height V.SchemeSetting_1 V.EffectiveForm_1 HeightTransfer_1 Hyperbolic_1 Brody_1

variable {M r : ℕ}

def projective_chart_condition_1 (X : EquivariantResidueModel M) (O : ValuationSubring X.K) (b : Fin (M + 1)) : Prop :=
  (∀ q : ℚ, algebraMap ℚ X.K q ∈ O) ∧ X.x b ≠ 0 ∧ ∀ i, X.x i / X.x b ∈ O

def uniform_polynomial_criterion (X : EquivariantResidueModel M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (O : ValuationSubring X.K) (b : Fin (M + 1)) : Prop :=
  ∃ j, O.valuation (aeval (fun i => X.x i / X.x b) (B j)) = 1

def residue_model_polynomial_condition (X : EquivariantResidueModel M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) : Prop := ∃ (m : ℕ) (f : Fin (X.n + 1) → X.K),
  (AlgebraicIndependent ℚ fun i : Fin X.n => f i.succ / f 0) ∧ ∀ i O b, projective_chart_condition_1 X O b → ∃ u : Fin X.n → X.K,
    (∀ l, u l ≠ 0) ∧ O.valuation (f i) ≤ O.valuation (X.hilbert_growth_and_card_bound u) ^ m ∧ (uniform_polynomial_criterion X B O b → ∀ l, O.valuation (u l) = 1)

def residue_model_condition_of_off_boundary : Prop := ∀ (M r N s d : ℕ) (X : EquivariantResidueModel M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (k : Type) [Field k]
  [NumberField k] [Algebra k X.K] (g : Fin s → MvPolynomial (Fin N) k) (x : Fin N → X.K), 0 < X.n →
  Log_1.IsLogGeneralType_1 g d x X.n → (∀ O b, projective_chart_condition_1 X O b → uniform_polynomial_criterion X B O b → Log_1.OffBoundary_1 g d x O) → residue_model_polynomial_condition X B

def number_field_valuation_condition_46 : Prop := bombieri_lang_conjecture_15 → residue_model_condition_of_off_boundary

def finite_valuation_bound_6 : Prop := residue_model_condition_of_off_boundary → ∀ (M r e : ℕ) (X : EquivariantResidueModel M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ), 0 < X.n →
  (∀ j, (B j).IsHomogeneous e) → residue_model_polynomial_condition_1 X B e → residue_model_polynomial_condition X B

def FiltrationBreakpoints (m₀ : ℕ → ℕ) : Prop := ∀ (M r : ℕ) (X : EquivariantResidueModel M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ),
  0 < X.n → (∀ j, (B j).IsHomogeneous (e j)) → (∃ j, aeval X.x (B j) ≠ 0) → residue_model_polynomial_condition X B →
    ∃ f : Fin (X.n + 1) → X.K, (∀ i, X.Wei_100 B (m₀ X.n) 0 (f i)) ∧
      AlgebraicIndependent ℚ fun i : Fin X.n => f i.succ / f 0

def log_height_bound_of_nonvanishing (G : ℕ → ℕ) : Prop := ∀ (g M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ),
  Data_1 g B e ![] → ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), y 0 = 1 → (∃ j, aeval y (B j) ≠ 0) →
    logHeight y ≤ G g * count_1 B e y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ∨
      ∃ X : EquivariantResidueModel M, 0 < X.n ∧ X.Pol_100 (G g) ∧ Specialises_1 X.x y ∧
        (∀ ρ, Bounded_1 g ρ → aeval y ρ = 0 → aeval X.x ρ = 0) ∧ ¬ residue_model_polynomial_condition X B

def valued_polynomial_bound_lifting : Prop := bombieri_lang_conjecture_17 → Log_1.bombieri_lang_height_bound_1 → residue_model_condition_of_off_boundary →
  ∀ G G', Lift G G' → log_height_bound_of_nonvanishing G → boundary_discriminant_height_bound G'

end w_arith.ValuedPolynomialExtensions
