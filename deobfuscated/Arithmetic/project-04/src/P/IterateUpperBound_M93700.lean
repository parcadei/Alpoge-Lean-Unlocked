import P.Value_M39369
import P.ProjectiveKobayashiChain_M18323

noncomputable section

namespace w_arith.ProjectiveHeights_1

open MvPolynomial NumberField Module Height V.SchemeSetting_1 V.EffectiveForm_1 HeightTransfer_1 Hyperbolic_1 Brody_1

def zerosAt_1 {M : ℕ} {R : Type} [CommRing R] (θ : R) (E : Set (MvPolynomial (Option (Fin (M + 1))) ℤ)) :
    Set (Fin (M + 1) → R) := {y | y ≠ 0 ∧ ∀ P ∈ E, value_1 θ y P = 0}

variable (G : ℕ → ℕ)

def height_alternative_with_auxiliary_family : Prop := ∀ (g M r m : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) (X : EquivariantResidueModel M)
  (f : Fin (X.n + 1) → X.K), Data_1 g B e ![] → X.Pol_100 g → 0 < m → m ≤ g → (∃ j, aeval X.x (B j) ≠ 0) →
  (∀ i, X.Wei_100 B m 0 (f i)) → (AlgebraicIndependent ℚ fun i : Fin X.n => f i.succ / f 0) →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), Specialises_1 X.x y → Exceptional_1 (G g) (y ∘ X.T) ∨
    logHeight y ≤ G g * count_1 B e y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def height_transfer_condition_1 : Prop := ∀ (g M : ℕ) (X : EquivariantResidueModel M), M ≤ g → X.Pol_100 g → IsGeneralType_1 ℚ X.K X.n →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), Specialises_1 X.x y → Exceptional_1 (G g) (y ∘ X.T) ∨
    logHeight y ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def height_bound_or_residue_model : Prop := ∀ g M : ℕ, M ≤ g → ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), y 0 = 1 →
  logHeight y ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ∨ ∃ X : EquivariantResidueModel M, 0 < X.n ∧ X.Pol_100 (G g) ∧
    Specialises_1 X.x y ∧ (∀ ρ, Bounded_1 g ρ → aeval y ρ = 0 → aeval X.x ρ = 0) ∧ ¬ IsGeneralType_1 ℚ X.K X.n

def boundary_discriminant_height_bound : Prop := ∀ (g M : ℕ) (E : Set (MvPolynomial (Option (Fin (M + 1))) ℤ)), M ≤ g →
  (∀ P ∈ E, ∃ a, IsForm_1 g a P) → ∀ (F : Type) [Field F] [NumberField F] (σ : F →+* ℂ) (θ : F), Exceptional_1 g ![θ] →
    ∀ y ∈ zerosAt_1 θ E, (NoEntireCurve_1 (zerosAt_1 (σ θ) E) ∨ ∃ (s a : ℕ) (h : MvPolynomial (Option (Fin (M + 1))) ℤ),
      IsForm_1 s a h ∧ value_1 θ y h ≠ 0 ∧ height_exceptional_set_condition (zerosAt_1 (σ θ) E) {x | value_1 (σ θ) x h = 0}) →
      logHeight y ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def IterateUpperBound : Prop := height_alternative_with_auxiliary_family fun g => ack 19 (g + 5)

def projective_valuation_matrix_condition : Prop := height_transfer_condition_1 fun g => ack 19 (g + 5)

def dyadic_derivation_condition : Prop := height_bound_or_residue_model fun g => ack 21 (g + 5)

def Hyperbolic_1 : Prop := boundary_discriminant_height_bound fun g => ack 21 (g + 6)

end w_arith.ProjectiveHeights_1
