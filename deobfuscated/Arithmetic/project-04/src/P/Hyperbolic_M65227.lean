import P.Value_M39369
import P.PolynomialRelationCondition_M53518

noncomputable section

namespace w_arith.ValuedPolynomialExtensions

open MvPolynomial NumberField Module Height V.SchemeSetting_1 V.EffectiveForm_1 HeightTransfer_1 Hyperbolic_1 Brody_1

def residue_model_polynomial_condition_1 {M r : ℕ} (X : EquivariantResidueModel M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : ℕ) : Prop :=
  Log_1.IsLogGeneralType_1 (fun j => map (algebraMap ℤ ℚ) (B j)) e X.x X.n

variable (G : ℕ → ℕ)

def height_transfer_condition_1 : Prop := ∀ (g M r e : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (X : EquivariantResidueModel M),
  Data_1 g B (fun _ => e) ![] → X.Pol_100 g → (∃ j, aeval X.x (B j) ≠ 0) → residue_model_polynomial_condition_1 X B e →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), Specialises_1 X.x y → Exceptional_1 (G g) (y ∘ X.T) ∨
    logHeight y ≤ G g * count_1 B (fun _ => e) y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def height_bound_or_residue_model : Prop := ∀ (g M r e : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ), Data_1 g B (fun _ => e) ![] →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), y 0 = 1 → (∃ j, aeval y (B j) ≠ 0) →
    logHeight y ≤ G g * count_1 B (fun _ => e) y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ∨
      ∃ X : EquivariantResidueModel M, 0 < X.n ∧ X.Pol_100 (G g) ∧ Specialises_1 X.x y ∧
        (∀ ρ, Bounded_1 g ρ → aeval y ρ = 0 → aeval X.x ρ = 0) ∧ ¬ residue_model_polynomial_condition_1 X B e

def boundary_discriminant_height_bound : Prop := ∀ (g M r s e a' t : ℕ) (E : Fin s → MvPolynomial (Option (Fin (M + 1))) ℤ) (a : Fin s → ℕ)
  (B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ) (h : MvPolynomial (Option (Fin (M + 1))) ℤ), M + r ≤ g →
  (∀ i, IsForm_1 g (a i) (E i)) → (∀ j, IsForm_1 g e (B j)) → IsForm_1 t a' h →
  ∀ (F : Type) [Field F] [NumberField F] (σ : F →+* ℂ) (θ : 𝓞 F), Exceptional_1 g ![(θ : F)] →
    height_exceptional_set_condition (con_100 (σ θ) E B) {x | value_1 (σ θ) x h = 0} → ∀ y ∈ con_100 (θ : F) E B, value_1 (θ : F) y h ≠ 0 →
      logHeight y ≤ G g * boundary_1 (θ : F) B (fun _ => e) y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def projective_valuation_matrix_condition : Prop := height_transfer_condition_1 fun g => ack 19 (g + 5)

def dyadic_derivation_condition : Prop := height_bound_or_residue_model fun g => ack 21 (g + 5)

def Hyperbolic_1 : Prop := boundary_discriminant_height_bound fun g => ack 21 (g + 5)

end w_arith.ValuedPolynomialExtensions
