module
public import P.TwistedDerivative_M05115
import P.FiniteDerivationApply_M58525

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.AbsoluteValueFamily

open w_arith.V w_arith.V.bombieri_lang_height_hypothesis w_arith.V.EffectiveHeightBounds

private def log_jacobian_coordinate_derivation {M : Type} [Field M] [CharZero M] {s : ℕ} (D : Fin s → Derivation ℚ M M) (τ : Fin s → M)
    (b : Fin s) : Derivation ℚ M M :=
  ∑ a, ((Matrix.of fun a i => D a (τ i) / τ i).adjugate b a / der_108 D τ) • D a

private theorem derivative_div_eq_twisted_derivative {M : Type} [Field M] [CharZero M] {s : ℕ} (D : Fin s → Derivation ℚ M M)
    (τ : Fin s → M) (b : Fin s) (f : M) : log_jacobian_coordinate_derivation D τ b f / f = twisted_derivative D τ b f :=
  log_derivation_eq_jacobian_ratio D τ b f

private theorem twisted_derivative_bound_iff {M : Type} [Field M] [CharZero M] (O : ValuationSubring M) (strict : Prop) {s : ℕ}
    (D : Fin s → Derivation ℚ M M) (τ : Fin s → M) (b : Fin s) (f : M) :
    valuation_le_one_and_strict_if_unit_value O strict (twisted_derivative D τ b f) f ↔ log_derivative_valuation_condition O strict (log_jacobian_coordinate_derivation D τ b) f := by
  unfold valuation_le_one_and_strict_if_unit_value log_derivative_valuation_condition
  rw [derivative_div_eq_twisted_derivative]

theorem log_coefficient_bound : coefficient_bound_6 := by
  intro G hG E _ O g s γ _ c D τ b hq hc _ strict hf x hx hxs
  have h := hG E O g γ c hq hc strict (log_jacobian_coordinate_derivation D τ b)
    (fun f hf' pairing_sub_left => (twisted_derivative_bound_iff O strict D τ b f).1 (hf f hf' pairing_sub_left)) x hx hxs
  exact (twisted_derivative_bound_iff O strict D τ b x).2 h

end w_arith.Variants_1.residue_model_polynomial_vector_condition.AbsoluteValueFamily
