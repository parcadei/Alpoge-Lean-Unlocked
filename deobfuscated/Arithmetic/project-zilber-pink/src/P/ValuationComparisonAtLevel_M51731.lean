import P.PairingConditionOfAbsDetLe_M61201

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1
open MvPolynomial
open W hiding valuation_comparison_at_level derivation_field_condition exists_common_zero_with_prescribed_values intermediate_field_valuation_condition_19
open SiegelGeometry.F (Alg_100)

section
variable {e : ℕ} (t : Fin e → ℂ)
def valuation_comparison_at_level (O : ValuationSubring ℂ) : Prop := ∀ p : MvPolynomial (Fin e) ℂ, (∀ μ, p.coeff μ ∈ Alg_100) → ∀ ρ : ℂ,
  (ρ * eval t p ∈ O ↔ ∀ μ, ρ * p.coeff μ ∈ O)
def derivation_field_condition (δ : Fin e → Derivation ℚ ℂ ℂ) (ν : ℕ) (E : Subfield ℂ) : Prop :=
  ∀ O, valuation_comparison_at_level t O → ∀ f ∈ E, ∀ j, ν * (δ j f / f) ∈ O
end
def intermediate_field_valuation_condition_19 : Prop := ∀ e, ∃ c : ℝ, ∀ (t : Fin e → ℂ) (k : ℕ) (B : ℝ) (a : ℂ), AlgebraicIndependent ℚ t →
  Int (Set.univ : Set Unit) Alg_100 k (fun _ => a) (fun _ => (Fin.cons 1 t : Fin (e + 1) → ℂ)) → (∀ O, valuation_comparison_at_level t O → a ∈ O) →
  hol_101 t 2 (Real.exp B) a → BoundedArithmeticTheta (Set.univ : Set Unit) (B + c * k) k (fun _ => a) fun _ => (Fin.cons 1 t : Fin (e + 1) → ℂ)
def exists_common_zero_with_prescribed_values : Prop := ∀ e (t : Fin e → ℂ) δ, Dual t δ → derivation_field_condition t δ 1 (exists_adic_lifting_threshold t) ∧ ∀ (E : IntermediateField (exists_adic_lifting_threshold t) ℂ) (ν μ : ℕ)
  (E' : IntermediateField E ℂ), FiniteDimensional (exists_adic_lifting_threshold t) E → FiniteDimensional E E' → derivation_field_condition t δ ν E.toSubfield →
    (IsGalois E E' ∧ Module.finrank E E' ∣ μ ∨ (Module.finrank E E').factorial ∣ μ) → derivation_field_condition t δ (ν * μ) E'.toSubfield

end finite_scale_index.polynomial_differentiation_condition_1
