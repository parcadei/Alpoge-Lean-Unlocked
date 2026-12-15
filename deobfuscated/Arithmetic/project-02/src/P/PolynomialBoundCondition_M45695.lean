import P.AdmissibleVertexLabels_M47063

open scoped BigOperators
noncomputable section
namespace w_arith.Flat
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField translated_modular_norm w_arith.AllDegreesForm_1 Module

def number_field_interpolation_condition (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (n s k Q : ℕ) (J : ℝ) : Prop :=
  ∀ (pl : ℕ → ι) (w : ℕ → 𝓞 F) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), 4 * number_field_bound_1 n F ≤ J →
    (∀ l, number_field_bound_1 n F ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ w j ∣ M ∧ log_residue_norm (w j) ≤ J / 4 ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (log_residue_norm (w j) / J)) →
    M ≠ 0 → log_residue_norm M ≤ k * J → ∃ q : ℕ, q.Prime ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ (y : ι → 𝓞 F) (e : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ),
      (∀ l, ring_element_condition_1 n (y l) ∧ e l * Real.log q ≤ τ l * J ∧ Q * (lie_hom_of_commutator (y l) - e l * Real.log q) ≤ J) →
      (∀ i, has_negligible_height k Q J (ρ i) ∧ aeval (fun l => (y l : F) / (q : F) ^ e l) (ρ i) = 0) →
      (∀ j < s, y (pl j) = w j) →
      ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* witt_vector_ring p), p ≠ q ∧ IsUnit (σ M) ∧ k < p ∧
        ∀ z : ι → witt_vector_ring p, (∀ l, (q : witt_vector_ring p) ^ e l * z l = σ (y l)) →
          witt_polynomial_weight_condition p n s k z (fun i => MvPolynomial.map (Int.castRingHom (witt_vector_ring p)) (ρ i)) pl g τ γ

def polynomial_bound_condition_7 (E n a : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (s k : ℕ) (J : ℝ), Fintype.card ι ≤ a →
    Fintype.card κ ≤ a → s ≤ a → a ≤ k → B k * (1 + Real.log (finrank ℚ F)) ^ E ≤ J → number_field_interpolation_condition F ι κ n s k (B k) J

end w_arith.Flat
