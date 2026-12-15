module
public import P.ExistsGeometricBoundOfGenerators_M09459

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages
open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses
open Fintype (card)

def derivation_evaluation_chain_rule_1 : Prop := ∀ (γ σ S : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] (s r : ℕ)
  (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (D : Derivation ℤ S S) (c : γ → S) (t : Fin s → S) (ϑ : S)
  (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)), eval_polynomial_mv_polynomial c t ϑ 𝒮.W = 0 →
  eval_polynomial_mv_polynomial c t ϑ (Polynomial.derivative 𝒮.W) ≠ 0 → D (eval_polynomial_mv_polynomial c t ϑ f) = 𝒮.finsum_over_fiber_eq_base_add_ite c t ϑ (Sum.elim (D ∘ c) (D ∘ t)) f

def vanishing_transfers_to_specializations : Prop := ∀ (κ : Type) [Field κ] (s : ℕ) (W f : Polynomial (MvPolynomial (Fin s) κ)), W.Monic →
  (∀ ϑ : AlgebraicClosure (FractionRing (MvPolynomial (Fin s) κ)), Polynomial.aeval ϑ W = 0 →
    Polynomial.aeval ϑ f = 0) →
  ∀ (S : Type) [Field S] [Algebra κ S] (t : Fin s → S) (ϑ : S), W.eval₂ (aeval t).toRingHom ϑ = 0 →
    f.eval₂ (aeval t).toRingHom ϑ = 0

def regular_system_independence : Prop := ∀ (γ σ Ω : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field Ω] [CharZero Ω]
  [IsAlgClosed Ω] (s r : ℕ) (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (c : γ → Ω) (t : Fin s → Ω) (ϑ : Ω), 𝒮.Regular_1 c t ϑ →
  AlgebraicIndependent ℚ (𝒮.exists_geometric_bound_of_generators c t ϑ ∘ .inl) → ∃ (κ : IntermediateField ℚ Ω) (hc : ∀ k, c k ∈ κ)
    (D : Fin (card σ) → Derivation ℚ κ κ), κ.FG ∧ 𝒮.IntegralSubsetMonomials c t ϑ fun b k => (D b ⟨c k, hc k⟩ : Ω)

def intermediate_field_polynomial_condition_16 : Prop := ∀ (γ σ Ω : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field Ω] [CharZero Ω]
  [IsAlgClosed Ω] (s r : ℕ) (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (e : Fin s ↪ σ)
  (c : γ → Ω) (κ : IntermediateField ℚ Ω) (hc : ∀ k, c k ∈ κ) (D : Derivation ℚ κ κ), κ.FG → 𝒮.theta_value_entry_nonvanishing ρ c e →
  ∀ (S' : Type) [Field S'] [Algebra Ω S'] (t : Fin s → S') (ϑ : S'), 𝒮.Regular_1 (algebraMap Ω S' ∘ c) t ϑ →
    𝒮.integral_parameter_condition ρ (algebraMap Ω S' ∘ c) t ϑ fun k => algebraMap Ω S' (D ⟨c k, hc k⟩)

variable (a : ℕ) (G : ℕ → ℕ)

def coefficient_descent_condition : Prop := ∀ (γ σ Ω : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field Ω] [CharZero Ω]
  [IsAlgClosed Ω] (s r g : ℕ) (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → Ω)
  (κ : IntermediateField ℚ Ω) (hc : ∀ k, c k ∈ κ) (D : Derivation ℚ κ κ), κ.FG → s ≤ card σ → card σ + r ≤ a →
  𝒮.Pol_100 ρ g → ∃ q : (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin (G g) → MvPolynomial (Fin s → σ ⊕ Fin r) Ω,
    (∀ I l k, (q I l k).totalDegree ≤ G g) ∧
    ∀ (S' : Type) [Field S'] [Algebra Ω S'] (t : Fin s → S') (ϑ : S'), let c' := algebraMap Ω S' ∘ c
      𝒮.Regular_1 c' t ϑ → ∀ I y, 𝒮.row_100 c' t ϑ I ≠ 0 →
        let v := 𝒮.extended_substitution c' t ϑ (Sum.elim (fun k => algebraMap Ω S' (D ⟨c k, hc k⟩)) y)
        (∀ j, v (I j) = 0) → ∀ l, v l ^ G g +
          ∑ k, aeval (fun I' => 𝒮.row_100 c' t ϑ I' / 𝒮.row_100 c' t ϑ I) (q I l k) * v l ^ (k : ℕ) = 0

def intermediate_field_polynomial_condition_82 : Prop := FieldExtensionData.valuation_compatibility_with_absolute_values → derivation_evaluation_chain_rule_1 → regular_system_independence
def intermediate_field_relation_condition_4 : Prop := FieldExtensionData.valuation_compatibility_with_absolute_values → FieldExtensionData.absolute_value_valuation_condition_1 → derivation_evaluation_chain_rule_1 →
  vanishing_transfers_to_specializations → intermediate_field_polynomial_condition_16
def intermediate_field_polynomial_condition_75 : Prop := FieldExtensionData.contraction_absolute_valuation_condition → FieldExtensionData.valuation_compatibility_with_absolute_values → FieldExtensionData.absolute_value_valuation_condition_1 →
  derivation_evaluation_chain_rule_1 → vanishing_transfers_to_specializations → ∀ a G G', SiegelGeneratorStep a G G' → integral_basis_condition_1 a G → coefficient_descent_condition a G'

end w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages
