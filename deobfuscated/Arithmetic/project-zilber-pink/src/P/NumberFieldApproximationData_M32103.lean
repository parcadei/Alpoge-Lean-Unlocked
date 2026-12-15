import P.NumberFieldCoordinateConditions_M41079
import P.IntegralLieBracketBasis_M19799

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.IntegralValuations_3
open Matrix Complex IsHypersurfacePresentation NumberField
open multivariate_polynomial_analytic_hypothesis (Pad_200 matrix_sequence_congruence exists_monic_division_degree_bound WeightedLieBasis)
open MatrixReduction (Num_100 ProjectiveBoxChart WeightedIrreducibilityBounds EquivariantDomainMap)

def val_166 {p : ℕ} (v : Pad_200 p) : Prop := ∃ (_ : Fact p.Prime) (j : ℂ ≃+* ℂ_[p]), ∀ a, v.ν a = ‖j a‖
def valuation_conditions_comap_iff : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
  (τ : L →+* ℂ) (σ : L ≃ₐ[K] L) (p : ℕ) (Q : Ideal (𝓞 L)), p.Prime → ¬ (p : ℤ) ∣ discr L → Q.IsMaximal →
  Ideal.absNorm (Q.under (𝓞 K)) = p → IsArithFrobAt (𝓞 K) σ Q → ∃ v : Pad_200 p, val_166 v ∧ (∀ a, v.σ (τ a) = τ (σ a)) ∧
    (∀ a : 𝓞 L, v.ν (τ a) < 1 ↔ a ∈ Q) ∧ ∀ (a : K) (ε : ℝ), 0 < ε → ∃ q : ℚ, v.ν (τ (algebraMap K L a) - q) < ε
def theta_presentation_condition (S : DerivationEmbeddingInvariance) : Prop := ∀ D, Top.is_admissible_form D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∃ (c c' : ℕ) (ζ : ℂ), 0 < c ∧
  IsAlgebraic ℚ ζ ∧ ∀ p (v : Pad_200 p) y γ, val_166 v → WeightedIrreducibilityBounds D r₀ y → ConjugatePeriodLattice r₀ (γ r₀) 1 → c' < p → v.σ ζ = ζ → Num_100 (S.C D) v y →
    (S.C D).GaloisLevelCompatibility v.σ y y γ →
    ∃ E e x w 𝔱 δ₀ δ, ProjectiveBoxChart (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ exists_monic_division_degree_bound c p ∧ matrix_sequence_congruence p (p ^ c') γ w δ
def theta_presentation_condition_1 (S : DerivationEmbeddingInvariance) : Prop := number_field_extension_condition_17 → ∀ D, Top.is_admissible_form D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∃ c c' : ℕ, 0 < c ∧
  ∀ y k η U (t : complex_coordinate_condition D.n ℤ) (B : ℕ), WeightedIrreducibilityBounds D r₀ y → (S.C D).GeneratedFunctionAlgebra k y → (S.C D).arithmetic_point_condition k y η → D.SmallRangeSequence U y → D.subalgebra_compatibility U B →
  (∀ i, |t i| ≤ B) → prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t ∈ U → (∀ a ∈ U, ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) *ᵥ a = 0) →
  (∀ a ∈ U, (∀ a' ∈ U, ad D.L ℚ a *ᵥ a' = 0) → ∀ b, ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0) →
  (∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U) → let X : ℝ := Module.finrank ℚ k + η + B + 2
  ∃ (r : ℕ) (k₁ : IntermediateField ℚ ℂ) (_ : NumberField k₁), 0 < r ∧ Real.log r ≤ X ^ c' ∧
    Module.finrank ℚ k₁ ≤ c' * Module.finrank ℚ k ∧ Module.finrank ℚ ↥(k ⊔ k₁) ≤ c' * Module.finrank ℚ k ∧
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ discr k₁ → q ∣ r) ∧
    ∀ p (v : Pad_200 p) γ, val_166 v → ¬ p ∣ r → (∀ a ∈ k₁, v.σ a = a) → (S.C D).GaloisLevelCompatibility v.σ y y γ → ConjugatePeriodLattice r₀ (γ r₀) 1 → EquivariantDomainMap r₀ γ t →
      ∃ E e x w 𝔱 δ₀ δ, ProjectiveBoxChart (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ exists_monic_division_degree_bound c p ∧ (E : ℝ) ≤ (X + p) ^ c' ∧
        multivariate_polynomial_analytic_hypothesis.Sub p E U t y x γ w 𝔱
theorem prime_condition_of_matrix_reduction {S : DerivationEmbeddingInvariance} (h : MatrixReduction.theta_presentation_condition S) : theta_presentation_condition S := fun D s r₀ _ hr =>
  let ⟨c, c', ζ, a, b, f⟩ := h D s r₀ hr
  ⟨c, c', ζ, a, b, fun p v y γ _ => f p v y γ⟩

variable {n l : ℕ} (H : WeightedLieBasis n l) (Λ : growth_subalgebra.IntegralLieBracketBasis l) {R : Type} [CommRing R] (A : Subring R) (ϖ : Rˣ)
def NumberFieldApproximationData (μ : Fin l → ℤ) (b : transform_compatible n R) : Prop := ∃ k ∈ growth_subalgebra.G H Λ A, ∃ k' ∈ growth_subalgebra.G H Λ A, b = k * H.exists_uniform_valuation_bound_of_is_algebraic μ ϖ * k'
def weighted_integrality_condition (ν : Fin l → ℤ) (k : transform_compatible n R) : Prop := k ∈ growth_subalgebra.G H Λ A ∧ H.exists_uniform_valuation_bound_of_is_algebraic (-ν) ϖ * k * H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ ∈ growth_subalgebra.G H Λ A
def analytic_estimate_condition : Prop := growth_subalgebra.box_parametrization_principle fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) ϖ, growth_subalgebra.is_valuation_uniformizer O ϖ → growth_subalgebra.AffineRelationSystem c O.toSubring →
  ∀ μ ν b, (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → NumberFieldApproximationData H Λ O.toSubring ϖ μ b →
    NumberFieldApproximationData H Λ O.toSubring ϖ μ (H.exists_uniform_valuation_bound_of_is_algebraic (-ν) ϖ * b * H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ) → ∃ μ' k₀ k k',
      (∃ w ∈ growth_subalgebra.G H Λ O.toSubring, ∀ u, w * H.exists_uniform_valuation_bound_of_is_algebraic μ u = H.exists_uniform_valuation_bound_of_is_algebraic μ' u * w) ∧ weighted_integrality_condition H Λ O.toSubring ϖ ν k₀ ∧
      weighted_integrality_condition H Λ O.toSubring ϖ (ν + μ') k ∧ weighted_integrality_condition H Λ O.toSubring ϖ ν k' ∧ b = k₀ * k * H.exists_uniform_valuation_bound_of_is_algebraic μ' ϖ * k'
def weighted_integrality_over_valuation_subring : Prop := growth_subalgebra.box_parametrization_principle fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) (ϖ : Fˣ), ϖ.1 ∈ O →
  growth_subalgebra.AffineRelationSystem c O.toSubring → ∀ ν k, weighted_integrality_condition H Λ O.toSubring ϖ ν k → ∃ B : transform_compatible _ (Polynomial F),
    (∀ i j, (B i j).natDegree ≤ c) ∧ B.map (Polynomial.eval 0) = k ∧ B.map (Polynomial.eval 1) ∈ growth_subalgebra.T H O.toSubring ∧
    weighted_integrality_condition H Λ (Polynomial.mapRingHom O.subtype).range (Units.map (Polynomial.C : F →+* Polynomial F).toMonoidHom ϖ) ν B

end finite_scale_index.IntegralValuations_3
