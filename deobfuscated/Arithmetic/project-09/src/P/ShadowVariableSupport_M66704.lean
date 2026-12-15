module
public import P.Sized_M66245

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.Field.FieldWithFinitelyGeneratedSubfield
open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Field
open Fintype (card)

def shadow_variable_support {σ : Type} (ν : Type) (S : RationalShadowApproximation σ) : Finset (S.γ ⊕ (σ ⊕ ν)) :=
  S.U.disjSum (S.T.map Function.Embedding.inl)

def shadow_polynomial_substitution {σ ν : Type} (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : RationalShadowApproximation σ) :
    S.γ ⊕ (σ ⊕ ν) → MvPolynomial (S.γ ⊕ (σ ⊕ ν)) ℤ :=
  Sum.elim (fun j => rename Sum.inl (S.H j))
    (Sum.elim (fun i => rename (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)) (S.R i)) fun k => rename Sum.inr (ρ k))

def bounded_polynomial_evaluation_2 : Prop := ∀ (σ ν F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
  (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : RationalShadowApproximation σ) (x : σ ⊕ ν → F) (c : S.γ → F), (∀ i, aeval x (ρ i) = 0) →
  (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 → S.EtaleSolution c (x ∘ .inl) →
    polynomial_coordinate_family_condition (shadow_variable_support ν S) (shadow_polynomial_substitution ρ S) (Sum.elim c x)

def multivariate_degree_condition_12 : Prop := independent_specialization → coordinate_condition_of_specialization → ∀ (σ ν F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] [Field F] [CharZero F] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : RationalShadowApproximation σ) (x : σ ⊕ ν → F)
  (c : S.γ → F), polynomial_coordinate_family_condition (shadow_variable_support ν S) (shadow_polynomial_substitution ρ S) (Sum.elim c x) → polynomial_coordinate_family_condition S.U S.H c →
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (w : S.γ ⊕ (σ ⊕ ν) → K), gen w = ⊤ ∧
      Specialises_1 w (Sum.elim c x) ∧ AlgebraicIndependent ℚ (S.exists_embedding_transcendental_image (w ∘ .inl) (w ∘ .inr ∘ .inl)) ∧
      polynomial_coordinate_family_condition (shadow_variable_support ν S) (shadow_polynomial_substitution ρ S) w ∧ polynomial_coordinate_family_condition S.U S.H (w ∘ .inl) ∧ ∀ i, aeval (w ∘ .inr) (ρ i) = 0

def polynomial_family_condition_47 : Prop := ∀ (G : ℕ → ℕ), Pol_100.IsIntegralPlanePresentation G → ∀ (g : ℕ) (σ ν K : Type) [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] [Field K] [CharZero K] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : RationalShadowApproximation σ)
  (w : S.γ ⊕ (σ ⊕ ν) → K), card (σ ⊕ ν) ≤ g → (∀ i, Bounded_1 g (ρ i)) → S.Pol_100 g →
  polynomial_coordinate_family_condition (shadow_variable_support ν S) (shadow_polynomial_substitution ρ S) w → polynomial_coordinate_family_condition S.U S.H (w ∘ .inl) →
    (∀ j, Alg_102 (G (2 * g)) (fun u : S.U => w (.inl u)) (w (.inl j))) ∧
      ∀ l, Alg_102 (G (2 * g)) (S.exists_embedding_transcendental_image (w ∘ .inl) (w ∘ .inr ∘ .inl)) (w l)

def polynomial_system_condition_24 : Prop := ∀ (K : Type) [Field K] [CharZero K] (γ υ τ : Type) [Fintype γ]
  [Fintype υ] [Fintype τ] (c : γ → K) (u : υ → K) (t : τ → K), AlgebraicIndependent ℚ (Sum.elim u t) →
  (∀ k, u k ∈ gen c) → (∀ j, IsAlgebraic (gen u) (c j)) → (∀ x : K, IsAlgebraic (gen (Sum.elim u t)) x) →
    IsTranscendenceBasis (gen c) t

def multivariate_evaluation_condition_1 : Prop := number_field_arithmetic_condition_7 → polynomial_system_condition_24 → ∀ (g g₀ : ℕ) (σ ν K : Type) [Fintype σ]
  [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field K] [CharZero K] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ)
  (S : RationalShadowApproximation σ) (w : S.γ ⊕ (σ ⊕ ν) → K), card (σ ⊕ ν) ≤ g → card S.γ ≤ g → 5 * g ≤ g₀ → gen w = ⊤ →
  AlgebraicIndependent ℚ (S.exists_embedding_transcendental_image (w ∘ .inl) (w ∘ .inr ∘ .inl)) →
  (∀ j, Alg_102 g₀ (fun u : S.U => w (.inl u)) (w (.inl j))) →
  (∀ l, Alg_102 g₀ (S.exists_embedding_transcendental_image (w ∘ .inl) (w ∘ .inr ∘ .inl)) (w l)) → (∀ i, aeval (w ∘ .inr) (ρ i) = 0) →
    ∃ (X : FieldWithFinitelyGeneratedSubfield) (c' : S.γ → X.K) (x' : σ ⊕ ν → X.K) (T : Fin X.s ≃ S.T), (∀ i, X.T i = x' (.inl (T i))) ∧
      Sized_1 g₀ X (S.exists_embedding_transcendental_image c' (x' ∘ .inl)) c' x' ∧
      (∀ f : MvPolynomial (S.γ ⊕ (σ ⊕ ν)) ℤ, aeval (Sum.elim c' x') f = 0 → aeval w f = 0) ∧
      ∀ i, aeval x' (ρ i) = 0

end w_arith.Variants_1.residue_model_polynomial_vector_condition.Field.FieldWithFinitelyGeneratedSubfield
