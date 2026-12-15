import P.UniformArithmeticBounds_M71333
import P.ExistsEmbeddingTranscendentalImage_M66545

noncomputable section
namespace w_arith.Variants_1.FieldPointFunctor.exponential_arithmetic_degree_bound_1
open MvPolynomial NumberField AbcStatement_1 w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses w_arith.V.CoprimeSumHypotheses.CoprimeHeightEstimates
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)
open w_arith.RelativeForm_1 (EtaleSolution height_1)
open Fintype (card)

def polynomial_coefficient_bound_8 : Prop := ∀ (F γ ι K S : Type) [Field F] [Field K] [Algebra F K] [CommRing S] [Algebra F S]
  (c : γ → F) (T : ι → K) (Θ : K) (W P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), AlgebraicIndependent F T →
  W.Monic → ParametricPolynomialPresentation.nested_polynomial_relation (algebraMap F K ∘ c) T Θ W → eval_polynomial_mv_polynomial (algebraMap F K ∘ c) T Θ W = 0 →
  eval_polynomial_mv_polynomial (algebraMap F K ∘ c) T Θ P = 0 → ∀ (t : ι → S) (θ : S), eval_polynomial_mv_polynomial (algebraMap F S ∘ c) t θ W = 0 →
    eval_polynomial_mv_polynomial (algebraMap F S ∘ c) t θ P = 0

def has_common_zero_1 : Prop := ∀ (F γ ι K : Type) [Field F] [Fintype ι] [DecidableEq ι] [Field K] [Algebra F K]
  (A : Subring K) (φ : A →+* F) (c : γ → F) (isa_101 : γ → A), (∀ k, (isa_101 k : K) = algebraMap F K (c k)) →
  (∀ k, φ (isa_101 k) = c k) → ∀ (T : Finset ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (xA : ι → A) (x : ι → F),
  (∀ l, φ (xA l) = x l) → (∀ i ∉ T, aeval (fun l => (xA l : K)) (subst c (ρ i)) = 0) →
  polynomial_coordinate_family_condition T (fun i => subst c (ρ i)) x → polynomial_coordinate_family_condition T (fun i => subst c (ρ i)) fun l => (xA l : K)

def coordinate_bound_of_specialization_zero (G : ℕ → ℕ) : Prop := ∀ (F γ K : Type) [Field F] [NumberField F] [Fintype γ] [Field K]
  [Algebra F K] (s N : ℕ) (c : γ → F) (T : Fin s → K) (q : MvPolynomial (γ ⊕ Fin s) ℤ) (t : Fin s → F),
  Bounded_1 N q → eval_nested_mv_polynomial (algebraMap F K ∘ c) T q ≠ 0 → eval_nested_mv_polynomial c t q = 0 →
    bounded_field_coordinates N (G N * (1 + ∑ k, ht (c k))) t

def number_field_polynomial_bound_98 : Prop := ∀ (F γ σ K : Type) [Field F] [Fintype γ] [Fintype σ] [DecidableEq σ] (s r : ℕ)
  [Field K] [Algebra F K] (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → F)
  (e : Fin s ↪ σ) (x' : σ ⊕ Fin r → K) (h_loc_19482 : K), AlgebraicIndependent F (fun j => x' (.inl (e j))) →
  ParametricPolynomialPresentation.nested_polynomial_relation (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) h_loc_19482 𝒮.W →
  eval_polynomial_mv_polynomial (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) h_loc_19482 𝒮.W = 0 →
  eval_polynomial_mv_polynomial (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) h_loc_19482 𝒮.B ≠ 0 →
  (∀ l, eval_polynomial_mv_polynomial (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) h_loc_19482 𝒮.B * x' l =
    eval_polynomial_mv_polynomial (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) h_loc_19482 (𝒮.A l)) →
  (∀ i, aeval x' (ρ i) = 0) → 𝒮.theta_value_entry_nonvanishing ρ c e

end w_arith.Variants_1.FieldPointFunctor.exponential_arithmetic_degree_bound_1
