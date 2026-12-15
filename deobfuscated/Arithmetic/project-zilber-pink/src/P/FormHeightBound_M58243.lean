import P.UniformArithmeticBounds_M71333
import P.ExistsEmbeddingTranscendentalImage_M66545
import P.BoundedCoordinatesOrEvalNeZero_M29136

noncomputable section
namespace w_arith.Variants_1.FieldPointFunctor.exponential_arithmetic_degree_bound_1
open MvPolynomial NumberField AbcStatement_1 w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses w_arith.V.CoprimeSumHypotheses.CoprimeHeightEstimates
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)
open w_arith.RelativeForm_1 (EtaleSolution height_1)
open Fintype (card)

def arithmetic_polynomial_condition_41 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ)
  (𝓛 : PointedFieldExtension σ r) (c₀ : 𝓛.γ → F) (x : σ ⊕ Fin r → F) V A, EtaleSolution 𝓛 c₀ x V A →
    polynomial_coordinate_family_condition (Finset.univ.map (exists_embedding_transcendental_image 𝓛)) (fun i => subst c₀ (presentation_relation 𝓛 i)) x

def form_height_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ)
  (𝓛 : PointedFieldExtension σ r) (c₀ : 𝓛.γ → F) (x : σ ⊕ Fin r → F) V A (γ : Type) [Fintype γ] (𝒮 : MonicPolynomialSystem γ 𝓛.s (σ ⊕ Fin r))
  (c : γ → F) (j : 𝓛.γ → γ) (ϑ : F), c ∘ j = c₀ → EtaleSolution 𝓛 c₀ x V A →
  𝒮.Regular_1 c (fun i => x (.inl (𝓛.e i))) ϑ → 𝒮.exists_geometric_bound_of_generators c (fun i => x (.inl (𝓛.e i))) ϑ = x →
  (∀ (S : Type) [CommRing S] [Algebra F S] (t : Fin 𝓛.s → S) (θ : S), eval_polynomial_mv_polynomial (algebraMap F S ∘ c) t θ 𝒮.W = 0 →
    IsUnit (eval_polynomial_mv_polynomial (algebraMap F S ∘ c) t θ 𝒮.B) →
    let y := fun l => eval_polynomial_mv_polynomial (algebraMap F S ∘ c) t θ (𝒮.A l) * Ring.inverse (eval_polynomial_mv_polynomial (algebraMap F S ∘ c) t θ 𝒮.B)
    (∀ i, eval_nested_mv_polynomial (algebraMap F S ∘ c) y (rename (Sum.map j id) (presentation_relation 𝓛 i)) = 0 ∨ i ∈ Set.range (exists_embedding_transcendental_image 𝓛)) ∧
      ∀ i, y (exists_embedding_transcendental_image 𝓛 i) = t i) →
  ∀ i l, 𝒮.extended_substitution c (fun i => x (.inl (𝓛.e i))) ϑ (Sum.elim 0 (Pi.single i 1)) l = A i l / x l

def number_field_polynomial_condition_52 : Prop := arithmetic_polynomial_condition_41 → form_height_bound
end w_arith.Variants_1.FieldPointFunctor.exponential_arithmetic_degree_bound_1
