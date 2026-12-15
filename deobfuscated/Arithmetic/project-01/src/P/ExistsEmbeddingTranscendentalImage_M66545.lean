module
public import P.ExistsGeometricBoundOfGenerators_M09459
public import P.HeightZero_M11140

@[expose] public section

noncomputable section
namespace w_arith.V.CoprimeSumHypotheses
open MvPolynomial NumberField AbcStatement_1 w_arith.V.EffectiveForm_1
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst section_frame_intermediate_field_condition)
open Fintype (card)

namespace CoprimeHeightEstimates

def presentation_relation {σ : Type} {r : ℕ} (𝓛 : PointedFieldExtension σ r) : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ σ ⊕ Fin r) ℤ :=
  Sum.elim (fun i => rename (Sum.map id Sum.inl) (𝓛.R i)) 𝓛.ρ

def exists_embedding_transcendental_image {σ : Type} {r : ℕ} (𝓛 : PointedFieldExtension σ r) : Fin 𝓛.s ↪ σ ⊕ Fin r :=
  𝓛.e.trans ⟨Sum.inl, Sum.inl_injective⟩

def arithmetic_polynomial_condition_41 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ) (𝓛 : PointedFieldExtension σ r) (x : σ ⊕ Fin r → ℚ) V A,
  𝓛.EtaleSolution x V A → polynomial_coordinate_family_condition (Finset.univ.map (exists_embedding_transcendental_image 𝓛)) (fun i => subst 𝓛.c (presentation_relation 𝓛 i)) x

def form_height_bound : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ) (𝓛 : PointedFieldExtension σ r) (x : σ ⊕ Fin r → ℚ) V A
  (γ : Type) [Fintype γ] (𝒮 : MonicPolynomialSystem γ 𝓛.s (σ ⊕ Fin r)) (c : γ → ℚ) (j : 𝓛.γ → γ) (ϑ : ℚ), c ∘ j = 𝓛.c →
  𝓛.EtaleSolution x V A → 𝒮.Regular_1 c (fun i => x (.inl (𝓛.e i))) ϑ → 𝒮.exists_geometric_bound_of_generators c (fun i => x (.inl (𝓛.e i))) ϑ = x →
  (∀ (S : Type) [CommRing S] [Algebra ℚ S] (t : Fin 𝓛.s → S) (θ : S), eval_polynomial_mv_polynomial (algebraMap ℚ S ∘ c) t θ 𝒮.W = 0 →
    IsUnit (eval_polynomial_mv_polynomial (algebraMap ℚ S ∘ c) t θ 𝒮.B) →
    let y := fun l => eval_polynomial_mv_polynomial (algebraMap ℚ S ∘ c) t θ (𝒮.A l) * Ring.inverse (eval_polynomial_mv_polynomial (algebraMap ℚ S ∘ c) t θ 𝒮.B)
    (∀ i, eval_nested_mv_polynomial (algebraMap ℚ S ∘ c) y (rename (Sum.map j id) (presentation_relation 𝓛 i)) = 0 ∨ i ∈ Set.range (exists_embedding_transcendental_image 𝓛)) ∧
      ∀ i, y (exists_embedding_transcendental_image 𝓛 i) = t i) →
  ∀ i l, 𝒮.extended_substitution c (fun i => x (.inl (𝓛.e i))) ϑ (Sum.elim 0 (Pi.single i 1)) l = A i l / x l

def bounded_coordinates_or_integral_monomials : Prop := ∀ (a : ℕ) (G G' : ℕ → ℕ), SiegelGeneratorStep a G G' → quot_of_size_height_bound G → integral_mv_polynomial_bound G →
  ∀ (γ σ K : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field K] [Algebra ℚ K] (s r g : ℕ)
    (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → ℚ) (T : Fin s → K) (h_loc_19482 : K)
    (t : Fin s → ℚ) (ϑ : ℚ) (H : ℝ), card σ + r ≤ a → 𝒮.Pol_100 ρ (G g) → 1 ≤ H → (∀ k, ht (c k) ≤ G g * H) →
    AlgebraicIndependent ℚ T → eval_polynomial_mv_polynomial (algebraMap ℚ K ∘ c) T h_loc_19482 𝒮.W = 0 →
    w_arith.V.ParametricPolynomialPresentation.nested_polynomial_relation (algebraMap ℚ K ∘ c) T h_loc_19482 𝒮.W → 𝒮.Regular_1 c t ϑ →
    ∀ (E : Type) [Field E] [CharZero E] (z : Fin (card σ) → γ → ℤ) (t₀ : Fin s → E) (h_loc_18741 : E) (h : ℝ),
      (∀ b k, ht (z b k : ℚ) ≤ h) → 𝒮.Regular_1 (algebraMap ℚ E ∘ c) t₀ h_loc_18741 →
      𝒮.IntegralSubsetMonomials (algebraMap ℚ E ∘ c) t₀ h_loc_18741 (fun b k => (z b k : E)) →
        bounded_field_coordinates (G' g) (G' g * (H + |h|)) t ∨ 𝒮.IntegralSubsetMonomials c t ϑ fun b k => (z b k : ℚ)

end CoprimeHeightEstimates
end w_arith.V.CoprimeSumHypotheses
