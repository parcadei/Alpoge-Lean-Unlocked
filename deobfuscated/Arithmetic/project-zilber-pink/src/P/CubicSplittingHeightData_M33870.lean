import Mathlib

namespace Deduction_1

open NumberField NumberField.InfinitePlace Complex

def dirichlet_continuation_condition : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 0 < s.re → s.re < 1 →
    χ.LFunction s = 0 → s.re = 1 / 2

def Statement_3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
    (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * dedekindZeta K s) ∧
    ∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2

noncomputable def complex_phase_2 (x : ℝ) : ℂ := if 0 < x then 1 else -1

structure IdealCharacterData (K : Type*) [Field K] [NumberField K] where
  toFun : Ideal (𝓞 K) → ℂ
  modulus : Ideal (𝓞 K)
  real_places : Finset {v : InfinitePlace K // v.IsReal}
  modulus_ne_bot : modulus ≠ ⊥
  map_top : toFun ⊤ = 1
  map_mul : ∀ I J : Ideal (𝓞 K), toFun (I * J) = toFun I * toFun J
  norm_le_one : ∀ I : Ideal (𝓞 K), ‖toFun I‖ ≤ 1
  eq_zero_iff : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → (toFun I = 0 ↔ ¬ IsCoprime I modulus)
  map_span : ∀ a : 𝓞 K, a ≠ 0 → a - 1 ∈ modulus →
    toFun (Ideal.span {a}) = ∏ v ∈ real_places, complex_phase_2 (embedding_of_isReal v.2 (a : K))

namespace IdealCharacterData

variable {K : Type*} [Field K] [NumberField K]

def ideal_character_condition (c : IdealCharacterData K) : Prop :=
  ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I c.modulus → c.toFun I = 1

noncomputable def coeff (c : IdealCharacterData K) (n : ℕ) : ℂ :=
  ∑ᶠ (I : Ideal (𝓞 K)) (_ : Ideal.absNorm I = n), c.toFun I

noncomputable def ideal_character_series_1 (c : IdealCharacterData K) (s : ℂ) : ℂ :=
  LSeries c.coeff s

noncomputable def ideal_character_series (c : IdealCharacterData K) (s : ℂ) : ℂ :=
  Gammaℝ s ^ (nrRealPlaces K - c.real_places.card) * Gammaℝ (s + 1) ^ c.real_places.card *
    Gammaℂ s ^ nrComplexPlaces K

end IdealCharacterData

def ideal_character_series_continuation : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (c : IdealCharacterData K),
    (∃ ξ : ℂ → ℂ, Differentiable ℂ ξ ∧
      (∀ s : ℂ, 1 < s.re → ξ s = s * (s - 1) * c.ideal_character_series s * c.ideal_character_series_1 s) ∧
      (¬ c.ideal_character_condition → ξ 1 = 0 ∧ ξ 0 = 0)) ∧
    (∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      (∀ s : ℂ, 1 < s.re → f s = (s - 1) * c.ideal_character_series_1 s) ∧
      ∃ C B : ℝ, ∀ s : ℂ, -1 / 2 ≤ s.re → ‖f s‖ ≤ C * (1 + ‖s‖) ^ B)

def dirichlet_series_condition : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ ξ : ℂ → ℂ, Differentiable ℂ ξ ∧
    (∀ s : ℂ, ξ (1 - s) = ξ s) ∧
    ∀ s : ℂ, 1 < s.re → ξ s = s * (s - 1) * ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2) *
      Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K * dedekindZeta K s

def completed_function_growth_condition : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (c : IdealCharacterData K) (ξ : ℂ → ℂ), Differentiable ℂ ξ →
    (∀ s : ℂ, 1 < s.re → ξ s = s * (s - 1) * c.ideal_character_series s * c.ideal_character_series_1 s) →
    ∃ C : ℝ, ∀ s : ℂ, ‖ξ s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ))

open scoped Classical in
def dirichlet_series_condition_1 : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] (ψ : Gal(L/K) →* ℂˣ), ∃ c : IdealCharacterData K,
    (∀ (Q : Ideal (𝓞 L)) [Q.IsMaximal] (σ : Gal(L/K)), IsArithFrobAt (𝓞 K) σ Q →
      c.toFun (Q.under (𝓞 K)) =
        if ∀ g ∈ Q.inertia Gal(L/K), ψ g = 1 then (ψ σ : ℂ) else 0) ∧
    ∀ (v : {v : InfinitePlace K // v.IsReal}) (φ : L →+* ℂ) (τ : Gal(L/K)),
      φ.comp (algebraMap K L) = v.1.embedding → ComplexEmbedding.IsConj φ τ →
      (v ∈ c.real_places ↔ ψ τ ≠ 1)

structure CubicSplittingHeightData : Prop where
  exists_simultaneous_dirichlet_approximation : dirichlet_continuation_condition
  is_dedekind_domain : Statement_3
  erh_dirichlet_series_condition_1 : dirichlet_series_condition
  exists_pullback_evaluation : ideal_character_series_continuation
  order : completed_function_growth_condition
  galois_condition : dirichlet_series_condition_1

end Deduction_1
