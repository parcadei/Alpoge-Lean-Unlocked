import Mathlib
import P.CubicSplittingHeightData_M33870

namespace Deduction_1

namespace two_operator_vanishing_principle

open NumberField NumberField.InfinitePlace

noncomputable section

open scoped Classical

variable (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

def frobenius_scaling_of_pow_mem_subring (p : Ideal (𝓞 K)) : Gal(M/K) :=
  if h : ∃ σ : Gal(M/K), ∃ Q : Ideal (𝓞 M), Q.IsMaximal ∧ Q.under (𝓞 K) = p ∧
      IsArithFrobAt (𝓞 K) σ Q then h.choose else 1

def galois_character_on_ideal (ψ : Gal(M/K) →* ℂˣ) (I : Ideal (𝓞 K)) : ℂ :=
  ((UniqueFactorizationMonoid.normalizedFactors I).map fun p => (ψ (frobenius_scaling_of_pow_mem_subring K M p) : ℂ)).prod

def ideal_galois_condition (p : Ideal (𝓞 K)) : Prop :=
  ∃ Q : Ideal (𝓞 M), Q.IsMaximal ∧ Q.under (𝓞 K) = p ∧ Q.inertia Gal(M/K) ≠ ⊥

def real_places_1 : Finset {v : InfinitePlace K // v.IsReal} :=
  Finset.univ.filter fun v => ∃ w : InfinitePlace M, w.comap (algebraMap K M) = v.1 ∧ w.IsComplex

def ideal_element_condition_3 (m : Ideal (𝓞 K)) (a : 𝓞 K) : Prop :=
  a ≠ 0 ∧ a - 1 ∈ m ∧ ∀ v ∈ real_places_1 K M, 0 < embedding_of_isReal v.2 (a : K)

def ideal_congruent (m I J : Ideal (𝓞 K)) : Prop :=
  ∃ (a b : 𝓞 K) (A B : Ideal (𝓞 M)), ideal_element_condition_3 K M m a ∧ ideal_element_condition_3 K M m b ∧ A ≠ ⊥ ∧ B ≠ ⊥ ∧
    IsCoprime A (m.map (algebraMap (𝓞 K) (𝓞 M))) ∧ IsCoprime B (m.map (algebraMap (𝓞 K) (𝓞 M))) ∧
    Ideal.span {a} * Ideal.relNorm (𝓞 K) A * I = Ideal.span {b} * Ideal.relNorm (𝓞 K) B * J

def ideal_galois_type (m : Ideal (𝓞 K)) : Type _ := {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ IsCoprime I m}

def ideal_index_2 (m : Ideal (𝓞 K)) : ℕ :=
  Nat.card (Quot fun I J : ideal_galois_type K m => ideal_congruent K M m I.1 J.1)

def galois_character_condition (ψ : Gal(M/K) →* ℂˣ) : Prop :=
  ∃ m : Ideal (𝓞 K), m ≠ ⊥ ∧ (∀ p : Ideal (𝓞 K), p.IsMaximal → (m ≤ p ↔ ideal_galois_condition K M p)) ∧
    ∀ a : 𝓞 K, a ≠ 0 → a - 1 ∈ m →
      galois_character_on_ideal K M ψ (Ideal.span {a}) = ∏ v ∈ real_places_1 K M, complex_phase_2 (embedding_of_isReal v.2 (a : K))

def galois_measure_principle : Prop :=
  ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M] [IsGalois K M],
    IsCyclic Gal(M/K) → ∃ m₀ : Ideal (𝓞 K), m₀ ≠ ⊥ ∧
      (∀ p : Ideal (𝓞 K), p.IsMaximal → (m₀ ≤ p ↔ ideal_galois_condition K M p)) ∧
      ∀ m : Ideal (𝓞 K), m ≠ ⊥ → m ≤ m₀ → Module.finrank K M ≤ ideal_index_2 K M m

def galois_coefficient_condition : Prop :=
  ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M] [IsGalois K M]
    (m : Ideal (𝓞 K)), m ≠ ⊥ → ideal_index_2 K M m ≤ Module.finrank K M

end

end two_operator_vanishing_principle

end Deduction_1
