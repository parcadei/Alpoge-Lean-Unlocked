module
public import P.EquivariantVectorCovectorFamily_M40813

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.Neron_1.number_ring_factorization

open NumberField IsDedekindDomain

def dedekind_index_condition : Prop :=
  ∀ (k C : Type) [Field k] [PerfectField k] [CommRing C] [Algebra k C] [IsLocalRing C] [IsArtinianRing C],
    Algebra.EssFiniteType k C → Algebra.FormallySmooth k C → IsField C

def dedekind_domain_condition_19 : Prop :=
  ∀ (L K L' K' : Type) [Field L] [NumberField L] [Field K] [Algebra L K] [Field L'] [NumberField L']
    [Field K'] [Algebra L' K'] [Algebra K K'] [Algebra L L'] (w : HeightOneSpectrum (𝓞 L))
    (w' : HeightOneSpectrum (𝓞 L')) (O : Subalgebra (𝓞 L) K),
    Algebra.FormallySmooth (𝓞 L) O → Algebra.EssFiniteType (𝓞 L) O →
    (∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1) →
    IsCompositum_1 (algebraMap L L') (algebraMap L K) (algebraMap L' K') (algebraMap K K') →
    IsAbovePlace_1 w w' →
      Algebra.FormallySmooth (𝓞 L') (Algebra.adjoin (𝓞 L') (algebraMap K K' '' O)) ∧
      Algebra.EssFiniteType (𝓞 L') (Algebra.adjoin (𝓞 L') (algebraMap K K' '' O)) ∧
      w'.asIdeal.map (algebraMap (𝓞 L') (Algebra.adjoin (𝓞 L') (algebraMap K K' '' O))) ≠ ⊤

def exists_prime_over_with_valuation_localization : Prop :=
  dedekind_index_condition → ∀ (R F : Type) [CommRing R] [IsDedekindDomain R] [Field F] [Algebra R F]
    (A : Subalgebra R F) (Q : Ideal R), Function.Injective (algebraMap R F) → Q.IsMaximal → Q ≠ ⊥ →
    Finite (R ⧸ Q) →
    Algebra.FormallySmooth R A → Algebra.EssFiniteType R A → Q.map (algebraMap R A) ≠ ⊤ →
      ∃ P : Ideal A, ∃ _ : P.IsPrime, P.comap (algebraMap R A) = Q ∧ ValuationRing (Localization.AtPrime P)

def mem_valuation_subring_iff_place_le_one : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (V : ValuationSubring L),
    (∀ r : 𝓞 L, (r : L) ∈ V) → (∀ r ∈ w.asIdeal, ∀ x ∈ V, (r : L) * x ≠ 1) →
      ∀ c : L, c ∈ V ↔ w.valuation L c ≤ 1

def algebraic_independence_compositum_base_change : Prop :=
  ∀ (L K L' K' : Type) [Field L] [Field K] [Algebra L K] [Field L'] [Field K'] [Algebra L' K'] [Algebra K K']
    [Algebra L L'] {ι : Type} (T : ι → K),
    IsCompositum_1 (algebraMap L L') (algebraMap L K) (algebraMap L' K') (algebraMap K K') →
      AlgebraicIndependent L T → AlgebraicIndependent L' (algebraMap K K' ∘ T)

end w_arith.AbelianHeights_1.Neron_1.number_ring_factorization
