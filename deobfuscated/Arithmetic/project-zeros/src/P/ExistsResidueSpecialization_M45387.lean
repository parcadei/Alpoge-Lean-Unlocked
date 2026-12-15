module

public import P.GaloisSeries_M82919

@[expose] public section

namespace ExtendedRiemannHypothesis_1.FiniteModularConfigurations.DedekindArithmetic_4

open NumberField IsDedekindDomain

noncomputable section

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
  [NumberField M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

variable (L) in
abbrev exists_residue_specialization [IsGalois K L] : Gal(M/K) →* Gal(L/K) :=
  AlgEquiv.restrictNormalHom L

theorem algebra_map_restrict_smul [IsGalois K L] (g : Gal(M/K)) (y : 𝓞 L) :
    algebraMap (𝓞 L) (𝓞 M) (exists_residue_specialization L g • y) = g • algebraMap (𝓞 L) (𝓞 M) y := by
  apply RingOfIntegers.ext
  change algebraMap L M ((exists_residue_specialization L g) (y : L)) = g (algebraMap L M (y : L))
  exact AlgEquiv.restrictNormal_commutes g L (y : L)

variable (L) in
def restrict_ideal_galois_pair [IsGalois K L] (x : Ideal (𝓞 M) × Gal(M/K)) : Ideal (𝓞 L) × Gal(L/K) :=
  (x.1.comap (algebraMap (𝓞 L) (𝓞 M)), exists_residue_specialization L x.2)

variable (M) in
def galois_prime_fiber [IsGalois K L] (v : HeightOneSpectrum (𝓞 K)) (j : ℕ)
    (y : Ideal (𝓞 L) × Gal(L/K)) : Set (Ideal (𝓞 M) × Gal(M/K)) :=
  {x | x ∈ ideal_galois_pairs (L := M) v j ∧ restrict_ideal_galois_pair L x = y}

theorem mem_ideal_galois_pairs_imp [IsGalois K L] {v : HeightOneSpectrum (𝓞 K)} {j : ℕ}
    {x : Ideal (𝓞 M) × Gal(M/K)} (hx : x ∈ ideal_galois_pairs (L := M) v j) :
    restrict_ideal_galois_pair L x ∈ ideal_galois_pairs (L := L) v j := by
  obtain ⟨h1, h2, h3⟩ := hx
  refine ⟨Ideal.IsPrime.comap _, ?_, fun y => ?_⟩
  · rw [restrict_ideal_galois_pair, Ideal.comap_comap, ← IsScalarTower.algebraMap_eq, h2]
  · rw [restrict_ideal_galois_pair, Ideal.mem_comap, map_sub, map_pow, algebra_map_restrict_smul]
    exact h3 _

end

end ExtendedRiemannHypothesis_1.FiniteModularConfigurations.DedekindArithmetic_4
