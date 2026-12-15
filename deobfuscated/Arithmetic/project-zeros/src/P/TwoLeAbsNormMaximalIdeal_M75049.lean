module

public import P.GaloisSeries_M82919

@[expose] public section

namespace ExtendedRiemannHypothesis_1.FiniteModularConfigurations.PrimeIdealExtension

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem ideal_galois_pairs_at_prime [IsGalois K L] (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) :
    (ideal_galois_pairs (L := L) v j).Finite := by
  refine ((Algebra.QuasiFinite.finite_primesOver (S := 𝓞 L) v.asIdeal).prod
    (Set.finite_univ (α := Gal(L/K)))).subset ?_
  rintro ⟨Q, g⟩ ⟨hQ, hc, -⟩
  exact ⟨⟨hQ, ⟨hc.symm⟩⟩, Set.mem_univ _⟩

variable (L) in
theorem finite_primes_above_1 (p : HeightOneSpectrum (𝓞 K)) :
    {v : HeightOneSpectrum (𝓞 L) | v.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = p.asIdeal}.Finite := by
  refine ((Algebra.QuasiFinite.finite_primesOver (S := 𝓞 L) p.asIdeal).preimage
    (f := HeightOneSpectrum.asIdeal) ?_).subset ?_
  · intro a _ b _ hab
    exact HeightOneSpectrum.ext hab
  · intro v wed_100
    exact ⟨v.isPrime, ⟨wed_100.symm⟩⟩

theorem ideal_galois_pair_property [IsGalois K L] {v : HeightOneSpectrum (𝓞 K)} {j : ℕ}
    {x : Ideal (𝓞 L) × Gal(L/K)} (hx : x ∈ ideal_galois_pairs (L := L) v j) (τ : Gal(L/K)) :
    (x.1.comap (MulSemiringAction.toRingHom Gal(L/K) (𝓞 L) τ⁻¹), τ * x.2 * τ⁻¹) ∈
      ideal_galois_pairs (L := L) v j := by
  obtain ⟨hP, hc, hf⟩ := hx
  refine ⟨Ideal.IsPrime.comap _, ?_, ?_⟩
  · rw [Ideal.comap_comap, ← hc]
    congr 1
    ext a
    simp [smul_algebraMap]
  · intro y
    rw [Ideal.mem_comap]
    have := hf (τ⁻¹ • y)
    simpa [smul_sub, smul_pow', mul_smul] using this

section Lift

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]

noncomputable def restrict_scalars_galois (h : Gal(M/K)) : Gal(M/ℚ) :=
  AlgEquiv.ofRingEquiv (f := h.toRingEquiv) (fun q => by simp)

theorem restrict_mem_galois_subgroup (h : Gal(M/K)) : restrict_scalars_galois h ∈ distinguished_galois_subgroup K M := fun x => h.commutes x

theorem galois_lift_restrict (h : Gal(M/K)) : distinguished_automorphism ⟨restrict_scalars_galois h, restrict_mem_galois_subgroup h⟩ = h := by
  ext; rfl

theorem galois_subgroup_roundtrip (g : distinguished_galois_subgroup K M) : restrict_scalars_galois (distinguished_automorphism g) = g := by
  ext; rfl

theorem galois_lift_smul (h : Gal(M/K)) (y : 𝓞 M) : restrict_scalars_galois h • y = h • y :=
  RingOfIntegers.ext rfl

theorem subgroup_restrict_smul (g : distinguished_galois_subgroup K M) (y : 𝓞 M) : distinguished_automorphism g • y = (g : Gal(M/ℚ)) • y :=
  RingOfIntegers.ext rfl

theorem card_galois_subgroup_eq_finrank [IsGalois K M] : Nat.card (distinguished_galois_subgroup K M) = Module.finrank K M := by
  rw [← IsGalois.card_aut_eq_finrank]
  refine Nat.card_congr (Equiv.ofBijective distinguished_automorphism ⟨fun a b hab => ?_, fun h =>
    ⟨⟨restrict_scalars_galois h, restrict_mem_galois_subgroup h⟩, galois_lift_restrict h⟩⟩)
  apply Subtype.ext
  rw [← galois_subgroup_roundtrip a, ← galois_subgroup_roundtrip b, hab]

theorem integers_algebra_map_comp :
    (algebraMap (𝓞 K) (𝓞 M)).comp (algebraMap (𝓞 ℚ) (𝓞 K)) = algebraMap (𝓞 ℚ) (𝓞 M) := by
  ext a
  change algebraMap K M (algebraMap ℚ K (a : ℚ)) = algebraMap ℚ M (a : ℚ)
  exact DFunLike.congr_fun
    (Subsingleton.elim ((algebraMap K M).comp (algebraMap ℚ K)) (algebraMap ℚ M)) _

end Lift

section Norm

variable {K : Type} [Field K] [NumberField K]

theorem card_quotient_eq_abs_norm (I : Ideal (𝓞 K)) : Nat.card (𝓞 K ⧸ I) = Ideal.absNorm I := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]

theorem two_le_abs_norm_maximal_ideal (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  omega

end Norm

end ExtendedRiemannHypothesis_1.FiniteModularConfigurations.PrimeIdealExtension
