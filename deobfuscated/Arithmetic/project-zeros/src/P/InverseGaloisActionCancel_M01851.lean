module

public import P.ExistsResidueSpecialization_M45387

@[expose] public section

namespace ExtendedRiemannHypothesis_1.FiniteModularConfigurations.DedekindArithmetic_4

open NumberField IsDedekindDomain

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
  [NumberField M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

open scoped Pointwise

namespace FilteredMatrixExpansion

theorem galois_smul_algebra_map (g : Gal(M/K)) (a : 𝓞 K) :
    g • algebraMap (𝓞 K) (𝓞 M) a = algebraMap (𝓞 K) (𝓞 M) a := by
  apply RingOfIntegers.ext
  change g (algebraMap K M (a : K)) = algebraMap K M (a : K)
  exact g.commutes _

def galois_ideal_pair_action (τ : Gal(M/K)) (x : Ideal (𝓞 M) × Gal(M/K)) : Ideal (𝓞 M) × Gal(M/K) :=
  (τ • x.1, τ * x.2 * τ⁻¹)

theorem inverse_galois_action_cancel (τ : Gal(M/K)) (x : Ideal (𝓞 M) × Gal(M/K)) :
    galois_ideal_pair_action τ⁻¹ (galois_ideal_pair_action τ x) = x := by
  refine Prod.ext (inv_smul_smul τ x.1) ?_
  change τ⁻¹ * (τ * x.2 * τ⁻¹) * τ⁻¹⁻¹ = x.2
  group

theorem ideal_action_inv_cancel (τ : Gal(M/K)) (x : Ideal (𝓞 M) × Gal(M/K)) :
    galois_ideal_pair_action τ (galois_ideal_pair_action τ⁻¹ x) = x := by
  refine Prod.ext (smul_inv_smul τ x.1) ?_
  change τ * (τ⁻¹ * x.2 * τ⁻¹⁻¹) * τ⁻¹ = x.2
  group

def upper_half_plane_linear_equiv (τ : Gal(M/K)) : Ideal (𝓞 M) × Gal(M/K) ≃ Ideal (𝓞 M) × Gal(M/K) where
  toFun := galois_ideal_pair_action τ
  invFun := galois_ideal_pair_action τ⁻¹
  left_inv := inverse_galois_action_cancel τ
  right_inv := ideal_action_inv_cancel τ

theorem galois_pair_action_eq [IsGalois K L] {v : HeightOneSpectrum (𝓞 K)} {j : ℕ}
    {y : Ideal (𝓞 L) × Gal(L/K)} (τ : Gal(M/K)) {x : Ideal (𝓞 M) × Gal(M/K)}
    (hx : x ∈ galois_prime_fiber M v j y) :
    galois_ideal_pair_action τ x ∈ galois_prime_fiber M v j (exists_residue_specialization L τ • y.1, exists_residue_specialization L τ * y.2 * (exists_residue_specialization L τ)⁻¹) := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hx
  subst h4
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · change (τ • x.1).IsPrime
    exact (Ideal.IsPrime.smul_iff τ).2 h1
  · ext a
    change algebraMap (𝓞 K) (𝓞 M) a ∈ τ • x.1 ↔ a ∈ v.asIdeal
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, galois_smul_algebra_map, ← h2, Ideal.mem_comap]
  · intro z
    change (τ * x.2 * τ⁻¹) • z - z ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j) ∈ τ • x.1
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, smul_pow', ← mul_smul]
    have hg : τ⁻¹ * (τ * x.2 * τ⁻¹) = x.2 * τ⁻¹ := by group
    rw [hg, mul_smul]
    exact h3 _
  · change (Ideal.comap (algebraMap (𝓞 L) (𝓞 M)) (τ • x.1), exists_residue_specialization L (τ * x.2 * τ⁻¹)) =
      (exists_residue_specialization L τ • Ideal.comap (algebraMap (𝓞 L) (𝓞 M)) x.1, exists_residue_specialization L τ * exists_residue_specialization L x.2 * (exists_residue_specialization L τ)⁻¹)
    refine Prod.ext ?_ ?_
    · ext b
      change algebraMap (𝓞 L) (𝓞 M) b ∈ τ • x.1 ↔ b ∈ exists_residue_specialization L τ • Ideal.comap (algebraMap (𝓞 L) (𝓞 M)) x.1
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_pointwise_smul_iff_inv_smul_mem,
        Ideal.mem_comap, ← map_inv, algebra_map_restrict_smul]
    · change exists_residue_specialization L (τ * x.2 * τ⁻¹) = exists_residue_specialization L τ * exists_residue_specialization L x.2 * (exists_residue_specialization L τ)⁻¹
      rw [map_mul, map_mul, map_inv]

end FilteredMatrixExpansion

open FilteredMatrixExpansion in
theorem galois_fiber_ncard_invariant [IsGalois K L] [IsGalois K M] (v : HeightOneSpectrum (𝓞 K)) (j : ℕ)
    (y : Ideal (𝓞 L) × Gal(L/K)) (τ : Gal(M/K)) :
    (galois_prime_fiber M v j (exists_residue_specialization L τ • y.1, exists_residue_specialization L τ * y.2 * (exists_residue_specialization L τ)⁻¹)).ncard =
      (galois_prime_fiber M v j y).ncard := by
  have hS : galois_prime_fiber M v j y =
      upper_half_plane_linear_equiv τ ⁻¹' galois_prime_fiber M v j (exists_residue_specialization L τ • y.1, exists_residue_specialization L τ * y.2 * (exists_residue_specialization L τ)⁻¹) := by
    ext x
    constructor
    · intro hx
      exact galois_pair_action_eq τ hx
    · intro hx
      have hx' : galois_ideal_pair_action τ x ∈ galois_prime_fiber M v j (exists_residue_specialization L τ • y.1, exists_residue_specialization L τ * y.2 * (exists_residue_specialization L τ)⁻¹) := hx
      have h := galois_pair_action_eq τ⁻¹ hx'
      have hy : ((exists_residue_specialization L τ⁻¹ • (exists_residue_specialization L τ • y.1, exists_residue_specialization L τ * y.2 * (exists_residue_specialization L τ)⁻¹).1,
          exists_residue_specialization L τ⁻¹ * (exists_residue_specialization L τ • y.1, exists_residue_specialization L τ * y.2 * (exists_residue_specialization L τ)⁻¹).2 * (exists_residue_specialization L τ⁻¹)⁻¹) :
            Ideal (𝓞 L) × Gal(L/K)) = y := by
        rw [map_inv]
        refine Prod.ext (inv_smul_smul (exists_residue_specialization L τ) y.1) ?_
        change (exists_residue_specialization L τ)⁻¹ * (exists_residue_specialization L τ * y.2 * (exists_residue_specialization L τ)⁻¹) * (exists_residue_specialization L τ)⁻¹⁻¹ = y.2
        group
      rw [inverse_galois_action_cancel, hy] at h
      exact h
  rw [hS, Set.ncard_preimage_of_injective_subset_range (upper_half_plane_linear_equiv τ).injective
    (by rw [Equiv.range_eq_univ]; exact Set.subset_univ _)]

end ExtendedRiemannHypothesis_1.FiniteModularConfigurations.DedekindArithmetic_4
