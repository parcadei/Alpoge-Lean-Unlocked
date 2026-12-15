module

public import P.FrobeniusCongruenceRestrict_M37317
public import P.IdealGaloisFiberCardEq_M15587
public import P.InverseGaloisActionCancel_M01851

@[expose] public section

namespace ExtendedRiemannHypothesis_1.FiniteModularConfigurations.DedekindArithmetic_4

open NumberField IsDedekindDomain

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
  [NumberField M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

open scoped Pointwise

theorem ideal_galois_pairs_at_prime (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) :
    (ideal_galois_pairs (L := L) v j).Finite := by
  have : v.asIdeal.IsMaximal := v.isMaximal
  refine ((IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 L)).prod Set.finite_univ).subset ?_
  rintro ⟨P, g⟩ ⟨h1, h2, -⟩
  exact ⟨⟨h1, ⟨h2.symm⟩⟩, Set.mem_univ _⟩

theorem finite_ideal_galois_fiber [IsGalois K L] (v : HeightOneSpectrum (𝓞 K)) (j : ℕ)
    (y : Ideal (𝓞 L) × Gal(L/K)) : (galois_prime_fiber M v j y).Finite :=
  (ideal_galois_pairs_at_prime (L := M) v j).subset fun _ hx => hx.1

theorem ideal_galois_fiber_nonempty [IsGalois K L] [IsGalois K M] (v : HeightOneSpectrum (𝓞 K)) (j : ℕ)
    {y : Ideal (𝓞 L) × Gal(L/K)} (hy : y ∈ ideal_galois_pairs (L := L) v j) :
    (galois_prime_fiber M v j y).Nonempty := by
  obtain ⟨P, h⟩ := y
  obtain ⟨hP, h_mem_1051, hh⟩ := hy
  have hinj : Function.Injective (algebraMap (𝓞 L) (𝓞 M)) :=
    FaithfulSMul.algebraMap_injective (𝓞 L) (𝓞 M)
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := 𝓞 M) P
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1 hinj]; exact bot_le)
  have h_loc_22153 : Q.comap (algebraMap (𝓞 L) (𝓞 M)) = P := hQP
  have h_loc_18077 : Q.comap (algebraMap (𝓞 K) (𝓞 M)) = v.asIdeal := by
    rw [IsScalarTower.algebraMap_eq (𝓞 K) (𝓞 L) (𝓞 M), ← Ideal.comap_comap, h_loc_22153, h_mem_1051]
  obtain ⟨g, hg, h_ne_zero_105⟩ := frobenius_congruence_restrict (L := L) v j Q h_loc_18077 h (by rw [h_loc_22153]; exact hh)
  exact ⟨(Q, g), ⟨hQ, h_loc_18077, h_ne_zero_105⟩, Prod.ext h_loc_22153 hg⟩

theorem exists_uniform_positive_fiber_card [IsGalois K L] [IsGalois K M] (v : HeightOneSpectrum (𝓞 K))
    (j : ℕ) : ∃ c : ℕ, 0 < c ∧ ∀ y ∈ ideal_galois_pairs (L := L) v j, (galois_prime_fiber M v j y).ncard = c := by
  have hpos : ∀ y ∈ ideal_galois_pairs (L := L) v j, 0 < (galois_prime_fiber M v j y).ncard := fun y hy =>
    (Set.ncard_pos (finite_ideal_galois_fiber v j y)).2 (ideal_galois_fiber_nonempty v j hy)
  by_cases eva_108 : (ideal_galois_pairs (L := L) v j).Nonempty
  swap
  · exact ⟨1, one_pos, fun y hy => (eva_108 ⟨y, hy⟩).elim⟩
  obtain ⟨y₀, hy₀⟩ := eva_108
  refine ⟨(galois_prime_fiber M v j y₀).ncard, hpos y₀ hy₀, fun y hy => ?_⟩
  have h_loc_14332 : y₀.1.under (𝓞 K) = y.1.under (𝓞 K) := hy₀.2.1.trans hy.2.1.symm
  have : y₀.1.IsPrime := hy₀.1
  have : y.1.IsPrime := hy.1
  obtain ⟨γ, hγ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 K) (𝓞 L) Gal(L/K) y₀.1 y.1 h_loc_14332
  obtain ⟨τ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) M γ
  have hc := galois_fiber_ncard_invariant (M := M) v j y₀ τ
  have hy' : (exists_residue_specialization L τ • y₀.1, exists_residue_specialization L τ * y₀.2 * (exists_residue_specialization L τ)⁻¹) ∈ ideal_galois_pairs (L := L) v j := by
    obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (hc ▸ (hpos y₀ hy₀).ne')
    exact hx.2 ▸ mem_ideal_galois_pairs_imp hx.1
  rw [ideal_galois_fiber_card_eq v j hy hy' hγ, hc]

end ExtendedRiemannHypothesis_1.FiniteModularConfigurations.DedekindArithmetic_4
