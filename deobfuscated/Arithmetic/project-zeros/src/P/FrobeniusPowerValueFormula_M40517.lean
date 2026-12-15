module

public import P.GaloisSeries_M82919
public import P.IdealGaloisPairsAtPrime_M10758

@[expose] public section

namespace ExtendedRiemannHypothesis_1.FiniteModularConfigurations

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem frobenius_power_value_formula {M : Type} [Field M] [NumberField M] [Algebra K M] [Algebra L M]
    [IsScalarTower K L M] [IsGalois K L] [IsGalois K M] (φ : Gal(L/K) → ℂ)
    (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) (hj : 1 ≤ j) :
    frobenius_power_value (L := M) (fun g => φ (AlgEquiv.restrictNormalHom L g)) v j = frobenius_power_value φ v j := by
  classical
  obtain ⟨c, hc, hlo_133⟩ := DedekindArithmetic_4.exists_uniform_positive_fiber_card (L := L) (M := M) v j
  have hA := DedekindArithmetic_4.ideal_galois_pairs_at_prime (L := M) v j
  have hB := DedekindArithmetic_4.ideal_galois_pairs_at_prime (L := L) v j
  have hmaps : ∀ x ∈ hA.toFinset, DedekindArithmetic_4.restrict_ideal_galois_pair L x ∈ hB.toFinset := fun x hx => by
    rw [Set.Finite.mem_toFinset] at hx ⊢
    exact DedekindArithmetic_4.mem_ideal_galois_pairs_imp hx
  have hcard : ∀ y ∈ hB.toFinset,
      (hA.toFinset.filter (fun x => DedekindArithmetic_4.restrict_ideal_galois_pair L x = y)).card = c := by
    intro y hy
    rw [Set.Finite.mem_toFinset] at hy
    rw [← hlo_133 y hy, ← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [DedekindArithmetic_4.galois_prime_fiber]
  have hsum : ∀ y ∈ hB.toFinset, ∑ x ∈ hA.toFinset with DedekindArithmetic_4.restrict_ideal_galois_pair L x = y,
      φ (AlgEquiv.restrictNormalHom L x.2) = (c : ℂ) * φ y.2 := by
    intro y hy
    rw [Finset.sum_congr rfl (g := fun _ => φ y.2) (fun x hx => by
      rw [← (Finset.mem_filter.1 hx).2]; rfl), Finset.sum_const, hcard y hy, nsmul_eq_mul]
  unfold frobenius_power_value
  rw [finsum_mem_eq_finite_toFinset_sum _ hA, finsum_mem_eq_finite_toFinset_sum _ hB,
    Set.ncard_eq_toFinset_card _ hA, Set.ncard_eq_toFinset_card _ hB,
    ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.card_eq_sum_card_fiberwise hmaps,
    Finset.sum_congr rfl hsum, Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul,
    ← Finset.mul_sum, Nat.cast_mul]
  rw [mul_comm (hB.toFinset.card : ℂ)]
  exact mul_div_mul_left _ _ (Nat.cast_ne_zero.2 hc.ne' : (c : ℂ) ≠ 0)

end ExtendedRiemannHypothesis_1.FiniteModularConfigurations
