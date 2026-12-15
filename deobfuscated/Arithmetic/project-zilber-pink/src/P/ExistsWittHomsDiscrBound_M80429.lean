import P.RamifiedDegreeLeTwiceDiscriminantVal_M68386
import P.PrimeLiesOverAndMem_M57323

noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 NumberField Module Polynomial

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

theorem exists_witt_homs_discr_bound (lift : exists_witt_lift_of_residue_map) (P : Nat.Primes) :
    ∃ s : Finset (𝓞 𝔽 →+* witt_vector_ring P), finrank ℚ 𝔽 ≤ s.card + 2 * padicValInt P (discr 𝔽) := by
  classical
  obtain ⟨s, hs⟩ := witt_lift_count_lower_bound (𝔽 := 𝔽) lift P
  refine ⟨s, ?_⟩
  have hr := ramified_degree_le_twice_discriminant_val (𝔽 := 𝔽) P
  set p : Ideal ℤ := Ideal.span {((P : ℕ) : ℤ)} with hp
  have hprime : Prime ((P : ℕ) : ℤ) := Nat.prime_iff_prime_int.mp P.2
  have hp0 : p ≠ ⊥ := by
    rw [hp, Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast P.2.ne_zero
  have : p.IsPrime := (Ideal.span_singleton_prime hprime.ne_zero).2 hprime
  have : p.IsMaximal := this.isMaximal hp0
  have hsum := Ideal.sum_ramification_inertia_eq_finrank p (𝓞 𝔽)
  rw [RingOfIntegers.rank] at hsum
  rw [← hsum]
  have hsub : ∑ q : p.primesOver (𝓞 𝔽), q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ =
      ∑ q ∈ IsDedekindDomain.primesOverFinset p (𝓞 𝔽), q.ramificationIdx ℤ * q.inertiaDeg ℤ := by
    rw [Finset.sum_subtype (IsDedekindDomain.primesOverFinset p (𝓞 𝔽))
      (fun q => IsDedekindDomain.mem_primesOverFinset_iff hp0 (𝓞 𝔽))]
  rw [hsub]
  calc ∑ q ∈ IsDedekindDomain.primesOverFinset p (𝓞 𝔽), q.ramificationIdx ℤ * q.inertiaDeg ℤ
      ≤ ∑ q ∈ IsDedekindDomain.primesOverFinset p (𝓞 𝔽),
          ((if q.ramificationIdx ℤ = 1 then q.inertiaDeg ℤ else 0) +
            (if q.ramificationIdx ℤ = 1 then 0 else q.ramificationIdx ℤ * q.inertiaDeg ℤ)) := by
        refine Finset.sum_le_sum fun q _ => ?_
        split_ifs with h
        · simp [h]
        · simp
    _ = _ := Finset.sum_add_distrib
    _ ≤ s.card + 2 * padicValInt P (discr 𝔽) := Nat.add_le_add hs hr

end w_arith.AllDegreesForm_1
