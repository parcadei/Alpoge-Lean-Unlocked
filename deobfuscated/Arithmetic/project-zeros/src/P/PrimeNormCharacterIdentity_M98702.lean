module

public import P.GaloisSeries_M82919
public import P.TwoLeAbsNormMaximalIdeal_M88355
public import P.FinitePrimesOverRationalPrime_M45137
public import P.FrobeniusPowCongruenceIff_M81477

@[expose] public section

namespace ExtendedRiemannHypothesis_1.FiniteModularConfigurations.padic_abelian_variety_condition

open NumberField IsDedekindDomain

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem prime_norm_character_identity (φ : Gal(M/ℚ) → ℂ) (v : HeightOneSpectrum (𝓞 ℚ))
    (wed_100 : ¬ ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ discr M) (j : ℕ) (hj : 1 ≤ j) :
    ∑ c : Gal(M/ℚ), (com_125.galois_prime_weight M c (Ideal.absNorm v.asIdeal) : ℂ) * φ (c ^ j) =
      frobenius_power_value (K := ℚ) φ v j := by
  classical
  have hp : (Ideal.absNorm v.asIdeal).Prime := abs_norm_prime_rational v
  have hcard : Nat.card (𝓞 ℚ ⧸ v.asIdeal) = Ideal.absNorm v.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  set p := Ideal.absNorm v.asIdeal with h_loc_5588
  set S : Set (Ideal (𝓞 M)) := (Ideal.span {(p : ℤ)}).primesOver (𝓞 M) with h_loc_17124
  have hS : S.Finite := UniformSectionFrameBounds.finite_primes_over_rational_prime hp
  have hex : ∀ Q : Ideal (𝓞 M), ∃ σ : Gal(M/ℚ), Q ∈ S → IsArithFrobAt ℤ σ Q := fun Q => by
    by_cases hQ : Q ∈ S
    · obtain ⟨σ, hσ⟩ := UniformSectionFrameBounds.exists_arith_frob_at hp hQ
      exact ⟨σ, fun _ => hσ⟩
    · exact ⟨1, fun h => absurd h hQ⟩
  choose fr hfr using hex
  have h_mem_2 : ∀ Q ∈ S, ∀ c : Gal(M/ℚ), IsArithFrobAt ℤ c Q ↔ c = fr Q := by
    intro Q hQ c
    have h1 := polynomial_matrix_condition_over_field.frobenius_pow_congruence_iff hp wed_100 hQ (hfr Q hQ) 1 c
    rw [pow_one, pow_one] at h1
    rw [← h1]
    simp only [AlgHom.IsArithFrobAt, MulSemiringAction.toAlgHom_apply, UniformSectionFrameBounds.card_quotient_under_prime hp hQ]
  have hinj : Function.Injective (fun Q : Ideal (𝓞 M) => (Q, fr Q ^ j)) :=
    fun _ _ h => congrArg Prod.fst h
  have hF : ideal_galois_pairs (L := M) v j = (fun Q : Ideal (𝓞 M) => (Q, fr Q ^ j)) '' S := by
    ext ⟨Q, g⟩
    simp only [ideal_galois_pairs, Set.mem_ofPred_eq, Set.mem_image, Prod.mk.injEq]
    rw [hcard]
    constructor
    · rintro ⟨hQp, h_loc_18077, hg⟩
      have hQ : Q ∈ S := (UniformSectionFrameBounds.lies_over_iff_mem_primes_over_norm v Q).1 ⟨hQp, h_loc_18077⟩
      exact ⟨Q, hQ, rfl, ((polynomial_matrix_condition_over_field.frobenius_pow_congruence_iff hp wed_100 hQ (hfr Q hQ) j g).1 hg).symm⟩
    · rintro ⟨Q', hQ', rfl, rfl⟩
      obtain ⟨hQp, h_loc_18077⟩ := (UniformSectionFrameBounds.lies_over_iff_mem_primes_over_norm v Q').2 hQ'
      exact ⟨hQp, h_loc_18077, (polynomial_matrix_condition_over_field.frobenius_pow_congruence_iff hp wed_100 hQ' (hfr Q' hQ') j _).2 rfl⟩
  have h_loc_13512 : ∀ c : Gal(M/ℚ), (com_125.galois_prime_weight M c p : ℂ) =
      ((hS.toFinset.filter (fun Q => fr Q = c)).card : ℂ) / (hS.toFinset.card : ℂ) := by
    intro c
    have e1 : Nat.card {P : Ideal (𝓞 M) // P ∈ S ∧ IsArithFrobAt ℤ c P} =
        (hS.toFinset.filter (fun Q => fr Q = c)).card := by
      rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun P => by
        simp only [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset]
        exact ⟨fun h => ⟨h.1, ((h_mem_2 P h.1 c).1 h.2).symm⟩,
          fun h => ⟨h.1, (h_mem_2 P h.1 c).2 h.2.symm⟩⟩)
    have e2 : Nat.card {P : Ideal (𝓞 M) // P ∈ S} = hS.toFinset.card := by
      rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card S hS]
    rw [com_125.galois_prime_weight, ite_eq_left ⟨hp, wed_100⟩, e1, e2]
    push_cast
    rfl
  have hlo_133 : ∑ Q ∈ hS.toFinset, φ (fr Q ^ j) =
      ∑ c : Gal(M/ℚ), ((hS.toFinset.filter (fun Q => fr Q = c)).card : ℂ) * φ (c ^ j) := by
    rw [← Finset.sum_fiberwise hS.toFinset fr (fun Q => φ (fr Q ^ j))]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_congr rfl (fun Q hQ => by rw [(Finset.mem_filter.1 hQ).2]), Finset.sum_const,
      nsmul_eq_mul]
  rw [frobenius_power_value, hF, finsum_mem_image hinj.injOn, Set.ncard_image_of_injective S hinj,
    finsum_mem_eq_finite_toFinset_sum _ hS, Set.ncard_eq_toFinset_card S hS, hlo_133, Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [h_loc_13512 c]
  ring

end ExtendedRiemannHypothesis_1.FiniteModularConfigurations.padic_abelian_variety_condition
