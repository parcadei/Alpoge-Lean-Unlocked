module

public import P.IsGaloisGroupFixingIntegers_M01532

@[expose] public section

namespace com_125

open NumberField Ideal

variable (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]

theorem sum_galois_prime_weight {p : ℕ} (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ discr L) :
    ∑ c : L ≃ₐ[ℚ] L, galois_prime_weight L c p = 1 := by
  have eva_108 := card_primes_over_ne_zero (L := L) hp
  simp only [galois_prime_weight, hp, hd, not_false_eq_true, and_self, ↓reduceIte]
  rw [← Finset.sum_div, ← Nat.cast_sum, ← card_frobenius_fiber hp hd,
    div_self (Nat.cast_ne_zero.mpr eva_108)]

theorem galois_prime_weight_condition : measure_profile_condition (galois_prime_weight L) := by
  refine ⟨fun c p => ?_, fun p => ?_, ?_⟩
  · unfold galois_prime_weight
    split_ifs <;> positivity
  · by_cases h : p.Prime ∧ ¬ (p : ℤ) ∣ discr L
    · exact (sum_galois_prime_weight L h.1 h.2).le
    · simp only [galois_prime_weight, h, ↓reduceIte, Finset.sum_const_zero]
      exact zero_le_one
  · refine (Nat.divisors (discr L).natAbs).finite_toSet.subset fun p hp => ?_
    obtain ⟨hpp, hs⟩ := hp
    have hd : (p : ℤ) ∣ discr L := by
      by_contra hd
      exact hs (sum_galois_prime_weight L hpp hd)
    rw [Finset.mem_coe, Nat.mem_divisors]
    exact ⟨Int.natCast_dvd.mp hd, Int.natAbs_ne_zero.mpr (discr_ne_zero L)⟩

open scoped Classical in
theorem prime_weight_fixing_subgroup (K : IntermediateField ℚ L) {p : ℕ} (hp : p.Prime)
    (hd : ¬ (p : ℤ) ∣ discr L) :
    (prime_field_degree K p : ℝ) = Module.finrank ℚ L / Nat.card K.fixingSubgroup *
      ∑ c ∈ (Finset.univ.filter (· ∈ K.fixingSubgroup)), galois_prime_weight L c p := by
  have := prime_span_is_maximal hp
  obtain ⟨⟨P₀, hP₀⟩⟩ : Nonempty ((span {(p : ℤ)}).primesOver (𝓞 L)) := inferInstance
  have hg := card_primes_over_ne_zero (L := L) hp
  have hsum : ∑ c ∈ (Finset.univ.filter (· ∈ K.fixingSubgroup)), galois_prime_weight L c p =
      (Nat.card {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L) ∧
        ∃ c ∈ K.fixingSubgroup, IsArithFrobAt ℤ c P} : ℝ) /
      Nat.card {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)} := by
    simp only [galois_prime_weight, hp, hd, not_false_eq_true, and_self, ↓reduceIte]
    rw [← Finset.sum_div, ← Nat.cast_sum, ← card_frobenius_predicate_eq_sum hp hd (· ∈ K.fixingSubgroup)]
  have h1 : (Nat.card {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)} : ℝ) *
      P₀.inertiaDeg ℤ = Module.finrank ℚ L := by
    exact_mod_cast card_primes_mul_inertia_degree hp hd hP₀
  have h2 : (Nat.card {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L) ∧
      ∃ c ∈ K.fixingSubgroup, IsArithFrobAt ℤ c P} : ℝ) * P₀.inertiaDeg ℤ =
      prime_field_degree K p * Nat.card K.fixingSubgroup := by
    exact_mod_cast exists_prime_over_with_fixing_frobenius K hp hd hP₀
  have hH : (Nat.card K.fixingSubgroup : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have := hP₀.1
  have hf : (P₀.inertiaDeg ℤ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Ideal.inertiaDeg_pos P₀ ℤ).ne'
  have hg' : (Nat.card {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)} : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hg
  rw [hsum, ← h1]
  field_simp
  linear_combination -1 * h2

open scoped Classical in
theorem exceptional_prime_weight_eq {p : ℕ} (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ discr L) :
    (prime_field_degree L p : ℝ) = if p ∈ exceptional_primes L then (Module.finrank ℚ L : ℝ) else 0 := by
  have hg := card_primes_over_ne_zero (L := L) hp
  have h_loc_13512 : galois_prime_weight L 1 p =
      (Nat.card {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L) ∧
        IsArithFrobAt ℤ (1 : L ≃ₐ[ℚ] L) P} : ℝ) /
      Nat.card {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)} := by
    simp only [galois_prime_weight, hp, hd, not_false_eq_true, and_self, ↓reduceIte]
  have hr : prime_field_degree L p = Nat.card {P : Ideal (𝓞 L) //
      P ∈ (span {(p : ℤ)}).primesOver (𝓞 L) ∧ IsArithFrobAt ℤ (1 : L ≃ₐ[ℚ] L) P} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun P =>
      ⟨fun h => ⟨mem_primes_over_of_abs_norm_eq hp h.1 h.2,
        (one_is_arith_frob_iff_norm hp (mem_primes_over_of_abs_norm_eq hp h.1 h.2)).mpr h.2⟩,
       fun h => ⟨h.1.1, (one_is_arith_frob_iff_norm hp h.1).mp h.2⟩⟩)
  by_cases hex : ∃ P ∈ (span {(p : ℤ)}).primesOver (𝓞 L), IsArithFrobAt ℤ (1 : L ≃ₐ[ℚ] L) P
  · obtain ⟨P₀, hP₀, h1⟩ := hex
    have szp_100 : ∀ P ∈ (span {(p : ℤ)}).primesOver (𝓞 L), IsArithFrobAt ℤ (1 : L ≃ₐ[ℚ] L) P := by
      intro P hP
      have := hP.1
      have := hP.2
      have := hP₀.1
      have := hP₀.2
      obtain ⟨τ, hτ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (span {(p : ℤ)}) P₀ P (L ≃ₐ[ℚ] L)
      have h2 := h1.conj τ
      rwa [mul_one, mul_inv_cancel, hτ] at h2
    have h_loc_21209 : Nat.card {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L) ∧
        IsArithFrobAt ℤ (1 : L ≃ₐ[ℚ] L) P} =
        Nat.card {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun P => ⟨fun h => h.1, fun h => ⟨h, szp_100 P h⟩⟩)
    have hsplit : p ∈ exceptional_primes L :=
      ⟨hp, by rw [h_loc_13512, h_loc_21209, div_self (Nat.cast_ne_zero.mpr hg)]⟩
    have hf : P₀.inertiaDeg ℤ = 1 :=
      Nat.pow_right_injective hp.two_le (((abs_norm_eq_pow_inertia_deg hP₀).symm.trans
        ((one_is_arith_frob_iff_norm hp hP₀).mp h1)).trans (pow_one p).symm)
    have hn := card_primes_mul_inertia_degree hp hd hP₀
    rw [hf, mul_one] at hn
    simp only [hsplit, ↓reduceIte]
    rw [hr, h_loc_21209, hn]
  · have hr0 : Nat.card {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L) ∧
        IsArithFrobAt ℤ (1 : L ≃ₐ[ℚ] L) P} = 0 := by
      rw [Nat.card_eq_zero]
      left
      exact ⟨fun P => hex ⟨P.1, P.2.1, P.2.2⟩⟩
    have hns : p ∉ exceptional_primes L := fun h => by
      have h2 := h.2
      rw [h_loc_13512, hr0, Nat.cast_zero, zero_div] at h2
      exact zero_ne_one h2
    simp only [hns, ↓reduceIte]
    rw [hr, hr0, Nat.cast_zero]

end com_125
