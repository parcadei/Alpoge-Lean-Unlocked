module
public import P.GaloisExtensionCondition_M27534

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open NumberField Module UniqueFactorizationMonoid

private lemma prime_pow_dvd_iff_le_count {R : Type*} [CommRing R]
    [IsDedekindDomain R] {P I : Ideal R} (hP : Irreducible P) (hI : I ≠ ⊥) (k : ℕ) :
    P ^ k ∣ I ↔ k ≤ (normalizedFactors I).count P := by
  rw [pow_dvd_iff_le_emultiplicity, emultiplicity_eq_count_normalizedFactors hP hI,
    normalize_eq, Nat.cast_le]

private lemma ideal_map_dvd_of_dvd {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T)
    {I J : Ideal R} (h : I ∣ J) : I.map f ∣ J.map f := by
  obtain ⟨K, rfl⟩ := h
  exact ⟨K.map f, Ideal.map_mul _ _ _⟩

theorem dedekind_galois_property : galois_number_field_condition_3 := by
  intro hloc F L _ _ _ _ _ _ S hS
  set f := algebraMap (𝓞 F) (𝓞 L)
  set n : ℕ := finrank F L
  set X : Ideal (𝓞 L) := Ideal.span {((n : ℕ) : 𝓞 L)} * (∏ w ∈ S, w).map f with h_loc_21112
  by_cases hX : X = ⊥
  · rw [hX, ← Ideal.zero_eq_bot]
    exact dvd_zero _
  have h_ne_23 : differentIdeal (𝓞 F) (𝓞 L) ≠ ⊥ := differentIdeal_ne_bot
  rw [dvd_iff_normalizedFactors_le_normalizedFactors h_ne_23 hX, Multiset.le_iff_count]
  intro P
  by_cases h_loc_5735 : P ∈ normalizedFactors (differentIdeal (𝓞 F) (𝓞 L))
  swap
  · rw [Multiset.count_eq_zero_of_notMem h_loc_5735]
    exact Nat.zero_le _
  have hPprime : Prime P := prime_of_normalized_factor P h_loc_5735
  have hPirr : Irreducible P := hPprime.irreducible
  have h_ne_107 : P ≠ ⊥ := ne_zero_of_mem_normalizedFactors h_loc_5735
  have : P.IsPrime := Ideal.isPrime_of_prime hPprime
  have h_loc_1328 : P ∣ differentIdeal (𝓞 F) (𝓞 L) := dvd_of_mem_normalizedFactors h_loc_5735
  set w := P.under (𝓞 F)
  have hw : w ≠ ⊥ := mt Ideal.eq_bot_of_under_eq_bot h_ne_107
  have h_loc_23872 : w ∈ S := by
    by_contra h_loc_23872
    exact dvd_differentIdeal_iff.mp h_loc_1328 (hS w inferInstance hw h_loc_23872 P inferInstance inferInstance)
  have hinj : Function.Injective f := FaithfulSMul.algebraMap_injective _ _
  have is_unit_of_matrix_base_change : ∀ I : Ideal (𝓞 F), I ≠ ⊥ → I.map f ≠ ⊥ :=
    fun I hI ↦ (Ideal.map_eq_bot_iff_of_injective hinj).not.mpr hI
  have form_nonneg_of_mem : ((n : ℕ) : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  set N : Ideal (𝓞 F) := Ideal.span {((n : ℕ) : 𝓞 F)}
  have hN : N ≠ ⊥ := (Ideal.span_singleton_eq_bot).not.mpr form_nonneg_of_mem
  have h_irred_28 : Irreducible w := (Ideal.prime_of_isPrime hw inferInstance).irreducible
  set c := (normalizedFactors N).count w
  have hc : w ^ c ∣ N := (prime_pow_dvd_iff_le_count h_irred_28 hN c).mpr le_rfl
  have hc1 : ¬ w ^ (c + 1) ∣ N := by
    rw [prime_pow_dvd_iff_le_count h_irred_28 hN]
    omega
  have hnj : ((n : ℕ) : 𝓞 F) ∉ w ^ (c + 1) := fun h ↦
    hc1 (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr h))
  set Y := (w ^ (c + 1)).map f
  have hY : Y ≠ ⊥ := is_unit_of_matrix_base_change _ (pow_ne_zero _ hw)
  set m := (normalizedFactors Y).count P
  have hm1 : P ^ m ∣ Y := (prime_pow_dvd_iff_le_count hPirr hY m).mpr le_rfl
  have par_101 : ¬ P ^ (m + 1) ∣ Y := by
    rw [prime_pow_dvd_iff_le_count hPirr hY]
    omega
  have hnd := hloc F L P h_ne_107 (c + 1) m hnj hm1 par_101
  rw [prime_pow_dvd_iff_le_count hPirr h_ne_23] at hnd
  have hlo_136 : Ideal.span {((n : ℕ) : 𝓞 L)} = N.map f := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hYX : Y ∣ X := by
    have hsplit : Y = (w ^ c).map f * w.map f := by
      simp only [Y, pow_succ, Ideal.map_mul]
    rw [hsplit, h_loc_21112, hlo_136]
    exact mul_dvd_mul (ideal_map_dvd_of_dvd f hc)
      (ideal_map_dvd_of_dvd f (Finset.dvd_prod_of_mem _ h_loc_23872))
  have h_loc_7353 := (prime_pow_dvd_iff_le_count hPirr hX m).mp (hm1.trans hYX)
  omega

end w_arith.AbelianHeights_1
