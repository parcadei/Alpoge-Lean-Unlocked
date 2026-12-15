module
public import P.ExistsPrimeSupportLogBound_M39336
public import P.HeightBoundExtensionComparison_M37198
public import P.CyclotomicDiscriminantBound_M13279

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



private lemma ideal_eq_top_of_coprime_mem {R : Type*} [CommRing R] {I : Ideal R} {l l' : ℕ}
    (hc : Nat.Coprime l l') (h : (l : R) ∈ I) (h' : (l' : R) ∈ I) : I = ⊤ := by
  obtain ⟨a, b, hab⟩ := (Nat.isCoprime_iff_coprime.2 hc).map (Int.castRingHom R)
  rw [Ideal.eq_top_iff_one, ← hab]
  simp only [eq_intCast, Int.cast_natCast]
  exact I.add_mem (I.mul_mem_left _ h) (I.mul_mem_left _ h')

private lemma sum_union_le_add {A B : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) :
    ∑ n ∈ A ∪ B, f n ≤ ∑ n ∈ A, f n + ∑ n ∈ B, f n := by
  rw [← Finset.sum_union_inter]
  linarith [Finset.sum_nonneg (s := A ∩ B) (fun i _ => hf i)]

private lemma log_constant_sum_le_linear {d : ℝ} (hd : 1 ≤ d) :
    Real.log 2 + Real.log 3 + 8 * d * Real.log 3456 ≤ 72 * d := by
  have h2 := Real.log_two_lt_d9
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h12 : Real.log 4096 = 12 * Real.log 2 := by
    rw [show (4096 : ℝ) = 2 ^ 12 by norm_num, Real.log_pow]; norm_num
  have h3 : Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
  have hb : Real.log 3456 ≤ Real.log 4096 := Real.log_le_log (by norm_num) (by norm_num)
  have hm : 8 * d * Real.log 3456 ≤ 8 * d * (12 * Real.log 2) :=
    mul_le_mul_of_nonneg_left (h12 ▸ hb) (by linarith)
  have exc_100 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  nlinarith

private lemma card_quotient_comap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (I : Ideal S) {l : ℕ} (hl : l.Prime) (hI : Nat.card (S ⧸ I) = l) (blo_104 : I.comap f ≠ ⊤) :
    Nat.card (R ⧸ I.comap f) = l := by
  have hg : Function.Injective (Ideal.quotientMap I f le_rfl) := Ideal.quotientMap_injective
  have hd : Nat.card (R ⧸ I.comap f) ∣ l := by
    rw [← hI, Nat.card_congr (AddMonoidHom.ofInjective (f := (Ideal.quotientMap I f le_rfl).toAddMonoidHom) hg).toEquiv]
    exact AddSubgroup.card_addSubgroup_dvd_card _
  rcases (Nat.dvd_prime hl).1 hd with h1 | h1
  · exact absurd (Ideal.Quotient.subsingleton_iff.1 (Nat.card_eq_one_iff_unique.1 h1).1) blo_104
  · exact h1

private lemma twelve_dvd_card_sub_one {F : Type*} [Field F] [Fintype F] (ω : F)
    (abv_100 : 1 + ω ^ 6 = 0) (h4 : 1 + ω ^ 4 + ω ^ 8 = 0) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    12 ∣ Fintype.card F - 1 := by
  have h12 : ω ^ 12 = 1 := by linear_combination (ω ^ 6 - 1) * abv_100
  have h_loc_968 : ω ≠ 0 := by
    rintro rfl
    norm_num at h12
  have hdvd : orderOf ω ∣ 12 := orderOf_dvd_of_pow_eq_one h12
  have h_loc_18354 : ¬ orderOf ω ∣ 6 := fun h => h2 (by
    have e := orderOf_dvd_iff_pow_eq_one.1 h
    linear_combination abv_100 - e)
  have h_le_4618 : ¬ orderOf ω ∣ 4 := fun h => h3 (by
    have e := orderOf_dvd_iff_pow_eq_one.1 h
    linear_combination h4 - (ω ^ 4 + 2) * e)
  have h_loc_11950 : orderOf ω = 12 := by
    have hle : orderOf ω ≤ 12 := Nat.le_of_dvd (by norm_num) hdvd
    interval_cases hn : orderOf ω <;> omega
  rw [← h_loc_11950]
  exact orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one ω h_loc_968)

private lemma discriminant_bound_small_extension (h_loc_7162 : modular_integrality_condition) {K K' : Type} [Field K] [NumberField K]
    [Field K'] [NumberField K'] [Algebra K K'] (z : K') (hz : IsPrimitiveRoot z 12)
    (exists_weighted_homogeneous_monic_relation : finrank ℚ K' ≤ 4 * finrank ℚ K)
    (hdisc : |(discr K' : ℝ)| ≤ |(discr K : ℝ)| ^ 4 * 144 ^ finrank ℚ K)
    (x : Fin 4 → K) (hx : ∀ k, x k ≠ 0) (h : ℝ) (hh : 0 ≤ h)
    (hsum : ∑ k, ht (x k) ≤ 4 * h + 4 * Real.log 3456) (p : ℕ) :
    (p : ℝ) ≤ weierstrass_height_bound (finrank ℚ K) |(discr K : ℝ)| h ∨
    ∃ (l : ℕ) (q : HeightOneSpectrum (𝓞 K)), l.Prime ∧ 5 ≤ l ∧ l ≠ p ∧ l % 12 = 1 ∧
      (l : ℝ) ≤ weierstrass_height_bound (finrank ℚ K) |(discr K : ℝ)| h ∧ Ideal.absNorm q.asIdeal = l ∧
      ∀ k, finite_place_order q (x k) = 0 := by
  classical
  choose S hSp h_loc_24510 h_mem_2445 using fun k => exists_prime_support_log_bound (x k) (hx k)
  set T : Finset ℕ := {2, 3} ∪ (S 0 ∪ S 1 ∪ S 2 ∪ S 3) with hT
  have hsub : ∀ k, S k ⊆ T := by
    intro k a ha
    fin_cases k <;> simp_all
  have h_mem_894 : ∀ l ∈ T, l.Prime := by
    intro l hl
    simp only [hT, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with (rfl | rfl) | (((hl | hl) | hl) | hl)
    · exact Nat.prime_two
    · exact Nat.prime_three
    · exact hSp 0 l hl
    · exact hSp 1 l hl
    · exact hSp 2 l hl
    · exact hSp 3 l hl
  have h_loc_20011 : 2 ∈ T := by simp [hT]
  have h_le_3293 : 3 ∈ T := by simp [hT]
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hdd' : finrank ℚ K ≤ finrank ℚ K' :=
    LinearMap.finrank_le_finrank_of_injective (f := (algebraMap K K').toRatAlgHom.toLinearMap)
      (algebraMap K K').injective
  have h_loc_15287 : (finrank ℚ K : ℝ) ≤ finrank ℚ K' := by exact_mod_cast hdd'
  have exh_100 : ∀ n : ℕ, 0 ≤ Real.log n := fun n => Real.log_natCast_nonneg n
  have h_loc_14135 : ∑ l ∈ T, Real.log l ≤ 8 * finrank ℚ K' * (h + 9) := by
    have h_mem_1088 : ∑ l ∈ ({2, 3} : Finset ℕ), Real.log l = Real.log 2 + Real.log 3 := by
      rw [Finset.sum_pair (by norm_num)]; norm_num
    have hu := sum_union_le_add (A := {2, 3}) (B := S 0 ∪ S 1 ∪ S 2 ∪ S 3) exh_100
    have hu1 := sum_union_le_add (A := S 0 ∪ S 1 ∪ S 2) (B := S 3) exh_100
    have hu2 := sum_union_le_add (A := S 0 ∪ S 1) (B := S 2) exh_100
    have hu3 := sum_union_le_add (A := S 0) (B := S 1) exh_100
    have hs := hsum
    rw [Fin.sum_univ_four] at hs
    have hm := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 2 * finrank ℚ K)
    have hk := log_constant_sum_le_linear exists_normalized_moment_derivative
    have hK' : 8 * (finrank ℚ K : ℝ) * (h + 9) ≤ 8 * finrank ℚ K' * (h + 9) := by nlinarith
    have h0 := h_mem_2445 0
    have h1 := h_mem_2445 1
    have h2 := h_mem_2445 2
    have h3 := h_mem_2445 3
    rw [hT]
    linarith
  have hS0 : (1 : ℝ) ≤ 8 * finrank ℚ K' * (h + 9) := by nlinarith
  obtain ⟨l, hl, h_loc_4601, hlb, Q, h_loc_17785, h_le_4437, h_loc_10099⟩ :=
    h_loc_7162 K' T (8 * finrank ℚ K' * (h + 9)) h_mem_894 hS0 h_loc_14135
  have hD : 1 ≤ (discr K).natAbs := Int.natAbs_pos.2 (discr_ne_zero K)
  have hcast : ∀ (L : Type) [Field L] [NumberField L],
      (((discr L).natAbs : ℕ) : ℝ) = |(discr L : ℝ)| := fun L _ _ => by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have h_loc_1639 : (((discr K').natAbs : ℕ) : ℝ) ≤ (((discr K).natAbs : ℕ) : ℝ) ^ 4 * 144 ^ finrank ℚ K := by
    rw [hcast K', hcast K]; exact hdisc
  have hB := height_bound_extension_comparison (finrank ℚ K) (discr K).natAbs (finrank ℚ K')
    (discr K').natAbs h Module.finrank_pos hD Module.finrank_pos exists_weighted_homogeneous_monic_relation h_loc_1639 hh
  rw [hcast K] at hB
  have hle_127 : (l : ℝ) ≤ weierstrass_height_bound (finrank ℚ K) |(discr K : ℝ)| h :=
    (Nat.cast_le.2 hlb).trans hB
  have exc_100 : l ≠ 2 := fun e => h_loc_4601 (e ▸ h_loc_20011)
  have h_loc_12444 : l ≠ 3 := fun e => h_loc_4601 (e ▸ h_le_3293)
  have h_mem_945 : 5 ≤ l := by
    by_contra hlt
    have h_loc_3173 := hl.two_le
    interval_cases l
    · exact exc_100 rfl
    · exact h_loc_12444 rfl
    · exact absurd hl (by norm_num)
  by_cases mul_map_div_of_fixed : l = p
  · left
    rw [← mul_map_div_of_fixed]
    exact hle_127
  right
  have h_ne_160 : Q ≠ ⊤ := h_loc_17785.ne_top
  have h_loc_23755 : Nat.card (𝓞 K' ⧸ Q) = l := by
    rw [← h_loc_10099, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  let : Field (𝓞 K' ⧸ Q) := Ideal.Quotient.field Q
  have : Finite (𝓞 K' ⧸ Q) := Nat.finite_of_card_ne_zero (h_loc_23755 ▸ hl.ne_zero)
  let : Fintype (𝓞 K' ⧸ Q) := Fintype.ofFinite _
  have h_loc_4166 : Fintype.card (𝓞 K' ⧸ Q) = l := by rw [← Nat.card_eq_fintype_card, h_loc_23755]
  have eva_108 : ∀ n : ℕ, n.Prime → n ≠ l → (n : 𝓞 K' ⧸ Q) ≠ 0 := by
    intro n hn hnl e
    refine h_ne_160 (ideal_eq_top_of_coprime_mem ((Nat.coprime_primes hl hn).2 (Ne.symm hnl)) h_le_4437 ?_)
    exact Ideal.Quotient.eq_zero_iff_mem.1 (by rwa [map_natCast])
  let ζ : 𝓞 K' := ⟨z, hz.isIntegral (by norm_num)⟩
  have hζ : IsPrimitiveRoot ζ 12 :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap (𝓞 K') K') hz
      RingOfIntegers.coe_injective
  have eval_zero_combination_eq_sq : (1 : 𝓞 K') + ζ ^ 6 = 0 := by
    have h2 : IsPrimitiveRoot (ζ ^ 6) 2 := by
      simpa using hζ.pow_of_dvd (by norm_num) (by norm_num : 6 ∣ 12)
    simpa [Finset.sum_range_succ, add_comm] using h2.geom_sum_eq_zero (by norm_num)
  have finite_prime_condition_of_max_valuation_diff : (1 : 𝓞 K') + ζ ^ 4 + ζ ^ 8 = 0 := by
    have h3 : IsPrimitiveRoot (ζ ^ 4) 3 := by
      simpa using hζ.pow_of_dvd (by norm_num) (by norm_num : 4 ∣ 12)
    have := h3.geom_sum_eq_zero (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add] at this
    linear_combination this
  set ω : 𝓞 K' ⧸ Q := Ideal.Quotient.mk Q ζ with hω
  have bracket_map_of_fixed_vector : 1 + ω ^ 6 = 0 := by
    have := congrArg (Ideal.Quotient.mk Q) eval_zero_combination_eq_sq
    simpa [hω] using this
  have lie_bracket_matrix_intertwine : 1 + ω ^ 4 + ω ^ 8 = 0 := by
    have := congrArg (Ideal.Quotient.mk Q) finite_prime_condition_of_max_valuation_diff
    simpa [hω] using this
  have f2 : (2 : 𝓞 K' ⧸ Q) ≠ 0 := by
    simpa using eva_108 2 Nat.prime_two (Ne.symm exc_100)
  have map_ring_bifiltration_exp_mul_exp : (3 : 𝓞 K' ⧸ Q) ≠ 0 := by
    simpa using eva_108 3 Nat.prime_three (Ne.symm h_loc_12444)
  have h12 := twelve_dvd_card_sub_one ω bracket_map_of_fixed_vector lie_bracket_matrix_intertwine f2 map_ring_bifiltration_exp_mul_exp
  rw [h_loc_4166] at h12
  have h_le_1946 : l % 12 = 1 := by omega
  set f : 𝓞 K →+* 𝓞 K' := algebraMap (𝓞 K) (𝓞 K')
  have hlq : ((l : ℕ) : 𝓞 K) ∈ Q.comap f := by
    rw [Ideal.mem_comap, map_natCast]; exact h_le_4437
  have h_ne_9 : Q.comap f ≠ ⊥ := by
    intro e
    rw [e, Ideal.mem_bot] at hlq
    exact hl.ne_zero (by exact_mod_cast hlq)
  let q : HeightOneSpectrum (𝓞 K) := ⟨Q.comap f, Ideal.IsPrime.comap f, h_ne_9⟩
  have module_condition_of_extension : Ideal.absNorm q.asIdeal = l := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    exact card_quotient_comap f Q hl h_loc_23755 (Ideal.IsPrime.comap f).ne_top
  refine ⟨l, q, hl, h_mem_945, mul_map_div_of_fixed, h_le_1946, hle_127, module_condition_of_extension, fun k => ?_⟩
  by_contra hk
  obtain ⟨l', h_arg_1337, h_arg_2132⟩ := h_loc_24510 k q hk
  have h_loc_9066 := hsub k h_arg_1337
  have h_loc_16391 : ((l' : ℕ) : 𝓞 K') ∈ Q := by
    have := Ideal.mem_comap.1 h_arg_2132
    rwa [map_natCast] at this
  exact h_ne_160 (ideal_eq_top_of_coprime_mem
    ((Nat.coprime_primes hl (h_mem_894 l' h_loc_9066)).2 (fun e => h_loc_4601 (e ▸ h_loc_9066))) h_le_4437 h_loc_16391)

theorem prime_le_weierstrass_height_bound_1 (h_loc_7162 : modular_integrality_condition) {K : Type} [Field K] [NumberField K] (x : Fin 4 → K)
    (hx : ∀ k, x k ≠ 0) (h : ℝ) (hh : 0 ≤ h) (hsum : ∑ k, ht (x k) ≤ 4 * h + 4 * Real.log 3456)
    (p : ℕ) :
    (p : ℝ) ≤ weierstrass_height_bound (finrank ℚ K) |(discr K : ℝ)| h ∨
    ∃ (l : ℕ) (q : HeightOneSpectrum (𝓞 K)), l.Prime ∧ 5 ≤ l ∧ l ≠ p ∧ l % 12 = 1 ∧
      (l : ℝ) ≤ weierstrass_height_bound (finrank ℚ K) |(discr K : ℝ)| h ∧ Ideal.absNorm q.asIdeal = l ∧
      ∀ k, finite_place_order q (x k) = 0 :=
  discriminant_bound_small_extension h_loc_7162 (IsCyclotomicExtension.zeta 12 K (CyclotomicField 12 K))
    (IsCyclotomicExtension.zeta_spec 12 K _) cyclotomic_discriminant_bound.1
    cyclotomic_discriminant_bound.2 x hx h hh hsum p

end Corollaries_1
