import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusPrimeSet_M20871
import P.SumExEqIteDvd_M71685
import P.TendstoOfFlatValuationTransfer_M58045
import P.CardCoordinateExtension_M64010
import P.IdealCharacterSeriesSummable_M64436
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.FinitePlacesGeTwo_M92301
import P.ExistsScalarMultipleOfEvaluation_M48102
import P.TwoLeAbsNormMaximalIdeal_M03360
import P.RelativeNormCharacterFactorization_M82430

namespace Deduction_1.IdealSeries

open NumberField NumberField.InfinitePlace Complex Filter Topology

noncomputable section

variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
  [IsGalois K K']

private theorem exists_prime_factor_norm_mem {S : Type} [CommRing S] (P : Ideal S) (hP : P.IsPrime) :
    ∀ a : ℕ, a ≠ 0 → (a : S) ∈ P → ∃ ℓ ∈ a.primeFactors, (ℓ : S) ∈ P := by
  refine Nat.recOnMul (motive := fun a => a ≠ 0 → (a : S) ∈ P → ∃ ℓ ∈ a.primeFactors, (ℓ : S) ∈ P)
    ?_ ?_ ?_ ?_
  · intro h
    exact absurd rfl h
  · intro _ h
    rw [Nat.cast_one] at h
    exact absurd ((Ideal.eq_top_iff_one P).mpr h) hP.ne_top
  · intro p hp _ h
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, dvd_rfl, hp.ne_zero⟩, h⟩
  · intro a b ha hb hab h
    rw [Nat.cast_mul] at h
    have ha0 : a ≠ 0 := left_ne_zero_of_mul hab
    have analytic_polynomial_condition_of_special_linear : b ≠ 0 := right_ne_zero_of_mul hab
    rcases hP.mem_or_mem h with h | h
    · obtain ⟨ℓ, hℓ, h_arg_8357⟩ := ha ha0 h
      exact ⟨ℓ, Nat.primeFactors_mono (dvd_mul_right a b) hab hℓ, h_arg_8357⟩
    · obtain ⟨ℓ, hℓ, h_arg_8357⟩ := hb analytic_polynomial_condition_of_special_linear h
      exact ⟨ℓ, Nat.primeFactors_mono (dvd_mul_left b a) hab hℓ, h_arg_8357⟩

private theorem dvd_of_nat_mem_prime_ideal {S : Type} [CommRing S] (P : Ideal S) (hP : P.IsPrime) (ℓ a : ℕ)
    (hℓ : ℓ.Prime) (h_arg_8357 : (ℓ : S) ∈ P) (h_loc_18871 : (a : S) ∈ P) : ℓ ∣ a := by
  by_contra h
  have hc : IsCoprime (ℓ : ℤ) (a : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((hℓ.coprime_iff_not_dvd).mpr h)
  obtain ⟨u, v, huv⟩ := hc.map (Int.castRingHom S)
  apply hP.ne_top
  rw [Ideal.eq_top_iff_one, ← huv]
  simp only [eq_intCast, Int.cast_natCast]
  exact P.add_mem (P.mul_mem_left _ h_arg_8357) (P.mul_mem_left _ h_loc_18871)

private theorem exists_finite_exceptional_primes {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K']
    [Algebra K K'] [IsGalois K K'] (c' : IdealCharacterData K') :
    ∃ T : Finset ℕ, (∀ ℓ ∈ T, ℓ.Prime) ∧
      (∀ p : Ideal (𝓞 K), p.IsMaximal → two_operator_vanishing_principle.ideal_galois_condition K K' p → ∃ ℓ ∈ T, (ℓ : 𝓞 K) ∈ p) ∧
      (∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K'),
        (∀ ℓ ∈ T, ¬ ℓ ∣ Ideal.absNorm v.asIdeal) → IsCoprime v.asIdeal c'.modulus) := by
  obtain ⟨R, hR⟩ := two_operator_vanishing_principle.submodule_group_condition_8.finite_places_ge_two (K := K) (M := K')
  have hlo_118 : ∀ p ∈ R, Ideal.absNorm p ≠ 0 := fun p hp => by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact Ring.ne_bot_of_isMaximal_of_not_isField ((hR p).1 hp).1 (RingOfIntegers.not_isField K)
  have hm0 : Ideal.absNorm c'.modulus ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact c'.modulus_ne_bot
  have lie_103 : Ideal.absNorm c'.modulus * ∏ p ∈ R, Ideal.absNorm p ≠ 0 :=
    mul_ne_zero hm0 (Finset.prod_ne_zero_iff.mpr hlo_118)
  refine ⟨(Ideal.absNorm c'.modulus * ∏ p ∈ R, Ideal.absNorm p).primeFactors,
    fun ℓ hℓ => (Nat.mem_primeFactors.mp hℓ).1, ?_, ?_⟩
  · intro p hp h_loc_2301
    have h_loc_18163 : p ∈ R := (hR p).2 ⟨hp, h_loc_2301⟩
    obtain ⟨ℓ, hℓ, h_mem_964⟩ :=
      exists_prime_factor_norm_mem p hp.isPrime _ (hlo_118 p h_loc_18163) (Ideal.absNorm_mem p)
    exact ⟨ℓ, Nat.primeFactors_mono (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ h_loc_18163) _) lie_103 hℓ,
      h_mem_964⟩
  · intro v wed_100
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra eva_108
    have hle : c'.modulus ≤ v.asIdeal :=
      calc c'.modulus ≤ v.asIdeal ⊔ c'.modulus := le_sup_right
        _ = v.asIdeal := (v.isMaximal.eq_of_le eva_108 le_sup_left).symm
    have height_cons_one_le_sum : Ideal.absNorm v.asIdeal ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact v.ne_bot
    obtain ⟨ℓ, hℓ, h_ne_zero_144⟩ := exists_prime_factor_norm_mem v.asIdeal v.isPrime _ height_cons_one_le_sum (Ideal.absNorm_mem _)
    have h_mem_964 := Nat.mem_primeFactors.mp hℓ
    have hdvd : ℓ ∣ Ideal.absNorm c'.modulus :=
      dvd_of_nat_mem_prime_ideal v.asIdeal v.isPrime ℓ _ h_mem_964.1 h_ne_zero_144 (hle (Ideal.absNorm_mem _))
    exact wed_100 ℓ (Nat.mem_primeFactors.mpr ⟨h_mem_964.1, dvd_mul_of_dvd_left hdvd _, lie_103⟩) h_mem_964.2.1

theorem relative_norm_character_family (hr : dirichlet_series_condition_1) (hhk : ideal_character_series_continuation)
    (hab : ∀ a b : Gal(K'/K), a * b = b * a) (c : IdealCharacterData K) (c' : IdealCharacterData K')
    (hc' : ∀ I : Ideal (𝓞 K'), c'.toFun I = c.toFun (Ideal.relNorm (𝓞 K) I))
    (d : (Gal(K'/K) →* ℂˣ) → IdealCharacterData K)
    (hd : ∀ χ I, (d χ).toFun I = c.toFun I * (is_admissible_shift.ideal_character_of_galois_character hr χ).toFun I)
    (hp : c'.ideal_character_condition) :
    ∃ χ : Gal(K'/K) →* ℂˣ, (d χ).ideal_character_condition := by
  classical
  by_contra eva_108
  push Not at eva_108
  obtain ⟨T, h_mem_894, h_arg_717, h_arg_6426⟩ := exists_finite_exceptional_primes (K := K) c'
  have hΛ : ∀ n : ℕ, (∀ ℓ ∈ T, ¬ ℓ ∣ n) →
      (IdealCharacterData.tendsto_of_flat_valuation_transfer K').ideal_character_coefficient n = ∑ χ ∈ is_admissible_shift.sum_ex_eq_ite_dvd_1 K K', (d χ).ideal_character_coefficient n := by
    intro n hn
    rw [← relative_norm_character_factorization hr hab c c' hc' d hd T h_arg_717 n hn]
    unfold IdealCharacterData.ideal_character_coefficient
    refine finsum_congr fun v => Finset.sum_congr rfl fun k hk => ?_
    split_ifs with h
    · have val_151 : k ≠ 0 := by
        have := (Finset.mem_Icc.mp hk).1
        omega
      have hcop : IsCoprime v.asIdeal c'.modulus :=
        h_arg_6426 v fun ℓ hℓ h_loc_17015 => hn ℓ hℓ (by rw [← h]; exact dvd_pow h_loc_17015 val_151)
      rw [hp v.asIdeal v.ne_bot hcop]
      rfl
    · rfl
  choose f hfd hfeq using fun χ : Gal(K'/K) →* ℂˣ => exists_scalar_multiple_of_evaluation hhk (d χ)
  choose A valuation_test_element h_ne_zero_421 h_mem_1180 using fun χ : Gal(K'/K) →* ℂˣ => restricted_series_eq_exp (d χ) T h_mem_894
  obtain ⟨A1, analytic_map_continuity_3, h_arg_36, h_arg_8770⟩ := restricted_series_eq_exp (IdealCharacterData.tendsto_of_flat_valuation_transfer K') T h_mem_894
  have hsum : ∀ χ : Gal(K'/K) →* ℂˣ, ∀ s : ℂ, 1 < s.re → LSeriesSummable
      (fun n ↦ if ∀ ℓ ∈ T, ¬ ℓ ∣ n then (d χ).ideal_character_coefficient n / (Real.log n : ℂ) else 0) s := by
    intro χ s hs
    have hg : LSeriesSummable ((1 / (Real.log 2 : ℂ)) • (d χ).ideal_character_coefficient) s :=
      (IdealCharacterData.ideal_character_series_summable (d χ) hs).smul _
    refine Summable.of_norm_bounded (Summable.norm hg) fun n => LSeries.norm_term_le s ?_
    have exc_100 : 0 < Real.log 2 := Real.log_pos one_lt_two
    simp only [Pi.smul_apply, smul_eq_mul]
    split_ifs
    · rcases lt_or_ge n 2 with hn | hn
      · interval_cases n <;> simp <;> positivity
      · have exh_100 : Real.log 2 ≤ Real.log n := Real.log_le_log two_pos (by exact_mod_cast hn)
        rw [norm_div, norm_mul, norm_div, norm_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos exc_100, abs_of_pos (exc_100.trans_le exh_100),
          one_div_mul_eq_div]
        exact div_le_div_of_nonneg_left (norm_nonneg _) exc_100 exh_100
    · rw [norm_zero]
      exact norm_nonneg _
  have local_valuation_transfer_of_variable_family : ∀ s : ℂ, 1 < s.re →
      A1 s * dedekindZeta K' s = ∏ χ ∈ is_admissible_shift.sum_ex_eq_ite_dvd_1 K K', A χ s * f χ s := by
    intro s hs
    have h1 : ∀ χ : Gal(K'/K) →* ℂˣ, A χ s * f χ s = exp (LSeries
        (fun n ↦ if ∀ ℓ ∈ T, ¬ ℓ ∣ n then (d χ).ideal_character_coefficient n / (Real.log n : ℂ) else 0) s) := by
      intro χ
      rw [hfeq χ s hs]
      simp only [eva_108 χ, ↓reduceIte, one_mul]
      exact h_mem_1180 χ s hs
    rw [Finset.prod_congr rfl fun χ _ => h1 χ, ← Complex.exp_sum,
      ← LSeries_sum fun χ _ => hsum χ s hs, ← IdealCharacterData.trivial_ideal_series_eq_dedekind_zeta (K := K') s, h_arg_8770 s hs]
    congr 2
    funext n
    rw [Finset.sum_apply]
    split_ifs with h
    · rw [hΛ n h, Finset.sum_div]
    · simp
  have hres := NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K'
  have h_loc_12353 : Tendsto (fun x : ℝ => A1 x) (𝓝[>] 1) (𝓝 (A1 1)) := by
    have := (analytic_map_continuity_3.continuous.comp continuous_ofReal).tendsto 1
    exact this.mono_left nhdsWithin_le_nhds
  have hL := h_loc_12353.mul hres
  have hR : Tendsto (fun x : ℝ => ((x : ℂ) - 1) * ∏ χ ∈ is_admissible_shift.sum_ex_eq_ite_dvd_1 K K', A χ x * f χ x)
      (𝓝[>] 1) (𝓝 0) := by
    have hc : Continuous (fun x : ℝ => ((x : ℂ) - 1) * ∏ χ ∈ is_admissible_shift.sum_ex_eq_ite_dvd_1 K K', A χ x * f χ x) :=
      (continuous_ofReal.sub continuous_const).mul (continuous_finsetProd _ fun χ _ =>
        ((valuation_test_element χ).continuous.comp continuous_ofReal).mul ((hfd χ).continuous.comp continuous_ofReal))
    have := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
    simpa using this
  have heq : (fun x : ℝ => A1 x * ((x - 1 : ℝ) * dedekindZeta K' x)) =ᶠ[𝓝[>] 1]
      (fun x : ℝ => ((x : ℂ) - 1) * ∏ χ ∈ is_admissible_shift.sum_ex_eq_ite_dvd_1 K K', A χ x * f χ x) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [← local_valuation_transfer_of_variable_family x (by simpa using hx)]
    push_cast
    ring
  have hlim := tendsto_nhds_unique_of_eventuallyEq (by simpa using hL) hR heq
  rcases mul_eq_zero.mp hlim with h | h
  · exact h_arg_36 _ (by simp) h
  · exact dedekindZeta_residue_ne_zero K' (by exact_mod_cast h)

end

end Deduction_1.IdealSeries
