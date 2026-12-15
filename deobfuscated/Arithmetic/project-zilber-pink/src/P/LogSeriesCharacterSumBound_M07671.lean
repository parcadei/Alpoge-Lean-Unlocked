import Mathlib
import P.CubicSplittingHeightData_M33870
import P.SumCharacterCoeffEqPrimePowerSum_M90366
import P.DistinguishedFinitePlaces_M35599
import P.SummableAbsNormNegRpow_M23285
import P.IdealCharacterSeriesSummable_M64436
import P.ExistsRightInverseOfIndependentRows_M62525
import P.CardGaloisIndexType_M27301

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace valuation_matches_extension

open NumberField NumberField.InfinitePlace Filter Topology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}

private lemma lseries_summable_coeff_div_log {L : Type} [Field L] [NumberField L]
    (c : IdealCharacterData L) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ c.ideal_character_coefficient n / (Real.log n : ℂ)) s := by
  have h := IdealCharacterData.ideal_character_series_summable c hs
  unfold LSeriesSummable at *
  have hlo_200 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine Summable.of_norm_bounded
    (g := fun n ↦ ‖LSeries.term c.ideal_character_coefficient s n‖ / Real.log 2)
    ((summable_norm_iff.mpr h).div_const _) ?_
  intro n
  rcases n with _ | _ | n
  · simp [LSeries.term_def]
  · simp [LSeries.term_def]
    positivity
  · have hn : (2:ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by push_cast; linarith
    have hl : Real.log 2 ≤ Real.log ((n + 2 : ℕ) : ℝ) := Real.log_le_log (by norm_num) hn
    rw [LSeries.term_def, LSeries.term_def, if_neg (by omega), if_neg (by omega), div_right_comm,
      norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hlo_200 hl)]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hlo_200 hl

open scoped Classical in
private lemma prime_ideal_count_le_character_sum (hm : m ≠ ⊥) [Finite (galois_index_type K M m)]
    [Fintype (galois_index_type K M m →* ℂˣ)] (n : ℕ) :
    (Nat.card (galois_index_type K M m) : ℝ) *
        ({v ∈ distinguished_prime_ideals K M m | Ideal.absNorm v.asIdeal = n}.ncard : ℝ) ≤
      (∑ χ : galois_index_type K M m →* ℂˣ, (ideal_character_of_galois_character_1 hm χ).ideal_character_coefficient n / (Real.log n : ℂ)).re := by
  set h : ℝ := (Nat.card (galois_index_type K M m) : ℝ) with hh
  have h0 : 0 ≤ h := Nat.cast_nonneg _
  rw [← Finset.sum_div, ← finsum_eq_sum_of_fintype, sum_character_coeff_eq_prime_power_sum hm n]
  set G : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℝ := fun v ↦
    ∑ k ∈ Finset.Icc 1 n, if Ideal.absNorm v.asIdeal ^ k = n ∧ IsCoprime v.asIdeal m ∧
        ideal_congruent K M m (v.asIdeal ^ k) ⊤ then h * Real.log (Ideal.absNorm v.asIdeal) else 0
    with h_loc_7129
  have hG : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      (∑ k ∈ Finset.Icc 1 n, if Ideal.absNorm v.asIdeal ^ k = n ∧ IsCoprime v.asIdeal m ∧
        ideal_congruent K M m (v.asIdeal ^ k) ⊤ then
          (Nat.card (galois_index_type K M m) : ℂ) * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0) =
        ((G v : ℝ) : ℂ) := by
    intro v
    simp only [h_loc_7129, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp [hh]
  rw [finsum_congr hG]
  have h_le_2722 : ∀ v, 0 ≤ G v := fun v ↦ Finset.sum_nonneg fun k _ ↦ by
    split_ifs
    · exact mul_nonneg h0 (Real.log_natCast_nonneg _)
    · exact le_rfl
  have h_ne_zero_207 : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), Ideal.absNorm v.asIdeal ≠ 0 :=
    fun v ↦ by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have hne1 : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), Ideal.absNorm v.asIdeal ≠ 1 :=
    fun v ↦ by rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
  rcases lt_or_ge n 2 with hn | hn
  · have h_loc_4613 : {v ∈ distinguished_prime_ideals K M m | Ideal.absNorm v.asIdeal = n} = ∅ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ wed_100
      have := h_ne_zero_207 v
      have := hne1 v
      omega
    have exh_100 : Real.log (n : ℝ) = 0 := by
      interval_cases n <;> simp
    rw [h_loc_4613, Set.ncard_empty, exh_100]
    simp
  have hfin : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) |
      Ideal.absNorm v.asIdeal ≤ n}.Finite :=
    (Ideal.finite_setOfPred_absNorm_le n).preimage fun a _ b _ hab ↦
      IsDedekindDomain.HeightOneSpectrum.ext hab
  set T := hfin.toFinset with hT
  have hsupp : Function.support (fun v ↦ ((G v : ℝ) : ℂ)) ⊆ (T : Set _) := by
    intro v wed_100
    rw [Function.mem_support] at wed_100
    rw [hT, Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    by_contra h_loc_21870
    apply wed_100
    rw [Complex.ofReal_eq_zero]
    refine Finset.sum_eq_zero fun k hk ↦ if_neg ?_
    rintro ⟨h1, -⟩
    apply h_loc_21870
    rw [← h1]
    exact Nat.le_self_pow (by rw [Finset.mem_Icc] at hk; omega) _
  have h_lt_110 : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  rw [finsum_eq_sum_of_support_subset _ hsupp, ← Complex.ofReal_sum, ← Complex.ofReal_div,
    Complex.ofReal_re, le_div_iff₀ h_lt_110]
  set P := T.filter (fun v ↦ v ∈ distinguished_prime_ideals K M m ∧ Ideal.absNorm v.asIdeal = n) with hP
  have h_mem_340 : {v ∈ distinguished_prime_ideals K M m | Ideal.absNorm v.asIdeal = n} = (P : Set _) := by
    ext v
    simp only [hP, hT, Set.mem_ofPred_eq, Finset.coe_filter, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2.le, h1, h2⟩
    · rintro ⟨-, h1, h2⟩
      exact ⟨h1, h2⟩
  rw [h_mem_340, Set.ncard_coe_finset]
  calc h * (P.card : ℝ) * Real.log n = ∑ _v ∈ P, h * Real.log n := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ v ∈ P, G v := by
        refine Finset.sum_le_sum fun v wed_100 ↦ ?_
        rw [hP, Finset.mem_filter] at wed_100
        obtain ⟨-, ⟨hv1, polynomial_span_condition_holds⟩, h_le_6051⟩ := wed_100
        have hk : (1 : ℕ) ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
        refine le_trans ?_ (Finset.single_le_sum (f := fun k ↦ if Ideal.absNorm v.asIdeal ^ k = n ∧
          IsCoprime v.asIdeal m ∧ ideal_congruent K M m (v.asIdeal ^ k) ⊤ then
            h * Real.log (Ideal.absNorm v.asIdeal) else 0) (fun k _ ↦ ?_) hk)
        · simp only [pow_one]
          rw [if_pos ⟨h_le_6051, hv1, polynomial_span_condition_holds⟩, h_le_6051]
        · split_ifs
          · exact mul_nonneg h0 (Real.log_natCast_nonneg _)
          · exact le_rfl
    _ ≤ ∑ v ∈ T, G v :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun v _ _ ↦ h_le_2722 v

theorem log_series_character_sum_bound (hm : m ≠ ⊥) [Finite (galois_index_type K M m)] (s : ℝ) (hs : 1 < s) :
    (Nat.card (galois_index_type K M m) : ℝ) * (distinguished_prime_ideals K M m).primeIdealZetaSum s ≤
      ∑ᶠ χ : galois_index_type K M m →* ℂˣ, Real.log ‖(ideal_character_of_galois_character_1 hm χ).ideal_character_series_1 s‖ := by
  have := galois_index_is_cancel_mul K M m
  have : Finite (galois_index_type K M m →* ℂˣ) := finite_unramified_algebra_homs
  let := Fintype.ofFinite (galois_index_type K M m →* ℂˣ)
  have hs' : 1 < (s : ℂ).re := by simpa using hs
  have exh_100 : ∀ χ : galois_index_type K M m →* ℂˣ, Real.log ‖(ideal_character_of_galois_character_1 hm χ).ideal_character_series_1 s‖ =
      (LSeries (fun n ↦ (ideal_character_of_galois_character_1 hm χ).ideal_character_coefficient n / (Real.log n : ℂ)) s).re := by
    intro χ
    rw [IdealCharacterData.character_series_eq_exp _ hs', Complex.norm_exp, Real.log_exp]
  have h_mem_2524 : ∀ χ ∈ (Finset.univ : Finset (galois_index_type K M m →* ℂˣ)),
      LSeriesSummable (fun n ↦ (ideal_character_of_galois_character_1 hm χ).ideal_character_coefficient n / (Real.log n : ℂ)) s :=
    fun χ _ ↦ lseries_summable_coeff_div_log _ hs'
  rw [finsum_congr exh_100, finsum_eq_sum_of_fintype, ← Complex.re_sum, ← LSeries_sum h_mem_2524]
  have hsum := LSeriesSummable.sum h_mem_2524
  unfold LSeries
  rw [Complex.re_tsum hsum, ← (prime_ideal_zeta_sum_by_norm (distinguished_prime_ideals K M m) hs).tsum_eq,
    ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun n ↦ ?_)
    ((prime_ideal_zeta_sum_by_norm (distinguished_prime_ideals K M m) hs).summable.mul_left _)
    (Complex.reCLM.summable hsum)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LSeries.term_def, Real.zero_rpow (by linarith : -s ≠ 0)]
  · have hc : ((n : ℂ) ^ (s : ℂ)) = (((n : ℝ) ^ s : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (Nat.cast_nonneg n)]
      norm_cast
    rw [LSeries.term_def, if_neg hn.ne', hc, Complex.div_ofReal_re, Finset.sum_apply,
      Real.rpow_neg (Nat.cast_nonneg _), ← mul_assoc, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (prime_ideal_count_le_character_sum hm n) (by positivity)

end valuation_matches_extension

end two_operator_vanishing_principle

end Deduction_1
