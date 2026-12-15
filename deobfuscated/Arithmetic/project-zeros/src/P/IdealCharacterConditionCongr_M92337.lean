import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusPrimeSet_M20871
import P.TendstoOfFlatValuationTransfer_M58045
import P.CardCoordinateExtension_M64010
import P.TwoLeAbsNormMaximalIdeal_M03360
import P.ExistsScalarMultipleOfEvaluation_M48102

namespace Deduction_1.IdealSeries

open NumberField NumberField.InfinitePlace Complex Filter Topology

noncomputable section

variable {K : Type} [Field K] [NumberField K]

private theorem ideal_character_condition_congr_1 (hhk : ideal_character_series_continuation) (c d : IdealCharacterData K) (a : Ideal (𝓞 K))
    (ha : a ≠ ⊥) (h : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ a ≤ p → c.toFun p = d.toFun p)
    (hc : c.ideal_character_condition) : d.ideal_character_condition := by
  classical
  by_contra hd
  set T : Finset ℕ := (Ideal.absNorm (a * c.modulus)).primeFactors with h_arg_14208
  have hT : ∀ ℓ ∈ T, ℓ.Prime := fun ℓ hℓ => Nat.prime_of_mem_primeFactors hℓ
  have lie_103 : Ideal.absNorm (a * c.modulus) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact mul_ne_zero ha c.modulus_ne_bot
  have com_102 : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      (∀ ℓ ∈ T, ¬ ℓ ∣ Ideal.absNorm v.asIdeal) → d.toFun v.asIdeal = 1 := by
    intro v wed_100
    have hmax : v.asIdeal.IsMaximal := v.isMaximal
    have hnle : ¬ a * c.modulus ≤ v.asIdeal := by
      intro hle
      have hdvd := Ideal.absNorm_dvd_absNorm_of_le hle
      have hne1 : Ideal.absNorm v.asIdeal ≠ 1 := by
        rw [Ne, Ideal.absNorm_eq_one_iff]
        exact v.isPrime.ne_top
      have hmem : (Ideal.absNorm v.asIdeal).minFac ∈ T :=
        Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hne1, (Nat.minFac_dvd _).trans hdvd, lie_103⟩
      exact wed_100 _ hmem (Nat.minFac_dvd _)
    have hna : ¬ a ≤ v.asIdeal := fun hle => hnle (Ideal.mul_le_left.trans hle)
    have hnm : ¬ c.modulus ≤ v.asIdeal := fun hle => hnle (Ideal.mul_le_right.trans hle)
    have hcop : IsCoprime v.asIdeal c.modulus :=
      Ideal.isCoprime_iff_sup_eq.mpr
        (hmax.out.2 _ (lt_of_le_of_ne le_sup_left fun e => hnm (le_sup_right.trans e.ge)))
    rw [← h v.asIdeal hmax hna]
    exact hc v.asIdeal v.ne_bot hcop
  have hvm : ∀ n : ℕ, (∀ ℓ ∈ T, ¬ ℓ ∣ n) → d.ideal_character_coefficient n = (IdealCharacterData.tendsto_of_flat_valuation_transfer K).ideal_character_coefficient n := by
    intro n hn
    unfold IdealCharacterData.ideal_character_coefficient
    refine finsum_congr fun v => Finset.sum_congr rfl fun k hk => ?_
    by_cases h_loc_4643 : Ideal.absNorm v.asIdeal ^ k = n
    · have val_151 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have wed_100 : ∀ ℓ ∈ T, ¬ ℓ ∣ Ideal.absNorm v.asIdeal := fun ℓ hℓ hdvd =>
        hn ℓ hℓ (by rw [← h_loc_4643]; exact dvd_pow hdvd (by omega))
      rw [if_pos h_loc_4643, if_pos h_loc_4643, com_102 v wed_100]
      rfl
    · rw [if_neg h_loc_4643, if_neg h_loc_4643]
  obtain ⟨period_map_absolute_value_bound, hAdd, -, valuation_test_element⟩ := restricted_series_eq_exp d T hT
  obtain ⟨A1, analytic_map_continuity_3, h_arg_6513, hA1⟩ := restricted_series_eq_exp (IdealCharacterData.tendsto_of_flat_valuation_transfer K) T hT
  have h_loc_3728 : ∀ s : ℂ, 1 < s.re → period_map_absolute_value_bound s * d.ideal_character_series_1 s = A1 s * dedekindZeta K s := by
    intro s hs
    rw [valuation_test_element s hs, ← IdealCharacterData.trivial_ideal_series_eq_dedekind_zeta (K := K) s, hA1 s hs]
    congr 2
    funext n
    by_cases hn : ∀ ℓ ∈ T, ¬ ℓ ∣ n
    · rw [if_pos hn, if_pos hn, hvm n hn]
    · rw [if_neg hn, if_neg hn]
  obtain ⟨f, hfd, hf⟩ := exists_scalar_multiple_of_evaluation hhk d
  have hf' : ∀ s : ℂ, 1 < s.re → f s = d.ideal_character_series_1 s := fun s hs => by
    rw [hf s hs, if_neg hd, one_mul]
  have hcont : Continuous (fun x : ℝ => ((x : ℂ) - 1) * (period_map_absolute_value_bound x * f x)) :=
    (continuous_ofReal.sub continuous_const).mul
      ((hAdd.continuous.comp continuous_ofReal).mul (hfd.continuous.comp continuous_ofReal))
  have h0 : Tendsto (fun x : ℝ => ((x : ℂ) - 1) * (period_map_absolute_value_bound x * f x)) (𝓝[>] 1) (𝓝 0) := by
    convert (hcont.tendsto 1).mono_left nhdsWithin_le_nhds using 2
    simp
  have h_loc_11188 : Tendsto (fun x : ℝ => A1 x) (𝓝[>] 1) (𝓝 (A1 1)) := by
    convert ((analytic_map_continuity_3.continuous.comp continuous_ofReal).tendsto 1).mono_left nhdsWithin_le_nhds
      using 2 <;> simp [Function.comp_def]
  have h1 : Tendsto (fun x : ℝ => ((x : ℂ) - 1) * (period_map_absolute_value_bound x * f x)) (𝓝[>] 1)
      (𝓝 (A1 1 * (dedekindZeta_residue K : ℂ))) := by
    refine (h_loc_11188.mul (tendsto_sub_one_mul_dedekindZeta_nhdsGT K)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 1 < (x : ℂ).re := by simpa using hx
    rw [hf' x hx', h_loc_3728 x hx']
    ring
  have heq := tendsto_nhds_unique h0 h1
  exact mul_ne_zero (h_arg_6513 1 (by simp)) (ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K))
    heq.symm

theorem ideal_character_condition_congr (hhk : ideal_character_series_continuation) {c d : IdealCharacterData K} (a : Ideal (𝓞 K))
    (ha : a ≠ ⊥) (h : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ a ≤ p → c.toFun p = d.toFun p) :
    c.ideal_character_condition ↔ d.ideal_character_condition :=
  ⟨ideal_character_condition_congr_1 hhk c d a ha h,
    ideal_character_condition_congr_1 hhk d c a ha fun p hp hap => (h p hp hap).symm⟩

end

end Deduction_1.IdealSeries
