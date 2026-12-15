import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusPrimeSet_M20871
import P.CharacterExtensionCondition_M60344
import P.TwoLeAbsNormMaximalIdeal_M03360
import P.ExistsScalarMultipleOfEvaluation_M48102
import P.IdealCharacterConditionCongr_M92337

namespace Deduction_1.IdealSeries

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem number_field_differential_condition_mono (hhk : ideal_character_series_continuation) {c d : IdealCharacterData K} (a : Ideal (𝓞 K))
    (ha : a ≠ ⊥) (h : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ a ≤ p → c.toFun p = d.toFun p)
    {M : Type} [Field M] [NumberField M] (hd : character_extension_condition d M) : character_extension_condition c M := by
  obtain ⟨f, E, g, hf, hE, hg, hfeq, h_ne_zero_894, local_valuation_transfer_of_variable_family⟩ := hd
  set T : Finset ℕ := (Ideal.absNorm a).primeFactors with h_arg_14208
  have hT : ∀ ℓ ∈ T, ℓ.Prime := fun ℓ hℓ => Nat.prime_of_mem_primeFactors hℓ
  have h_loc_24857 : Ideal.absNorm a ≠ 0 := fun h0 => ha (Ideal.absNorm_eq_zero_iff.mp h0)
  have hvm : ∀ n : ℕ, (∀ ℓ ∈ T, ¬ ℓ ∣ n) → c.ideal_character_coefficient n = d.ideal_character_coefficient n := by
    intro n hn
    unfold IdealCharacterData.ideal_character_coefficient
    refine finsum_congr (fun v => Finset.sum_congr rfl (fun k hk => ?_))
    split_ifs with h_loc_4643
    · have val_151 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hnot : ¬ a ≤ v.asIdeal := by
        intro hle
        have hdvd : Ideal.absNorm v.asIdeal ∣ Ideal.absNorm a := Ideal.absNorm_dvd_absNorm_of_le hle
        have hne1 : Ideal.absNorm v.asIdeal ≠ 1 := by
          intro h1
          exact v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h1)
        obtain ⟨p, hp, h_loc_17970⟩ := Nat.exists_prime_and_dvd hne1
        have hpT : p ∈ T := Nat.mem_primeFactors.mpr ⟨hp, h_loc_17970.trans hdvd, h_loc_24857⟩
        apply hn p hpT
        rw [← h_loc_4643]
        exact h_loc_17970.trans (dvd_pow_self _ (by omega))
      rw [h v.asIdeal v.isMaximal hnot]
    · rfl
  obtain ⟨MultiplicativeBifiltration, h_loc_13737, h_arg_1773, h_arg_10083⟩ := Deduction_1.IdealSeries.restricted_series_eq_exp c T hT
  obtain ⟨period_map_absolute_value_bound, valuation_test_element, h_arg_4741, h_arg_658⟩ := Deduction_1.IdealSeries.restricted_series_eq_exp d T hT
  have hS : (fun n : ℕ ↦ if ∀ ℓ ∈ T, ¬ ℓ ∣ n then c.ideal_character_coefficient n / (Real.log n : ℂ) else 0) =
      (fun n : ℕ ↦ if ∀ ℓ ∈ T, ¬ ℓ ∣ n then d.ideal_character_coefficient n / (Real.log n : ℂ) else 0) := by
    funext n
    split_ifs with hn
    · rw [hvm n hn]
    · rfl
  have h_loc_18930 : ∀ s : ℂ, 1 < s.re → MultiplicativeBifiltration s * c.ideal_character_series_1 s = period_map_absolute_value_bound s * d.ideal_character_series_1 s := by
    intro s hs
    rw [h_arg_10083 s hs, h_arg_658 s hs, hS]
  have hP : c.ideal_character_condition ↔ d.ideal_character_condition := Deduction_1.IdealSeries.ideal_character_condition_congr hhk a ha h
  obtain ⟨trace_mul_nilpotent_eq_zero, hfc, h_arg_7932⟩ := Deduction_1.IdealSeries.exists_scalar_multiple_of_evaluation hhk c
  classical
  refine ⟨trace_mul_nilpotent_eq_zero, fun s ↦ period_map_absolute_value_bound s * E s, fun s ↦ MultiplicativeBifiltration s * g s, hfc, valuation_test_element.mul hE, h_loc_13737.mul hg, h_arg_7932, ?_, ?_⟩
  · intro s hs
    exact mul_ne_zero (h_arg_4741 s hs) (h_ne_zero_894 s hs)
  · intro s hs
    have hpr : (if c.ideal_character_condition then s - 1 else 1) = (if d.ideal_character_condition then s - 1 else 1) := by
      by_cases hc : c.ideal_character_condition
      · simp [hc, hP.mp hc]
      · simp [hc, mt hP.mpr hc]
    have h1 := local_valuation_transfer_of_variable_family s hs
    have h2 := h_loc_18930 s hs
    have h3 := h_arg_7932 s hs
    have h4 := hfeq s hs
    calc trace_mul_nilpotent_eq_zero s * (MultiplicativeBifiltration s * g s) = (if c.ideal_character_condition then s - 1 else 1) * (MultiplicativeBifiltration s * c.ideal_character_series_1 s) * g s := by
          rw [h3]; ring
      _ = (if d.ideal_character_condition then s - 1 else 1) * (period_map_absolute_value_bound s * d.ideal_character_series_1 s) * g s := by rw [hpr, h2]
      _ = period_map_absolute_value_bound s * (f s * g s) := by rw [h4]; ring
      _ = period_map_absolute_value_bound s * E s * ((s - 1) * dedekindZeta M s) := by rw [h1]; ring

end

end Deduction_1.IdealSeries
