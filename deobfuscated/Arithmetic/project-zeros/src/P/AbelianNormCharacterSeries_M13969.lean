import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusPrimeSet_M20871
import P.CharacterExtensionCondition_M60344
import P.NumberFieldDifferentialConditionMono_M91847
import P.ExistsScalarMultipleOfEvaluation_M48102
import P.TwoLeAbsNormMaximalIdeal_M03360
import P.ExistsBoundedMatrixMultiplication_M43566
import P.RelativeNormCharacterFactorization_M82430
import P.AbelianIdealCharacterComparison_M28445
import P.SumExEqIteDvd_M71685
import P.IdealCharacterOfGaloisApply_M67685
import P.FinitePlacesGeTwo_M92301
import P.IdealCharacterSeriesSummable_M64436

namespace Deduction_1.IdealSeries

open NumberField NumberField.InfinitePlace Complex

noncomputable section

private def restricted_ideal_character_coefficient {F : Type} [Field F] [NumberField F] (c : IdealCharacterData F) (T : Finset ℕ)
    (n : ℕ) : ℂ :=
  if ∀ ℓ ∈ T, ¬ ℓ ∣ n then c.ideal_character_coefficient n / (Real.log n : ℂ) else 0

private lemma norm_div_log_nat_le (x : ℂ) (n : ℕ) :
    ‖x / (Real.log n : ℂ)‖ ≤ (Real.log 2)⁻¹ * ‖x‖ := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n <;> simp <;> positivity
  · have exh_100 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (h2.trans_le exh_100),
      inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (norm_nonneg x) h2 exh_100

private lemma l_series_summable_of_norm_le {f g : ℕ → ℂ} {s : ℂ} (hg : LSeriesSummable g s) (C : ℝ)
    (h : ∀ n, ‖f n‖ ≤ C * ‖g n‖) : LSeriesSummable f s := by
  unfold LSeriesSummable at *
  refine Summable.of_norm_bounded (hg.norm.mul_left C) fun n => ?_
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
  split_ifs
  · simp
  · rw [← mul_div_assoc]
    gcongr
    exact h n

private lemma l_series_summable_finset_coefficients {F : Type} [Field F] [NumberField F] (c : IdealCharacterData F)
    (T : Finset ℕ) {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (restricted_ideal_character_coefficient c T) s := by
  refine l_series_summable_of_norm_le (c.ideal_character_series_summable hs) (Real.log 2)⁻¹ fun n => ?_
  unfold restricted_ideal_character_coefficient
  split_ifs
  · exact norm_div_log_nat_le _ _
  · have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    simp only [norm_zero]
    positivity

private lemma exists_prime_factor_norm_mem {F : Type} [Field F] [NumberField F] (p : Ideal (𝓞 F))
    (hp : p.IsMaximal) : ∃ ℓ ∈ (Ideal.absNorm p).primeFactors, (ℓ : 𝓞 F) ∈ p := by
  have eva_108 : Ideal.absNorm p ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact Ideal.IsMaximal.ne_bot_of_isIntegral_int p
  have hmem : ((Ideal.absNorm p : ℕ) : 𝓞 F) ∈ p := Ideal.absNorm_mem p
  have hprime : p.IsPrime := hp.isPrime
  rw [← Nat.prod_factorization_pow_eq_self eva_108, Finsupp.prod, Nat.cast_prod] at hmem
  obtain ⟨ℓ, hℓ, h_loc_11548⟩ := Ideal.IsPrime.prod_mem_iff.mp hmem
  refine ⟨ℓ, by simpa using hℓ, ?_⟩
  rw [Nat.cast_pow] at h_loc_11548
  exact hprime.mem_of_pow_mem _ h_loc_11548

variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
  [IsGalois K K']

theorem abelian_norm_character_series (hr : dirichlet_series_condition_1) (hhk : ideal_character_series_continuation)
    (hab : ∀ a b : Gal(K'/K), a * b = b * a) (c : IdealCharacterData K) (c' : IdealCharacterData K')
    (hc' : ∀ I : Ideal (𝓞 K'), c'.toFun I = c.toFun (Ideal.relNorm (𝓞 K) I))
    {M : Type} [Field M] [NumberField M] (h : character_extension_condition c' M) : character_extension_condition c M := by
  classical
  choose d h_arg_5094 hd using fun χ : Gal(K'/K) →* ℂˣ => exists_bounded_matrix_multiplication c (is_admissible_shift.ideal_character_of_galois_character hr χ)
  obtain ⟨R, hR⟩ := two_operator_vanishing_principle.submodule_group_condition_8.finite_places_ge_two (K := K) (M := K')
  let T : Finset ℕ := R.biUnion fun p => (Ideal.absNorm p).primeFactors
  have h_mem_894 : ∀ ℓ ∈ T, ℓ.Prime := by
    intro ℓ hℓ
    obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp hℓ
    exact Nat.prime_of_mem_primeFactors hp
  have hT : ∀ p : Ideal (𝓞 K), p.IsMaximal → two_operator_vanishing_principle.ideal_galois_condition K K' p →
      ∃ ℓ ∈ T, (ℓ : 𝓞 K) ∈ p := by
    intro p hp h_loc_2301
    obtain ⟨ℓ, hℓ, hmem⟩ := exists_prime_factor_norm_mem p hp
    exact ⟨ℓ, Finset.mem_biUnion.mpr ⟨p, (hR p).2 ⟨hp, h_loc_2301⟩, hℓ⟩, hmem⟩
  obtain ⟨A', h_arg_5353, h_ne_zero_385, h_arg_3861⟩ := restricted_series_eq_exp c' T h_mem_894
  choose A valuation_test_element h_ne_zero_861 h_loc_4851 using fun χ : Gal(K'/K) →* ℂˣ => restricted_series_eq_exp (d χ) T h_mem_894
  obtain ⟨f', -, h_arg_3869⟩ := exists_scalar_multiple_of_evaluation hhk c'
  choose F h_diff_80 h_monic_44 using fun χ : Gal(K'/K) →* ℂˣ => exists_scalar_multiple_of_evaluation hhk (d χ)
  obtain ⟨f, E, g, -, h_le_3797, hgd, hfe, h_loc_1940, hfg⟩ := h
  have hsum : restricted_ideal_character_coefficient c' T = ∑ χ ∈ is_admissible_shift.sum_ex_eq_ite_dvd_1 K K', restricted_ideal_character_coefficient (d χ) T := by
    funext n
    rw [Finset.sum_apply]
    unfold restricted_ideal_character_coefficient
    by_cases hn : ∀ ℓ ∈ T, ¬ ℓ ∣ n
    · rw [if_pos hn, relative_norm_character_factorization hr hab c c' hc' d hd T hT n hn, Finset.sum_div]
      exact Finset.sum_congr rfl fun χ _ => (if_pos hn).symm
    · rw [if_neg hn]
      exact (Finset.sum_eq_zero fun χ _ => if_neg hn).symm
  have hcard := abelian_ideal_character_comparison hr hhk hab c c' hc' d hd
  have hlo_102 : ∀ s : ℂ, 1 < s.re →
      A' s * f' s = ∏ χ ∈ is_admissible_shift.sum_ex_eq_ite_dvd_1 K K', (A χ s * F χ s) := by
    intro s hs
    have h1 : ∀ χ ∈ is_admissible_shift.sum_ex_eq_ite_dvd_1 K K', A χ s * F χ s =
        (if (d χ).ideal_character_condition then s - 1 else 1) * exp (LSeries (restricted_ideal_character_coefficient (d χ) T) s) := by
      intro χ _
      have e : A χ s * (d χ).ideal_character_series_1 s = exp (LSeries (restricted_ideal_character_coefficient (d χ) T) s) := h_loc_4851 χ s hs
      rw [h_monic_44 χ s hs, ← e]
      ring
    have e' : A' s * c'.ideal_character_series_1 s = exp (LSeries (restricted_ideal_character_coefficient c' T) s) := h_arg_3861 s hs
    have hL : ∑ χ ∈ is_admissible_shift.sum_ex_eq_ite_dvd_1 K K', LSeries (restricted_ideal_character_coefficient (d χ) T) s =
        LSeries (restricted_ideal_character_coefficient c' T) s := by
      rw [hsum]
      exact (LSeries_sum fun χ _ => l_series_summable_finset_coefficients (d χ) T hs).symm
    rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, ← Complex.exp_sum, hL, ← e',
      h_arg_3869 s hs, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, hcard]
    split_ifs <;> ring
  have h_loc_6630 : (1 : Gal(K'/K) →* ℂˣ) ∈ is_admissible_shift.sum_ex_eq_ite_dvd_1 K K' := by simp [is_admissible_shift.sum_ex_eq_ite_dvd_1]
  have h_loc_19329 : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ (⊤ : Ideal (𝓞 K)) ≤ p →
      c.toFun p = (d 1).toFun p := by
    intro p hp _
    have wed_100 := is_admissible_shift.ideal_character_of_galois_apply (K := K) (L := K') hr
      ⟨p, hp.isPrime, Ideal.IsMaximal.ne_bot_of_isIntegral_int p⟩
    rw [hd 1 p, show (is_admissible_shift.ideal_character_of_galois_character hr (1 : Gal(K'/K) →* ℂˣ)).toFun p = 1 from wed_100, mul_one]
  refine number_field_differential_condition_mono hhk ⊤ top_ne_bot h_loc_19329 ?_
  refine ⟨F 1, fun s => A' s * E s,
    fun s => (∏ χ ∈ is_admissible_shift.sum_ex_eq_ite_dvd_1 K K', A χ s) * (∏ χ ∈ (is_admissible_shift.sum_ex_eq_ite_dvd_1 K K').erase 1, F χ s) * g s,
    h_diff_80 1, h_arg_5353.mul h_le_3797, ?_, h_monic_44 1, fun s hs => mul_ne_zero (h_ne_zero_385 s hs) (h_loc_1940 s hs), ?_⟩
  · have h_loc_6093 : Differentiable ℂ (∏ χ ∈ is_admissible_shift.sum_ex_eq_ite_dvd_1 K K', A χ) :=
      Differentiable.finsetProd fun χ _ => valuation_test_element χ
    have h_loc_22416 : Differentiable ℂ (∏ χ ∈ (is_admissible_shift.sum_ex_eq_ite_dvd_1 K K').erase 1, F χ) :=
      Differentiable.finsetProd fun χ _ => h_diff_80 χ
    rw [Finset.prod_fn] at h_loc_6093 h_loc_22416
    exact (h_loc_6093.mul h_loc_22416).mul hgd
  · intro s hs
    have hff : f' s = f s := by rw [h_arg_3869 s hs, hfe s hs]
    have height_bound_prod := hlo_102 s hs
    rw [Finset.prod_mul_distrib, ← Finset.mul_prod_erase _ (fun χ => F χ s) h_loc_6630, hff] at height_bound_prod
    calc F 1 s * ((∏ χ ∈ is_admissible_shift.sum_ex_eq_ite_dvd_1 K K', A χ s) *
          (∏ χ ∈ (is_admissible_shift.sum_ex_eq_ite_dvd_1 K K').erase 1, F χ s) * g s)
        = ((∏ χ ∈ is_admissible_shift.sum_ex_eq_ite_dvd_1 K K', A χ s) *
          (F 1 s * ∏ χ ∈ (is_admissible_shift.sum_ex_eq_ite_dvd_1 K K').erase 1, F χ s)) * g s := by ring
      _ = A' s * f s * g s := by rw [height_bound_prod]
      _ = A' s * E s * ((s - 1) * dedekindZeta M s) := by rw [mul_assoc, hfg s hs]; ring

end

end Deduction_1.IdealSeries
