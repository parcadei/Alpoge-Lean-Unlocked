import Mathlib
import P.CubicSplittingHeightData_M33870
import P.LieStructureConstants_M62015
import P.DedekindNormBound_M61691
import P.NumberFieldConstantNonneg_M53053
import P.FixedFieldGaloisComm_M11268
import P.FinitePrimesNormLe_M84776
import P.AbsNormRestrictEqUnder_M89709
import P.ExistsPrimeOfUnramified_M01047
import P.CardNonprimeNormLe_M45155
import P.FiniteHeightOneOfAbsNormLe_M85065

namespace Deduction_1

open NumberField IsDedekindDomain is_admissible_shift

noncomputable section

private theorem finite_primes_norm_le (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (x : ℝ) :
    {v ∈ S | (Ideal.absNorm v.asIdeal : ℝ) ≤ x}.Finite := by
  apply (DedekindSeries.finite_height_one_of_abs_norm_le (K := F) ⌊x⌋₊).subset
  intro v wed_100
  exact Nat.le_floor wed_100.2

private theorem finite_primes_dvd_different_1 (F : Type) [Field F] [NumberField F] :
    {w : HeightOneSpectrum (𝓞 F) | w.asIdeal ∣ differentIdeal ℤ (𝓞 F)}.Finite :=
  Ideal.finite_factors (differentIdeal_ne_bot)

private theorem linear_bound_of_auxiliary_estimates {C T n z U A c vector_submodule_of_matrix differential_field_condition_11 LieStructureConstants : ℝ} (hC : 0 ≤ C) (hn : 0 < n) (hz : 0 < z)
    (hc : c * z = U * n) (habs : |A - LieStructureConstants / n| ≤ C * T / n) (hme_110 : U ≤ A)
    (hAU : A ≤ U + vector_submodule_of_matrix + differential_field_condition_11) (hB1 : n * vector_submodule_of_matrix ≤ 2 * T) (submodule_independence : n * differential_field_condition_11 ≤ 2 * T) :
    |c - 1 / z * LieStructureConstants| ≤ (C + 4) * (1 / z) * T := by
  have hc' : c = U * n / z := by rw [eq_div_iff hz.ne']; linarith
  have hsplit : c - 1 / z * LieStructureConstants = (n / z) * (U - LieStructureConstants / n) := by rw [hc']; field_simp
  have hdiff : |U - A| ≤ vector_submodule_of_matrix + differential_field_condition_11 := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  have hlo_102 : |U - LieStructureConstants / n| ≤ C * T / n + (vector_submodule_of_matrix + differential_field_condition_11) := by
    calc |U - LieStructureConstants / n| ≤ |U - A| + |A - LieStructureConstants / n| := abs_sub_le _ _ _
      _ ≤ (vector_submodule_of_matrix + differential_field_condition_11) + C * T / n := add_le_add hdiff habs
      _ = C * T / n + (vector_submodule_of_matrix + differential_field_condition_11) := by ring
  rw [hsplit, abs_mul, abs_of_nonneg (by positivity)]
  calc n / z * |U - LieStructureConstants / n| ≤ (n / z) * (C * T / n + (vector_submodule_of_matrix + differential_field_condition_11)) := by gcongr
    _ = (C * T + (n * vector_submodule_of_matrix + n * differential_field_condition_11)) / z := by field_simp
    _ ≤ (C * T + (2 * T + 2 * T)) / z := by gcongr
    _ = (C + 4) * (1 / z) * T := by field_simp; ring

private theorem linear_bound_of_log_estimate {n vector_submodule_of_matrix prime_power_coordinate_2 variable_degree_and_coeff_le N T : ℝ} (hB1 : vector_submodule_of_matrix ≤ prime_power_coordinate_2 * variable_degree_and_coeff_le) (hN : N = prime_power_coordinate_2 * n)
    (hn : 0 ≤ n) (hsx : 0 ≤ variable_degree_and_coeff_le) (h_le_7275 : 0 ≤ N) (polynomial_relation_iff : variable_degree_and_coeff_le * N * 0.69 ≤ T) :
    n * vector_submodule_of_matrix ≤ 2 * T := by
  have h1 : n * vector_submodule_of_matrix ≤ variable_degree_and_coeff_le * N := by rw [hN]; nlinarith
  have h2 : 0 ≤ variable_degree_and_coeff_le * N := mul_nonneg hsx h_le_7275
  nlinarith

private theorem linear_bound_of_nonnegative_factor {n differential_field_condition_11 lE ℓ variable_degree_and_coeff_le T eta_100 : ℝ} (submodule_independence : differential_field_condition_11 * eta_100 ≤ lE) (hdisc : n * lE ≤ ℓ)
    (hn : 0 ≤ n) (h_arg_277 : 0 ≤ differential_field_condition_11) (hlg : 0.69 < eta_100) (pol_110 : variable_degree_and_coeff_le * ℓ ≤ T) (hsx : 1 ≤ variable_degree_and_coeff_le)
    (hℓ : 0 ≤ ℓ) : n * differential_field_condition_11 ≤ 2 * T := by
  have h1 : n * differential_field_condition_11 * eta_100 ≤ ℓ := by nlinarith
  have h2 : n * differential_field_condition_11 * 0.69 ≤ ℓ := by nlinarith [mul_nonneg hn h_arg_277]
  nlinarith

theorem galois_bound_add_four {C : ℝ} (hC : 0 ≤ C) (h : dedekind_norm_bound_3 C) :
    frobenius_prime_count_error_bound (C + 4) := by
  intro K L _ _ _ _ _ _ σ x hx
  have hab := h (automorphism_fixed_field σ) L (fixed_field_galois_comm σ) (automorphism_over_fixed_field σ) x hx
  set E := automorphism_fixed_field σ with hE
  set n : ℕ := orderOf σ with hn
  set z : ℕ := Nat.card (Subgroup.centralizer ({σ} : Set Gal(L/K))) with hz
  set U : ℕ := (frobenius_prime_set σ x).ncard with hU
  set paired_coordinate_locus_1 : Set (HeightOneSpectrum (𝓞 E)) :=
    {w ∈ frobenius_prime_set_1 (automorphism_over_fixed_field σ) | (Ideal.absNorm w.asIdeal : ℝ) ≤ x} with hS2
  set h_loc_9684 : Set (HeightOneSpectrum (𝓞 E)) :=
    {w | (Ideal.absNorm w.asIdeal : ℝ) ≤ x ∧ ¬ (Ideal.absNorm w.asIdeal).Prime} with h_arg_2038
  set h_loc_10255 : Set (HeightOneSpectrum (𝓞 E)) :=
    {w | w.asIdeal ∣ differentIdeal ℤ (𝓞 E)} with h_arg_5080
  have hA : count_prime_ideals (frobenius_prime_set_1 (automorphism_over_fixed_field σ)) x = paired_coordinate_locus_1.ncard := rfl
  have h_ne_zero_462 : U * n = z * count_prime_ideals (frobenius_prime_set_1 σ) x := frobenius_count_mul_centralizer σ x
  have hnpos : 0 < n := orderOf_pos σ
  have hzpos : 0 < z := Nat.card_pos
  have h_finite_87 : paired_coordinate_locus_1.Finite := finite_primes_norm_le _ _ x
  have hme_110 : U ≤ paired_coordinate_locus_1.ncard := by
    rw [hU, ← (inj_on_restrict_fixed_field σ x).ncard_image]
    apply Set.ncard_le_ncard _ h_finite_87
    rintro _ ⟨Q, hQ, rfl⟩
    exact restrict_frobenius_prime_image σ x hQ
  have hAU : paired_coordinate_locus_1.ncard ≤ U + h_loc_9684.ncard + h_loc_10255.ncard := by
    have hsub : paired_coordinate_locus_1 ⊆ (restrict_height_one_prime E '' frobenius_prime_set σ x ∪ h_loc_9684) ∪ h_loc_10255 := by
      rintro w ⟨hw, hwx⟩
      by_cases hp : (Ideal.absNorm w.asIdeal).Prime
      · by_cases hd : w.asIdeal ∣ differentIdeal ℤ (𝓞 E)
        · exact Or.inr hd
        · obtain ⟨Q, hQ, h_mem_1677⟩ := exists_prime_of_unramified w hw hp hd
          exact Or.inl (Or.inl ⟨Q, ⟨hQ.1, hQ.2.1, hQ.2.2.trans hwx⟩, h_mem_1677⟩)
      · exact Or.inl (Or.inr ⟨hwx, hp⟩)
    have hfin : ((restrict_height_one_prime E '' frobenius_prime_set σ x ∪ h_loc_9684) ∪ h_loc_10255).Finite :=
      (((finite_bounded_primes_of_aut σ x).image _).union
        ((finite_primes_norm_le E Set.univ x).subset (fun w hw => ⟨trivial, hw.1⟩))).union
        (finite_primes_dvd_different_1 E)
    calc paired_coordinate_locus_1.ncard ≤ ((restrict_height_one_prime E '' frobenius_prime_set σ x ∪ h_loc_9684) ∪ h_loc_10255).ncard :=
          Set.ncard_le_ncard hsub hfin
      _ ≤ (restrict_height_one_prime E '' frobenius_prime_set σ x ∪ h_loc_9684).ncard + h_loc_10255.ncard := Set.ncard_union_le _ _
      _ ≤ (restrict_height_one_prime E '' frobenius_prime_set σ x).ncard + h_loc_9684.ncard + h_loc_10255.ncard := by
          gcongr; exact Set.ncard_union_le _ _
      _ ≤ U + h_loc_9684.ncard + h_loc_10255.ncard := by
          gcongr; exact Set.ncard_image_le (finite_bounded_primes_of_aut σ x)
  have hB1 : (h_loc_9684.ncard : ℝ) ≤ Module.finrank ℚ E * √x :=
    card_nonprime_norm_le E x (by linarith)
  have submodule_independence : (h_loc_10255.ncard : ℝ) * Real.log 2 ≤ number_field_constant E := card_different_primes_mul_log_le E
  have h_loc_23040 : group_element_weight σ = 1 / (z : ℝ) := group_weight_eq_inv_centralizer σ
  have h_loc_4647 : group_element_weight (automorphism_over_fixed_field σ) = 1 / (n : ℝ) := by
    rw [group_weight_of_commutative (fixed_field_galois_comm σ), card_galois_fixed_field_eq_order]
  have h_loc_4797 : (Module.finrank ℚ L : ℝ) = Module.finrank ℚ E * n := by
    rw [finrank_eq_fixed_mul_order σ]; push_cast; ring
  have hdisc : (n : ℝ) * number_field_constant E ≤ number_field_constant L := by
    have := finrank_mul_field_constant_le E L
    rwa [finrank_fixed_field_eq_order] at this
  have hℓ : 0 ≤ number_field_constant L := number_field_constant_nonneg L
  have h_loc_5194 : 0.69 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have h_loc_23286 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hsx : 1 ≤ √x := Real.one_le_sqrt.mpr (by linarith)
  have h_le_7275 : 0 ≤ (Module.finrank ℚ L : ℝ) := Nat.cast_nonneg _
  set T := √x * (number_field_constant L + Module.finrank ℚ L * Real.log x) with hT
  have pol_110 : √x * number_field_constant L ≤ T := by
    rw [hT]; nlinarith [Real.sqrt_nonneg x, mul_nonneg h_le_7275 (le_trans (Real.log_nonneg (by norm_num)) h_loc_23286)]
  have polynomial_relation_iff : √x * Module.finrank ℚ L * 0.69 ≤ T := by
    rw [hT]; nlinarith [Real.sqrt_nonneg x, mul_nonneg (Real.sqrt_nonneg x) h_le_7275]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have h_mem_1236 : (0 : ℝ) < z := by exact_mod_cast hzpos
  have habs : |(paired_coordinate_locus_1.ncard : ℝ) - LieStructureConstants x / n| ≤ C * T / n := by
    have e1 : group_element_weight (automorphism_over_fixed_field σ) * LieStructureConstants x = LieStructureConstants x / n := by rw [h_loc_4647]; ring
    have e2 : C * group_element_weight (automorphism_over_fixed_field σ) * √x *
        (number_field_constant L + Module.finrank ℚ L * Real.log x) = C * T / n := by rw [h_loc_4647, hT]; ring
    rw [← hA, ← e1, ← e2]; exact hab
  have h_loc_19191 : (U : ℝ) ≤ paired_coordinate_locus_1.ncard := by exact_mod_cast hme_110
  have h_loc_24592 : (paired_coordinate_locus_1.ncard : ℝ) ≤ U + h_loc_9684.ncard + h_loc_10255.ncard := by exact_mod_cast hAU
  have hcz : (count_prime_ideals (frobenius_prime_set_1 σ) x : ℝ) * z = U * n := by
    have : (U : ℝ) * n = z * count_prime_ideals (frobenius_prime_set_1 σ) x := by exact_mod_cast h_ne_zero_462
    linarith
  have h_loc_4223 : (n : ℝ) * h_loc_9684.ncard ≤ 2 * T := linear_bound_of_log_estimate hB1 h_loc_4797 hnR.le (Real.sqrt_nonneg x) h_le_7275 polynomial_relation_iff
  have h_loc_23114 : (n : ℝ) * h_loc_10255.ncard ≤ 2 * T :=
    linear_bound_of_nonnegative_factor submodule_independence hdisc hnR.le (Nat.cast_nonneg _) h_loc_5194 pol_110 hsx hℓ
  rw [h_loc_23040]
  have hgoal : (C + 4) * (1 / (z : ℝ)) * √x * (number_field_constant L + Module.finrank ℚ L * Real.log x) =
      (C + 4) * (1 / (z : ℝ)) * T := by rw [hT]; ring
  rw [hgoal]
  exact linear_bound_of_auxiliary_estimates hC hnR h_mem_1236 hcz habs h_loc_19191 h_loc_24592 h_loc_4223 h_loc_23114

theorem galois_bound_transfer {C : ℝ} (hC : 0 ≤ C) (h : discriminant_bound_1 C) :
    frobenius_prime_norm_bound C := by
  intro K L _ _ _ _ _ _ σ hn
  obtain ⟨w, hw, hp, hd, hle⟩ := h (automorphism_fixed_field σ) L (fixed_field_galois_comm σ) (automorphism_over_fixed_field σ) hn
  have hd' := not_dvd_different_of_norm_not_dvd_discr (L := L) w hd
  obtain ⟨Q, hQ, h_mem_1677⟩ := exists_prime_of_unramified w hw hp hd'
  have hnorm := abs_norm_restrict_eq_under hQ
  rw [h_mem_1677] at hnorm
  refine ⟨restrict_height_one_prime K Q, ⟨Q.asIdeal, Q.isMaximal, rfl, hQ.1, hQ.2.1⟩, ?_, ?_⟩
  · show (Ideal.absNorm (Q.asIdeal.under (𝓞 K))).Prime
    rw [← hnorm]; exact hp
  · show (Ideal.absNorm (Q.asIdeal.under (𝓞 K)) : ℝ) ≤ C * number_field_constant L ^ 2
    rw [← hnorm]; exact hle

end

end Deduction_1
