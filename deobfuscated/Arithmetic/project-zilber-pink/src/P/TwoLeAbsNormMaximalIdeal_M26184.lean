import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusPrimeSet_M20871
import P.TendstoOfFlatValuationTransfer_M58045
import P.FiniteHeightOneOfAbsNormLe_M85065
import P.TwoLeAbsNormMaximalIdeal_M13335

namespace Deduction_1

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace DedekindSeries

noncomputable def number_field_real_constant_3 (K : Type*) [Field K] [NumberField K] (n : ℕ) : ℝ :=
  ({v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal = n}.ncard : ℝ)

variable {K : Type} [Field K] [NumberField K]

private lemma two_le_abs_norm_maximal_ideal (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  obtain ⟨p, f, hp, hf, h⟩ := abs_norm_eq_prime_pow_1 v
  rw [h]
  exact hp.two_le.trans (Nat.le_self_pow hf.ne' p)

private noncomputable def local_prime_weight_1 (n : ℕ) (v : HeightOneSpectrum (𝓞 K)) : ℝ :=
  ∑ k ∈ Finset.Ioc 1 n,
    if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0

private lemma prime_ideal_weight_nonneg (n : ℕ) (v : HeightOneSpectrum (𝓞 K)) : 0 ≤ local_prime_weight_1 n v := by
  unfold local_prime_weight_1
  refine Finset.sum_nonneg fun k _ => ?_
  split_ifs
  · exact Real.log_natCast_nonneg _
  · exact le_rfl

private lemma prime_power_weight_split (n : ℕ) (hn : 1 ≤ n) (v : HeightOneSpectrum (𝓞 K)) :
    (∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0) =
      (if Ideal.absNorm v.asIdeal = n then Real.log n else 0) + local_prime_weight_1 n v := by
  rw [Finset.Icc_eq_cons_Ioc hn, Finset.sum_cons, pow_one]
  unfold local_prime_weight_1
  congr 1
  split_ifs with h
  · rw [h]
  · rfl

private lemma degree_bound_eq_sum_prime_weights (n : ℕ) :
    number_field_von_mangoldt K n = ∑ v ∈ (finite_height_one_of_abs_norm_le (K := K) n).toFinset,
      ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0 := by
  unfold number_field_von_mangoldt
  apply finsum_eq_sum_of_support_subset
  intro v wed_100
  rw [Function.mem_support] at wed_100
  obtain ⟨k, hk, eva_108⟩ := Finset.exists_ne_zero_of_sum_ne_zero wed_100
  rw [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
  split_ifs at eva_108 with h
  · rw [Finset.mem_Icc] at hk
    calc Ideal.absNorm v.asIdeal ≤ Ideal.absNorm v.asIdeal ^ k :=
          Nat.le_self_pow (by omega) _
      _ = n := h
  · exact absurd rfl eva_108

private lemma prime_count_eq_card_filter (n : ℕ) (B : ℕ) (hB : n ≤ B) :
    number_field_real_constant_3 K n = (((finite_height_one_of_abs_norm_le (K := K) B).toFinset.filter
      (fun v => Ideal.absNorm v.asIdeal = n)).card : ℝ) := by
  unfold number_field_real_constant_3
  rw [← Set.ncard_coe_finset]
  congr 2
  ext v
  simp only [Set.mem_ofPred_eq, Finset.coe_filter, Set.Finite.mem_toFinset]
  constructor
  · intro h
    exact ⟨h ▸ hB, h⟩
  · intro h
    exact h.2

private lemma prime_log_sum_split (n : ℕ) :
    number_field_von_mangoldt K n = number_field_real_constant_3 K n * Real.log n +
      ∑ v ∈ (finite_height_one_of_abs_norm_le (K := K) n).toFinset, local_prime_weight_1 n v := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold number_field_von_mangoldt local_prime_weight_1
    simp
  rw [degree_bound_eq_sum_prime_weights, Finset.sum_congr rfl (fun v _ => prime_power_weight_split n hn v),
    Finset.sum_add_distrib, prime_count_eq_card_filter n n le_rfl]
  congr 1
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

theorem prime_ideal_multiplicity_zero_one : number_field_real_constant_3 K 0 = 0 ∧ number_field_real_constant_3 K 1 = 0 := by
  have key : ∀ n : ℕ, n < 2 → number_field_real_constant_3 K n = 0 := by
    intro n hn
    unfold number_field_real_constant_3
    have : {v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal = n} = ∅ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      have := two_le_abs_norm_maximal_ideal v
      omega
    rw [this, Set.ncard_empty, Nat.cast_zero]
  exact ⟨key 0 (by norm_num), key 1 (by norm_num)⟩

theorem multiplicity_mul_log_le_von_mangoldt (n : ℕ) :
    0 ≤ number_field_von_mangoldt K n - number_field_real_constant_3 K n * Real.log n ∧
      number_field_von_mangoldt K n - number_field_real_constant_3 K n * Real.log n ≤
        Module.finrank ℚ K * ArithmeticFunction.vonMangoldt n := by
  constructor
  · rw [prime_log_sum_split n, add_sub_cancel_left]
    exact Finset.sum_nonneg fun v _ => prime_ideal_weight_nonneg n v
  · have h1 : 0 ≤ number_field_real_constant_3 K n * Real.log n :=
      mul_nonneg (by unfold number_field_real_constant_3; positivity) (Real.log_natCast_nonneg n)
    linarith [field_degree_le_von_mangoldt (K := K) n]

theorem prime_weight_eq_multiplicity_mul_log (p : ℕ) (hp : p.Prime) :
    number_field_von_mangoldt K p = number_field_real_constant_3 K p * Real.log p := by
  rw [prime_log_sum_split p]
  have : ∀ v : HeightOneSpectrum (𝓞 K), local_prime_weight_1 p v = 0 := by
    intro v
    unfold local_prime_weight_1
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_Ioc] at hk
    split_ifs with h
    · have := Nat.Prime.eq_one_of_pow (h ▸ hp)
      omega
    · rfl
  simp [this]

theorem sum_multiplicity_eq_count_prime_ideals (x : ℝ) (hx : 0 ≤ x) :
    ∑ n ∈ Finset.Iic ⌊x⌋₊, number_field_real_constant_3 K n = (count_prime_ideals (K := K) Set.univ x : ℝ) := by
  classical
  set S := (finite_height_one_of_abs_norm_le (K := K) ⌊x⌋₊).toFinset with hS
  have hc : count_prime_ideals (K := K) Set.univ x = S.card := by
    unfold count_prime_ideals
    rw [← Set.ncard_coe_finset]
    congr 1
    ext v
    simp only [Set.mem_univ, true_and, Set.mem_ofPred_eq, hS, Set.Finite.coe_toFinset]
    exact (Nat.le_floor_iff hx).symm
  rw [hc, Finset.card_eq_sum_card_fiberwise (f := fun v => Ideal.absNorm v.asIdeal)
    (t := Finset.Iic ⌊x⌋₊), Nat.cast_sum]
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [prime_count_eq_card_filter n ⌊x⌋₊ (Finset.mem_Iic.mp hn)]
  · intro v wed_100
    have hv' : v ∈ S := Finset.mem_coe.mp wed_100
    rw [hS, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hv'
    exact Finset.mem_coe.mpr (Finset.mem_Iic.mpr hv')

end DedekindSeries

end Deduction_1
