module
public import P.OnePointOrderMul_M68758
public import P.PoleSumLeLogHeight_M31878
public import P.RealCastFinrankRatPos_M73797

@[expose] public section

namespace normalized_j_radical_bound

open NumberField IsDedekindDomain Real Module AbcStatement_1

variable {F : Type} [Field F] [NumberField F]

private theorem finite_valuation_ne_one_2 {x : F} (hx : x ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F x ≠ 1}.Finite := by
  refine ((FinitePlace.hasFiniteMulSupport hx).preimage (f := FinitePlace.mk) ?_).subset ?_
  · intro v _ w _ h
    exact FinitePlace.mk_eq_iff.mp h
  · intro v wed_100 h
    have h_loc_11950 : finite_place_order v x ≠ 0 := (order_ne_zero_iff_valuation_ne_one v hx).mpr wed_100
    have h1 : (1 : ℝ) < Ideal.absNorm v.asIdeal := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
    simp only [finite_place_eq_norm_pow_neg_order v hx] at h
    exact (zpow_eq_one_iff_right₀ (by linarith) h1.ne').not.mpr (neg_ne_zero.mpr h_loc_11950) h

private theorem log_abs_norm_nonneg (v : HeightOneSpectrum (𝓞 F)) :
    0 ≤ log (Ideal.absNorm v.asIdeal) := by
  apply log_nonneg
  exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).le

private theorem order_of_1728_eq_zero {v : HeightOneSpectrum (𝓞 F)} {n : ℕ} (abv_100 : 6 ∣ n)
    (h_loc_21909 : (n : 𝓞 F) ∉ v.asIdeal) : finite_place_order v (1728 : F) = 0 := by
  have h := finite_place_order_nat_eq_zero v h_loc_21909 (m := 1728) (k := 6)
    (Nat.dvd_trans (by norm_num) (pow_dvd_pow_of_dvd abv_100 6))
  exact_mod_cast h

private theorem order_div_j_normalizer {v : HeightOneSpectrum (𝓞 F)} {n : ℕ} (abv_100 : 6 ∣ n)
    (h_loc_21909 : (n : 𝓞 F) ∉ v.asIdeal) {j : F} (hj0 : j ≠ 0) :
    finite_place_order v (j / 1728) = finite_place_order v j := by
  have h := one_point_order_mul v (x := 1728) (y := j / 1728) (by norm_num) (div_ne_zero hj0 (by norm_num))
  rwa [mul_div_cancel₀ _ (by norm_num : (1728 : F) ≠ 0), order_of_1728_eq_zero abv_100 h_loc_21909, zero_add, eq_comm] at h

private theorem order_j_div_sub_one {v : HeightOneSpectrum (𝓞 F)} {n : ℕ} (abv_100 : 6 ∣ n)
    (h_loc_21909 : (n : 𝓞 F) ∉ v.asIdeal) {j : F} (hj1 : j ≠ 1728) :
    finite_place_order v (j / 1728 - 1) = finite_place_order v (j - 1728) := by
  have hx1 : j / 1728 - 1 ≠ 0 := by
    intro h
    apply hj1
    linear_combination (1728 : F) * h
  have h := one_point_order_mul v (x := 1728) (y := j / 1728 - 1) (by norm_num) hx1
  rw [order_of_1728_eq_zero abv_100 h_loc_21909, zero_add] at h
  rw [← h]
  congr 1
  field_simp

private theorem le_inv_mul_of_le {L X : ℝ} {k : ℕ} (hk : 0 < k) (hL : 0 ≤ L) (hX : (k : ℝ) ≤ X) :
    L ≤ 1 / k * (X * L) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  calc L = 1 / k * (k * L) := by field_simp
    _ ≤ 1 / k * (X * L) := by gcongr

private theorem log_norm_le_of_bad_reduction {j : F} (hj0 : j ≠ 0) (hj1 : j ≠ 1728) {n M : ℕ} (abv_100 : 6 ∣ n)
    (hn : n ≠ 0) (hM : 0 < M) (v : HeightOneSpectrum (𝓞 F))
    (wed_100 : v.valuation F (j / 1728) ≠ 1 ∨ v.valuation F (j / 1728 - 1) ≠ 1) :
    log (Ideal.absNorm v.asIdeal) ≤
      ((max (finite_place_order v (n : F)) 0 : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) +
      (exceptional_primes_1 n j).indicator (fun w => log (Ideal.absNorm w.asIdeal)) v +
      (bounded_exceptional_primes n M j).indicator (fun w => log (Ideal.absNorm w.asIdeal)) v +
      1 / 3 * (((max (finite_place_order v (j / 1728)) 0 : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) +
      1 / 2 * (((max (finite_place_order v (j / 1728 - 1)) 0 : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) +
      1 / M * (((max (-finite_place_order v (j / 1728)) 0 : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) := by
  set L := log (Ideal.absNorm v.asIdeal)
  have hL : 0 ≤ L := log_abs_norm_nonneg v
  have hx0 : j / 1728 ≠ 0 := div_ne_zero hj0 (by norm_num)
  have hx1 : j / 1728 - 1 ≠ 0 := by
    intro h
    apply hj1
    linear_combination (1728 : F) * h
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h0 : ∀ a : ℤ, 0 ≤ ((max a 0 : ℤ) : ℝ) * L := fun a =>
    mul_nonneg (by exact_mod_cast le_max_right a 0) hL
  have hE := Set.indicator_nonneg (s := exceptional_primes_1 n j)
    (fun w _ => log_abs_norm_nonneg (F := F) w) v
  have hP := Set.indicator_nonneg (s := bounded_exceptional_primes n M j)
    (fun w _ => log_abs_norm_nonneg (F := F) w) v
  have form_nonneg_of_mem := h0 (finite_place_order v (n : F))
  have ha0 := h0 (finite_place_order v (j / 1728))
  have analytic_polynomial_condition_of_special_linear := h0 (finite_place_order v (j / 1728 - 1))
  have hc0 := h0 (-finite_place_order v (j / 1728))
  have analytic_germ_condition_holds := mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3) ha0
  have hb2 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) analytic_polynomial_condition_of_special_linear
  have hcM := mul_nonneg (one_div_nonneg.mpr hM'.le) hc0
  by_cases h_loc_21909 : (n : 𝓞 F) ∈ v.asIdeal
  · have h1 := one_le_finite_place_order v hn h_loc_21909
    have h2 : L ≤ ((max (finite_place_order v (n : F)) 0 : ℤ) : ℝ) * L := by
      rw [max_eq_left (by omega)]
      have : (1 : ℝ) ≤ finite_place_order v (n : F) := by exact_mod_cast h1
      nlinarith
    linarith
  have h_ne_28 := order_div_j_normalizer abv_100 h_loc_21909 hj0
  have h_loc_6251 := order_j_div_sub_one abv_100 h_loc_21909 hj1
  have hab : finite_place_order v (j / 1728) ≠ 0 ∨ finite_place_order v (j / 1728 - 1) ≠ 0 := by
    rcases wed_100 with wed_100 | wed_100
    · exact Or.inl ((order_ne_zero_iff_valuation_ne_one v hx0).mpr wed_100)
    · exact Or.inr ((order_ne_zero_iff_valuation_ne_one v hx1).mpr wed_100)
  rcases lt_trichotomy (finite_place_order v (j / 1728)) 0 with ha | ha | ha
  · by_cases eval2_smul_of_is_homogeneous : -finite_place_order v (j / 1728) < M
    · have hmem : v ∈ bounded_exceptional_primes n M j := ⟨h_loc_21909, by rw [← h_ne_28]; omega, by rw [← h_ne_28]; exact eval2_smul_of_is_homogeneous⟩
      rw [Set.indicator_of_mem hmem] at hP ⊢
      linarith
    · have key : L ≤ 1 / M * (((max (-finite_place_order v (j / 1728)) 0 : ℤ) : ℝ) * L) := by
        apply le_inv_mul_of_le hM hL
        rw [max_eq_left (by omega)]
        exact_mod_cast (by omega : (M : ℤ) ≤ -finite_place_order v (j / 1728))
      linarith
  · have hb := hab.resolve_left (not_not.mpr ha)
    have hb1 : 0 < finite_place_order v (j / 1728 - 1) :=
      lt_of_le_of_ne (order_sub_one_nonneg v ha.ge) (Ne.symm hb)
    by_cases hb2' : finite_place_order v (j / 1728 - 1) = 1
    · have hmem : v ∈ exceptional_primes_1 n j := ⟨h_loc_21909, Or.inr (Or.inr (by rw [← h_loc_6251]; exact hb2'))⟩
      rw [Set.indicator_of_mem hmem] at hE ⊢
      linarith
    · have key : L ≤ 1 / 2 * (((max (finite_place_order v (j / 1728 - 1)) 0 : ℤ) : ℝ) * L) := by
        apply le_inv_mul_of_le (k := 2) (by norm_num) hL
        rw [max_eq_left (by omega)]
        exact_mod_cast (by omega : (2 : ℤ) ≤ finite_place_order v (j / 1728 - 1))
      linarith
  · by_cases polynomial_differentiation : finite_place_order v (j / 1728) ≤ 2
    · have hmem : v ∈ exceptional_primes_1 n j := by
        refine ⟨h_loc_21909, ?_⟩
        rw [← h_ne_28]
        omega
      rw [Set.indicator_of_mem hmem] at hE ⊢
      linarith
    · have key : L ≤ 1 / 3 * (((max (finite_place_order v (j / 1728)) 0 : ℤ) : ℝ) * L) := by
        apply le_inv_mul_of_le (k := 3) (by norm_num) hL
        rw [max_eq_left (by omega)]
        exact_mod_cast (by omega : (3 : ℤ) ≤ finite_place_order v (j / 1728))
      linarith

theorem height_le_prime_heights_add_log {j : F} (hj0 : j ≠ 0) (hj1 : j ≠ 1728) {n M : ℕ} (abv_100 : 6 ∣ n) (hn : n ≠ 0)
    (hM : 0 < M) :
    logarithmicRadical_1 (j / 1728) ≤ log n + (5 / 6 + 1 / M) * ht j + prime_set_height (exceptional_primes_1 n j) +
      prime_set_height (bounded_exceptional_primes n M j) + 2 * log 1728 := by
  set x : F := j / 1728
  set L : HeightOneSpectrum (𝓞 F) → ℝ := fun w => log (Ideal.absNorm w.asIdeal)
  have hx0 : x ≠ 0 := div_ne_zero hj0 (by norm_num)
  have hx1 : x - 1 ≠ 0 := by
    intro h
    apply hj1
    linear_combination (1728 : F) * h
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  set S : Set (HeightOneSpectrum (𝓞 F)) :=
    {v | v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1}
  have hS : S.Finite :=
    ((finite_valuation_ne_one_2 hx0).union (finite_valuation_ne_one_2 hx1)).subset
      fun v wed_100 => wed_100
  set T := hS.toFinset
  have hST : S = (T : Set _) := hS.coe_toFinset.symm
  have h_loc_6105 : logarithmicRadical_1 x = (∑ v ∈ T, L v) / finrank ℚ F := by
    unfold logarithmicRadical_1
    congr 1
    exact finsum_mem_eq_finite_toFinset_sum L hS
  have h_loc_17619 : ∀ E : Set (HeightOneSpectrum (𝓞 F)), E ⊆ S →
      prime_set_height E = (∑ v ∈ T, E.indicator L v) / finrank ℚ F := by
    intro E hE
    unfold prime_set_height
    congr 1
    rw [finsum_mem_def]
    apply finsum_eq_sum_of_support_subset
    exact (Set.support_indicator_subset).trans (hST ▸ hE)
  have h_mem_1776 : exceptional_primes_1 n j ⊆ S := by
    rintro v ⟨h_loc_21909, wed_100⟩
    have h_ne_28 := order_div_j_normalizer abv_100 h_loc_21909 hj0
    have h_loc_6251 := order_j_div_sub_one abv_100 h_loc_21909 hj1
    rcases wed_100 with wed_100 | wed_100 | wed_100
    · exact Or.inl ((order_ne_zero_iff_valuation_ne_one v hx0).mp (by rw [h_ne_28, wed_100]; norm_num))
    · exact Or.inl ((order_ne_zero_iff_valuation_ne_one v hx0).mp (by rw [h_ne_28, wed_100]; norm_num))
    · exact Or.inr ((order_ne_zero_iff_valuation_ne_one v hx1).mp (by rw [h_loc_6251, wed_100]; norm_num))
  have h_loc_14536 : bounded_exceptional_primes n M j ⊆ S := by
    rintro v ⟨h_loc_21909, wed_100, -⟩
    have h_ne_28 := order_div_j_normalizer abv_100 h_loc_21909 hj0
    exact Or.inl ((order_ne_zero_iff_valuation_ne_one v hx0).mp (by rw [h_ne_28]; omega))
  have hsum : ∑ v ∈ T, L v ≤
      ∑ v ∈ T, ((max (finite_place_order v (n : F)) 0 : ℤ) : ℝ) * L v +
      ∑ v ∈ T, (exceptional_primes_1 n j).indicator L v +
      ∑ v ∈ T, (bounded_exceptional_primes n M j).indicator L v +
      1 / 3 * ∑ v ∈ T, ((max (finite_place_order v x) 0 : ℤ) : ℝ) * L v +
      1 / 2 * ∑ v ∈ T, ((max (finite_place_order v (x - 1)) 0 : ℤ) : ℝ) * L v +
      1 / M * ∑ v ∈ T, ((max (-finite_place_order v x) 0 : ℤ) : ℝ) * L v := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v wed_100 =>
      log_norm_le_of_bad_reduction hj0 hj1 abv_100 hn hM v ((hS.mem_toFinset).mp wed_100)
  have hn' : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h1 : ∑ v ∈ T, ((max (finite_place_order v (n : F)) 0 : ℤ) : ℝ) * L v ≤ finrank ℚ F * log n := by
    rw [← log_height_nat_cast_1 hn]
    exact zero_sum_le_log_height hn' T
  have h2 : ∑ v ∈ T, ((max (finite_place_order v x) 0 : ℤ) : ℝ) * L v ≤ finrank ℚ F * ht x := by
    rw [ht, mul_div_cancel₀ _ hd.ne']
    exact zero_sum_le_log_height hx0 T
  have h3 : ∑ v ∈ T, ((max (finite_place_order v (x - 1)) 0 : ℤ) : ℝ) * L v ≤ finrank ℚ F * ht (x - 1) := by
    rw [ht, mul_div_cancel₀ _ hd.ne']
    exact zero_sum_le_log_height hx1 T
  have h4 : ∑ v ∈ T, ((max (-finite_place_order v x) 0 : ℤ) : ℝ) * L v ≤ finrank ℚ F * ht x := by
    rw [ht, mul_div_cancel₀ _ hd.ne']
    exact pole_sum_le_log_height hx0 T
  have h_loc_2751 := mul_le_mul_of_nonneg_left h4 (one_div_nonneg.mpr hM'.le)
  have hE : ∑ v ∈ T, (exceptional_primes_1 n j).indicator L v =
      prime_set_height (exceptional_primes_1 n j) * finrank ℚ F := by
    rw [h_loc_17619 _ h_mem_1776, div_mul_cancel₀ _ hd.ne']
  have hP : ∑ v ∈ T, (bounded_exceptional_primes n M j).indicator L v =
      prime_set_height (bounded_exceptional_primes n M j) * finrank ℚ F := by
    rw [h_loc_17619 _ h_loc_14536, div_mul_cancel₀ _ hd.ne']
  have hsub := height_sub_one x
  have hmid : logarithmicRadical_1 x ≤ log n + prime_set_height (exceptional_primes_1 n j) +
      prime_set_height (bounded_exceptional_primes n M j) + (1 / 3 + 1 / M) * ht x + 1 / 2 * (ht x + log 2) := by
    rw [h_loc_6105, div_le_iff₀ hd]
    have h_loc_24669 := mul_le_mul_of_nonneg_left hsub hd.le
    nlinarith
  have height_ratio_le : ht x ≤ ht j + log 1728 := by
    have h := height_div_nat_le_log j (n := 1728) (by norm_num)
    push_cast at h
    exact h
  have hc : (0 : ℝ) ≤ 5 / 6 + 1 / M := by positivity
  have hmul := mul_le_mul_of_nonneg_left height_ratio_le hc
  have h_lt_1218 : 1 / (M : ℝ) ≤ 1 := by
    rw [div_le_one hM']
    exact_mod_cast hM
  have hlo_200 : (0 : ℝ) ≤ log 1728 := log_nonneg (by norm_num)
  have h_loc_21190 := mul_le_mul_of_nonneg_right h_lt_1218 hlo_200
  have exh_100 : 3 * log 2 ≤ log 1728 := by
    have h := log_le_log (by norm_num) (by norm_num : (2 : ℝ) ^ 3 ≤ 1728)
    rwa [log_pow] at h
  nlinarith

end normalized_j_radical_bound
