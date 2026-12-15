module
public import P.UniformGrowthOfIndependenceBound_M22364

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open AbcStatement_1 Corollaries_1 Filter

private lemma natural_radical_pos (a : ℕ) : 0 < naturalRadical_1 a :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma natural_radical_le {a : ℕ} (ha : 0 < a) : naturalRadical_1 a ≤ a :=
  Nat.le_of_dvd ha (Nat.prod_primeFactors_dvd a)

private lemma natural_radical_mul_le (a b : ℕ) : naturalRadical_1 (a * b) ≤ naturalRadical_1 a * naturalRadical_1 b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [zero_mul]; exact Nat.le_mul_of_pos_right _ (natural_radical_pos b)
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [mul_zero]; exact Nat.le_mul_of_pos_left _ (natural_radical_pos a)
  unfold naturalRadical_1
  rw [Nat.primeFactors_mul ha.ne' hb.ne', ← Finset.prod_union_inter]
  exact Nat.le_mul_of_pos_right _
    (Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.1 hp).1).pos)

private lemma natural_radical_pow_le {a : ℕ} (ha : 0 < a) {k : ℕ} (hk : k ≠ 0) : naturalRadical_1 (a ^ k) ≤ a := by
  unfold naturalRadical_1
  rw [Nat.primeFactors_pow a hk]
  exact natural_radical_le ha

private def integer_quadruple (m : ℕ) : Fin 4 → ℤ := ![1, (m : ℤ) ^ 3, 3 * m * (m + 1), -((m : ℤ) + 1) ^ 3]

private lemma weight_zero_eq_one (m : ℕ) : integer_quadruple m 0 = 1 := rfl
private lemma weight_one_eq_cube (m : ℕ) : integer_quadruple m 1 = (m : ℤ) ^ 3 := rfl
private lemma quadratic_sum_formula (m : ℕ) : integer_quadruple m 2 = 3 * m * (m + 1) := rfl
private lemma cubic_tuple_last (m : ℕ) : integer_quadruple m 3 = -((m : ℤ) + 1) ^ 3 := rfl

private lemma sum_cubic_tuple_eq_zero (m : ℕ) : ∑ i, integer_quadruple m i = 0 := by
  rw [Fin.sum_univ_four, weight_zero_eq_one, weight_one_eq_cube, quadratic_sum_formula, cubic_tuple_last]
  ring

private lemma quartic_vector_gcd_eq_one (m : ℕ) : Finset.univ.gcd (integer_quadruple m) = 1 := by
  have h : Finset.univ.gcd (integer_quadruple m) ∣ 1 := by
    have := Finset.gcd_dvd (s := Finset.univ) (f := integer_quadruple m) (Finset.mem_univ 0)
    rwa [weight_zero_eq_one] at this
  rw [← Finset.normalize_gcd, normalize_eq_one]
  exact isUnit_of_dvd_one h

private lemma quartic_vector_entry_pos {m : ℕ} (hm : 1 ≤ m) (i : Fin 4) (hi : i ≠ 3) : 0 < integer_quadruple m i := by
  have h0 : (0 : ℤ) < m := by exact_mod_cast hm
  fin_cases i
  · rw [show ((⟨0, by norm_num⟩ : Fin 4)) = 0 from rfl, weight_zero_eq_one]; norm_num
  · rw [show ((⟨1, by norm_num⟩ : Fin 4)) = 1 from rfl, weight_one_eq_cube]; exact pow_pos h0 3
  · rw [show ((⟨2, by norm_num⟩ : Fin 4)) = 2 from rfl, quadratic_sum_formula]; positivity
  · exact absurd rfl hi

private lemma cubic_tuple_subsum_pos {m : ℕ} (hm : 1 ≤ m) (t : Finset (Fin 4)) (ht : t.Nonempty)
    (h3 : (3 : Fin 4) ∉ t) : 0 < ∑ i ∈ t, integer_quadruple m i :=
  Finset.sum_pos (fun i hi => quartic_vector_entry_pos hm i (fun h => h3 (h ▸ hi))) ht

private lemma quartic_vector_exponent_condition {m : ℕ} (hm : 1 ≤ m) :
    Corollaries_1.integer_exponent_condition (integer_quadruple m) := by
  intro s hs finite_family_of_valuation_bound
  by_cases h3 : (3 : Fin 4) ∈ s
  · have hc : sᶜ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      exact finite_family_of_valuation_bound ((Finset.compl_eq_empty_iff s).mp h)
    have hpos := cubic_tuple_subsum_pos hm sᶜ hc (fun h => (Finset.mem_compl.mp h) h3)
    have log_height_add_le_of_finrank_le := Finset.sum_compl_add_sum s (integer_quadruple m)
    rw [sum_cubic_tuple_eq_zero] at log_height_add_le_of_finrank_le
    intro h0
    rw [h0] at log_height_add_le_of_finrank_le
    linarith
  · exact (cubic_tuple_subsum_pos hm s hs h3).ne'

private lemma quartic_vector_product_abs (m : ℕ) :
    (∏ j, integer_quadruple m j).natAbs = 3 * m ^ 4 * (m + 1) ^ 4 := by
  have h : ∏ j, integer_quadruple m j = -((3 * m ^ 4 * (m + 1) ^ 4 : ℕ) : ℤ) := by
    rw [Fin.prod_univ_four, weight_zero_eq_one, weight_one_eq_cube, quadratic_sum_formula, cubic_tuple_last]
    push_cast
    ring
  rw [h, Int.natAbs_neg, Int.natAbs_natCast]

private lemma radical_quartic_product_le {k : ℕ} (hk : 1 ≤ k) :
    naturalRadical_1 (∏ j, integer_quadruple (4 ^ k - 1) j).natAbs ≤ 6 * (4 ^ k - 1) := by
  have h4 : 4 ≤ 4 ^ k := le_self_pow (by norm_num : (1 : ℕ) ≤ 4) (by omega : k ≠ 0)
  have hm1 : 4 ^ k - 1 + 1 = 4 ^ k := by omega
  have hm0 : 0 < 4 ^ k - 1 := by omega
  have h2 : naturalRadical_1 ((4 ^ k - 1 + 1) ^ 4) ≤ 2 := by
    rw [hm1, ← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    exact natural_radical_pow_le (by norm_num) (by positivity)
  rw [quartic_vector_product_abs]
  calc naturalRadical_1 (3 * (4 ^ k - 1) ^ 4 * (4 ^ k - 1 + 1) ^ 4)
      ≤ naturalRadical_1 (3 * (4 ^ k - 1) ^ 4) * naturalRadical_1 ((4 ^ k - 1 + 1) ^ 4) := natural_radical_mul_le _ _
    _ ≤ (naturalRadical_1 3 * naturalRadical_1 ((4 ^ k - 1) ^ 4)) * 2 := Nat.mul_le_mul (natural_radical_mul_le _ _) h2
    _ ≤ (3 * (4 ^ k - 1)) * 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (natural_radical_le (by norm_num))
          (natural_radical_pow_le hm0 (by norm_num)))
    _ = 6 * (4 ^ k - 1) := by ring

theorem number_field_finset_estimate : finite_family_height_condition := by
  intro κ C hκ hN
  set κ' := max κ 0
  set C' := max C 1
  have hδ : 0 < 3 - κ' := by
    have := max_lt hκ (by norm_num : (0 : ℝ) < 3)
    linarith
  have h_le_902 : Tendsto (fun k : ℕ => ((4 ^ k - 1 : ℕ) : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun k => ?_) tendsto_natCast_atTop_atTop
    have : k < 4 ^ k := Nat.lt_pow_self (by norm_num : 1 < 4)
    exact_mod_cast (by omega : k ≤ 4 ^ k - 1)
  obtain ⟨k, val_151, h_loc_15676⟩ := ((eventually_ge_atTop 1).and
    (((tendsto_rpow_atTop hδ).comp h_le_902).eventually_gt_atTop (C' * 6 ^ κ'))).exists
  simp only [Function.comp_apply] at h_loc_15676
  have h4 : 4 ≤ 4 ^ k := le_self_pow (by norm_num : (1 : ℕ) ≤ 4) (by omega : k ≠ 0)
  have hm1 : 1 ≤ 4 ^ k - 1 := by omega
  have h_loc_1568 := radical_quartic_product_le val_151
  have h := hN (integer_quadruple (4 ^ k - 1)) (sum_cubic_tuple_eq_zero _) (quartic_vector_gcd_eq_one _)
    (quartic_vector_exponent_condition hm1) 1
  rw [weight_one_eq_cube] at h
  set m := 4 ^ k - 1
  set R : ℝ := (naturalRadical_1 (∏ j, integer_quadruple m j).natAbs : ℝ) with hR
  have hx0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hR1 : (1 : ℝ) ≤ R := by rw [hR]; exact Nat.one_le_cast.mpr (natural_radical_pos _)
  have h_loc_13756 : R ≤ 6 * (m : ℝ) := by rw [hR]; exact_mod_cast h_loc_1568
  have integral_finset : (1 : ℝ) ≤ C' := le_max_right _ _
  have habs : |(((m : ℤ) ^ 3 : ℤ) : ℝ)| = (m : ℝ) ^ 3 := by
    push_cast
    exact abs_of_nonneg (by positivity)
  rw [habs] at h
  have e1 : R ^ κ ≤ R ^ κ' := Real.rpow_le_rpow_of_exponent_le hR1 (le_max_left _ _)
  have e2 : R ^ κ' ≤ (6 * (m : ℝ)) ^ κ' := Real.rpow_le_rpow (by linarith) h_loc_13756 (le_max_right _ _)
  have spe_100 : (6 * (m : ℝ)) ^ κ' = 6 ^ κ' * (m : ℝ) ^ κ' := Real.mul_rpow (by norm_num) hx0.le
  have finite_prime_condition_of_max_valuation_diff : C * R ^ κ ≤ C' * R ^ κ :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)
  have integral_polynomial_hypothesis_of_aux_conditions : (m : ℝ) ^ 3 = (m : ℝ) ^ (3 - κ') * (m : ℝ) ^ κ' := by
    rw [← Real.rpow_add hx0, sub_add_cancel, ← Real.rpow_natCast]
    norm_num
  have hpos : 0 < (m : ℝ) ^ κ' := Real.rpow_pos_of_pos hx0 _
  have key : (m : ℝ) ^ (3 - κ') * (m : ℝ) ^ κ' ≤ (C' * 6 ^ κ') * (m : ℝ) ^ κ' := by
    calc (m : ℝ) ^ (3 - κ') * (m : ℝ) ^ κ' = (m : ℝ) ^ 3 := integral_polynomial_hypothesis_of_aux_conditions.symm
      _ ≤ C * R ^ κ := h
      _ ≤ C' * R ^ κ := finite_prime_condition_of_max_valuation_diff
      _ ≤ C' * R ^ κ' := mul_le_mul_of_nonneg_left e1 (by linarith)
      _ ≤ C' * ((6 * (m : ℝ)) ^ κ') := mul_le_mul_of_nonneg_left e2 (by linarith)
      _ = (C' * 6 ^ κ') * (m : ℝ) ^ κ' := by rw [spe_100]; ring
  have := le_of_mul_le_mul_right key hpos
  linarith

end w_arith.Roth_1.Subspace_1
