module
public import P.BalancedIndicesEstimate_M01255

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.BinaryValues_1
open MvPolynomial
open scoped Polynomial

theorem polynomial_value_range_bound_holds : polynomial_value_range_bound := by
  intro h_loc_17609 hlo_117 hSub differential_condition polynomial_support_condition_holds_4 h_loc_17340 f a htop ha hm
  obtain ⟨H, C0, hH, analytic_geometry, h_le_3895⟩ := h_loc_17609 f (1 / 60) (by norm_num)
  obtain ⟨κ, c1, e1, hκ, h_loc_9485, hc1, he1, h_loc_3370⟩ := differential_condition f (2 / 3) 4 a htop (by norm_num) ha
  obtain ⟨cs, r, g, hcs, hr, hg, hfv⟩ := polynomial_support_condition_holds_4 f a htop ha hm
  obtain ⟨card_common_zeros_le_of_not_dvd, finite_group_eq⟩ := hSub 2 (by norm_num)
  rw [hm] at h_loc_3370
  have h_loc_19995 : ((2 / 3 : ℚ) : ℝ) = 2 / 3 := by norm_num
  have h_loc_9570 : ((4 : ℚ) : ℝ) - ((2 : ℕ) : ℝ) * (2 / 3 : ℝ) = 8 / 3 := by norm_num
  have h_loc_11365 : ((4 : ℚ) : ℝ) - ((2 : ℕ) : ℝ) = 2 := by norm_num
  simp only [h_loc_19995] at h_loc_3370
  simp only [h_loc_9570, h_loc_11365] at h_loc_3370
  have pol_110 : ∀ u v : ℝ, |u - a * v ^ (2 / 3 : ℝ)| ≤ κ * v ^ (2 / 3 : ℝ) → c1 < v →
      e1 * v ^ (8 / 3 : ℝ) ≤ |aeval ![u, v] ((pderiv 0)^[2] f)| := fun u v h wed_100 => (h_loc_3370 u v h wed_100).1
  have polynomial_relation_iff : ∀ u v : ℝ, |u - a * v ^ (2 / 3 : ℝ)| ≤ κ * v ^ (2 / 3 : ℝ) → c1 < v →
      e1 * v ^ (2 : ℝ) ≤ |aeval ![u, v] ((pderiv 1)^[2] f)| := fun u v h wed_100 => (h_loc_3370 u v h wed_100).2
  simp only [Nat.cast_ofNat] at finite_group_eq
  have h_le_6306 : 0 ≤ card_common_zeros_le_of_not_dvd := by
    have h := finite_group_eq 0 1 0 1 0 ∅ one_pos le_rfl (fun t ht => absurd (ht.1.trans ht.2) (by norm_num))
      (by simp)
    rw [zero_div, Real.zero_rpow (by norm_num), add_zero, mul_one] at h
    simpa using h
  have hmem : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ rational_approximation_region (2 / 3) a κ c1 ↔
      (|(z.1 : ℝ) - a * (z.2 : ℝ) ^ (2 / 3 : ℝ)| ≤ κ * (z.2 : ℝ) ^ (2 / 3 : ℝ) ∧ c1 < z.2) := by
    intro z
    simp only [rational_approximation_region, Set.mem_ofPred_eq, Rat.cast_intCast, h_loc_19995]
  set weighted_idempotent_presentation : ℝ := min (min (a / 2) (1 / (2 * (a + κ)))) (1 / 2)
  have h_lt_1112 : 0 < weighted_idempotent_presentation := lt_min (lt_min (by linarith) (by positivity)) (by norm_num)
  obtain ⟨bounded_weighted_family_estimate, pol_105, h_loc_8932, hW⟩ := h_loc_17340 g r weighted_idempotent_presentation hr h_lt_1112 hg
  obtain ⟨Cb, h_loc_3918⟩ : ∃ Cb : ℝ, ∀ N B : ℝ, 1 ≤ N → 1 ≤ B → ∀ T : Finset (ℤ × ℤ),
      (∀ z ∈ T, ((z.1 : ℚ), (z.2 : ℚ)) ∈ rational_approximation_region (2 / 3) a κ c1 ∧ val H z ≠ 0 ∧ |(val f z : ℝ)| ≤ N ∧
        B ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ 2 * B) → (T.card : ℝ) ≤ Cb * N ^ (10 / 11 : ℝ) :=
    ⟨_, fun N B hN hB T hT => PolynomialDifferentials.bal_100 analytic_geometry hκ h_loc_9485 hc1 he1 h_le_6306 hcs h_loc_8932
      (le_trans (min_le_left _ _) (min_le_left _ _)) (le_trans (min_le_left _ _) (min_le_right _ _))
      (min_le_right _ _) h_le_3895 pol_110 polynomial_relation_iff finite_group_eq hfv hW hN hB T
      (fun z hz => ⟨(hmem z).1 (hT z hz).1, (hT z hz).2⟩)⟩
  obtain ⟨BoundedProjectionData, hCs⟩ : ∃ BoundedProjectionData : ℝ, ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ rational_approximation_region (2 / 3) a κ c1 →
      val H z ≠ 0 → (z.2 : ℝ) ≤ BoundedProjectionData * (1 + |(val f z : ℝ)|) ^ (2 : ℝ) := by
    refine ⟨(4 * C0 ^ 2 * (2 + a + κ) ^ (1 / 30 : ℝ) / e1) ^ (30 / 19 : ℝ), fun z hz h_loc_9833 => ?_⟩
    rw [hmem] at hz
    have hlb := PolynomialDifferentials.period_value_height_bound hκ h_loc_9485 hc1 h_le_3895 pol_110 z hz.1 hz.2 h_loc_9833
    have height_cons_one_le_sum : (0 : ℝ) < z.2 := by linarith [hz.2]
    have hf1 : 0 ≤ |(val f z : ℝ)| := abs_nonneg _
    have h_le_3667 : 0 ≤ 4 * C0 ^ 2 * (2 + a + κ) ^ (1 / 30 : ℝ) := by positivity
    have hb : (z.2 : ℝ) ^ (19 / 30 : ℝ) ≤
        4 * C0 ^ 2 * (2 + a + κ) ^ (1 / 30 : ℝ) / e1 * (1 + |(val f z : ℝ)|) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ he1]
      linarith only [hlb, h_le_3667]
    calc (z.2 : ℝ) = ((z.2 : ℝ) ^ (19 / 30 : ℝ)) ^ (30 / 19 : ℝ) := by
          rw [← Real.rpow_mul height_cons_one_le_sum.le]; norm_num
      _ ≤ (4 * C0 ^ 2 * (2 + a + κ) ^ (1 / 30 : ℝ) / e1 * (1 + |(val f z : ℝ)|)) ^ (30 / 19 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hb (by norm_num)
      _ = (4 * C0 ^ 2 * (2 + a + κ) ^ (1 / 30 : ℝ) / e1) ^ (30 / 19 : ℝ) *
          (1 + |(val f z : ℝ)|) ^ (30 / 19 : ℝ) := Real.mul_rpow (by positivity) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) (by positivity)
  refine ⟨κ, c1, hκ, by linarith, ?_⟩
  apply hlo_117 f H _ (1 / 11) (max BoundedProjectionData Cb) 2 hH (by norm_num)
  · intro z hz
    have h2 : c1 < ((z.2 : ℚ) : ℝ) := hz.2
    have h3 : (1 : ℝ) < ((z.2 : ℚ) : ℝ) := by linarith
    exact_mod_cast h3.le
  · intro z hz h_loc_9833
    exact (hCs z hz h_loc_9833).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · intro N B hN hB T hT
    rw [show (1 : ℝ) - 1 / 11 = 10 / 11 by norm_num]
    exact (h_loc_3918 N B hN hB T hT).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end w_arith.Deduction_1.BinaryValues_1
