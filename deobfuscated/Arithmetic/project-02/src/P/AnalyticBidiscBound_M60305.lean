import P.ExistsRationalShiftDiagonal_M83051
import P.ValuationEqExpNegOrder_M32220

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical

namespace FiniteIntegerSums

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (P : Place_1 k F)

private theorem ne_zero_of_order_one_1 {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) : z ≠ 0 := by
  rintro rfl
  rw [P.valuation_eq_exp_neg_order] at hz
  exact absurd hz (by norm_num)

private theorem monomial_mem_filtration (hM : intermediate_field_polynomial_condition_52) (hC : place_order_of_nonzero_constant_eq_zero) {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) (c : k)
    {n i : ℤ} (hi : n ≤ i) : P.finrank_le_sum_local_contributions n (algebraMap k F c * z ^ i) := by
  by_cases hc : c = 0
  · exact Or.inl (by simp [hc])
  · refine Or.inr ?_
    rw [P.valuation_mul_constant hM hC hc, P.valuation_exponent_zpow_1 hM (ne_zero_of_order_one_1 P hz), hz, mul_one]
    exact hi

private theorem pow_mul_mem_filtration_1 (hM : intermediate_field_polynomial_condition_52) {z g : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) (hg : P.finrank_le_sum_local_contributions 0 g) {n N : ℤ}
    (hN : n ≤ N) : P.finrank_le_sum_local_contributions n (z ^ N * g) := by
  have h1 : P.finrank_le_sum_local_contributions N (z ^ N) :=
    Or.inr (by rw [P.valuation_exponent_zpow_1 hM (ne_zero_of_order_one_1 P hz), hz, mul_one])
  exact P.place_order_antitone hN (by simpa using P.place_bound_const_mul hM h1 hg)

private theorem valuation_bound_of_truncated_sum (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero) {z g : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1)
    (c : ℤ → k) (hg : P.finrank_le_sum_local_contributions 0 g) {m N : ℤ} (hmN : m ≤ N) :
    P.finrank_le_sum_local_contributions m ((∑ i ∈ Finset.Ico m N, algebraMap k F (c i) * z ^ i) + z ^ N * g) :=
  hA k F P m _ _ (P.local_bound_sum hA _ m _ fun i hi =>
      monomial_mem_filtration P hM hC hz (c i) (Finset.mem_Ico.mp hi).1)
    (pow_mul_mem_filtration_1 P hM hz hg hmN)

private theorem coeff_eq_zero_of_expansion_eq_zero (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero) {z g : F}
    (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) (c : ℤ → k) (hg : P.finrank_le_sum_local_contributions 0 g) (n : ℕ) :
    ∀ m N : ℤ, N - m = n →
      (∑ i ∈ Finset.Ico m N, algebraMap k F (c i) * z ^ i) + z ^ N * g = 0 →
      ∀ i ∈ Finset.Ico m N, c i = 0 := by
  have h_loc_8439 := ne_zero_of_order_one_1 P hz
  induction n with
  | zero =>
    intro m N hn _ i hi
    rw [Finset.mem_Ico] at hi
    omega
  | succ n ih =>
    intro m N hn hsum
    have hmN : m < N := by omega
    rw [← Finset.insert_Ico_add_one_left_eq_Ico hmN, Finset.sum_insert (by simp),
      add_assoc] at hsum
    have h_mem_588 := valuation_bound_of_truncated_sum P hM hA hC hz c hg (show m + 1 ≤ N by omega)
    have commute_adjoin_of_commute_pow : c m = 0 := by
      by_contra hc
      have h1 := eq_neg_of_add_eq_zero_left hsum
      have h2 := P.local_bound_neg hM h_mem_588
      rw [← h1] at h2
      have eva_108 : algebraMap k F (c m) * z ^ m ≠ 0 :=
        mul_ne_zero ((map_ne_zero _).mpr hc) (zpow_ne_zero _ h_loc_8439)
      rw [P.filtration_iff_le_valuation eva_108, P.valuation_mul_constant hM hC hc, P.valuation_exponent_zpow_1 hM h_loc_8439, hz] at h2
      omega
    rw [commute_adjoin_of_commute_pow, map_zero, zero_mul, zero_add] at hsum
    intro i hi
    by_cases has_fderiv_at_im_of_has_deriv_at : i = m
    · rw [has_fderiv_at_im_of_has_deriv_at]
      exact commute_adjoin_of_commute_pow
    · exact ih (m + 1) N (by omega) hsum i (by rw [Finset.mem_Ico] at hi ⊢; omega)

private theorem laurent_expansion_remainder_bound (hM : intermediate_field_polynomial_condition_52) (hV : intermediate_polynomial_condition_4) {z : F}
    (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) (f : F) (n : ℕ) :
    P.finrank_le_sum_local_contributions 0 (P.exists_extension_of_bounded_punctured z f n) ∧
      f = (∑ i ∈ Finset.Ico (P.valuation_pow_degree_le_of_total_degree_le f) (P.valuation_pow_degree_le_of_total_degree_le f + n), algebraMap k F (P.exists_nonzero_coeff_expansion z i f) * z ^ i) +
        z ^ (P.valuation_pow_degree_le_of_total_degree_le f + n) * P.exists_extension_of_bounded_punctured z f n := by
  have h_loc_8439 := ne_zero_of_order_one_1 P hz
  induction n with
  | zero =>
    have hr : P.exists_extension_of_bounded_punctured z f 0 = f * z ^ (-P.valuation_pow_degree_le_of_total_degree_le f) := rfl
    refine ⟨?_, ?_⟩
    · by_cases hf : f = 0
      · exact Or.inl (by rw [hr, hf, zero_mul])
      · refine Or.inr ?_
        rw [hr, hM k F P _ _ hf (zpow_ne_zero _ h_loc_8439), P.valuation_exponent_zpow_1 hM h_loc_8439, hz]
        omega
    · rw [hr, Nat.cast_zero, add_zero, Finset.Ico_self, Finset.sum_empty, zero_add, zpow_neg,
        mul_comm f, ← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ h_loc_8439), one_mul]
  | succ n ih =>
    obtain ⟨h0, hf⟩ := ih
    have hr : P.exists_extension_of_bounded_punctured z f (n + 1) =
        (P.exists_extension_of_bounded_punctured z f n - algebraMap k F (P.val (P.exists_extension_of_bounded_punctured z f n))) / z := rfl
    have h_loc_16179 : P.exists_nonzero_coeff_expansion z (P.valuation_pow_degree_le_of_total_degree_le f + n) f = P.val (P.exists_extension_of_bounded_punctured z f n) := by
      have hn : ¬P.valuation_pow_degree_le_of_total_degree_le f + n < P.valuation_pow_degree_le_of_total_degree_le f := by omega
      unfold Place_1.exists_nonzero_coeff_expansion
      simp only [hn, ↓reduceIte]
      congr 2
      omega
    refine ⟨?_, ?_⟩
    · rw [hr, div_eq_mul_inv]
      have hi : P.finrank_le_sum_local_contributions (-1) z⁻¹ := Or.inr (by rw [P.valuation_exponent_inv_3 hM h_loc_8439, hz])
      simpa using P.place_bound_const_mul hM (P.sub_residue_mem_next hV h0) hi
    · rw [Nat.cast_succ, ← add_assoc,
        ← Finset.insert_Ico_right_eq_Ico_add_one (by omega : P.valuation_pow_degree_le_of_total_degree_le f ≤ P.valuation_pow_degree_le_of_total_degree_le f + n),
        Finset.sum_insert Finset.right_notMem_Ico, h_loc_16179, hr, zpow_add_one₀ h_loc_8439]
      conv_lhs => rw [hf]
      field_simp
      ring

private theorem analytic_bidisc_bound (hM : intermediate_field_polynomial_condition_52) (hV : intermediate_polynomial_condition_4) {z f : F}
    (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) (hf : f ≠ 0) {m : ℤ} (hm : m ≤ P.valuation_pow_degree_le_of_total_degree_le f) (N : ℤ) :
    ∃ g, P.finrank_le_sum_local_contributions 0 g ∧
      f = (∑ i ∈ Finset.Ico m N, algebraMap k F (P.exists_nonzero_coeff_expansion z i f) * z ^ i) + z ^ N * g := by
  have h_loc_8439 := ne_zero_of_order_one_1 P hz
  have hei_109 : ∀ i < P.valuation_pow_degree_le_of_total_degree_le f, P.exists_nonzero_coeff_expansion z i f = 0 := fun i hi => by
    unfold Place_1.exists_nonzero_coeff_expansion
    simp only [hi, ↓reduceIte]
  by_cases hN : N ≤ P.valuation_pow_degree_le_of_total_degree_le f
  · refine ⟨f * z ^ (-N), Or.inr ?_, ?_⟩
    · rw [hM k F P _ _ hf (zpow_ne_zero _ h_loc_8439), P.valuation_exponent_zpow_1 hM h_loc_8439, hz]
      omega
    · rw [Finset.sum_eq_zero fun i hi => by
          rw [hei_109 i (by rw [Finset.mem_Ico] at hi; omega), map_zero, zero_mul],
        zero_add, zpow_neg, mul_comm f, ← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ h_loc_8439),
        one_mul]
  · obtain ⟨h0, parabolic_lie_automorphism_exp_of_nilpotent_ad⟩ := laurent_expansion_remainder_bound P hM hV hz f (N - P.valuation_pow_degree_le_of_total_degree_le f).toNat
    have hN' : P.valuation_pow_degree_le_of_total_degree_le f + ((N - P.valuation_pow_degree_le_of_total_degree_le f).toNat : ℤ) = N := by omega
    rw [hN'] at parabolic_lie_automorphism_exp_of_nilpotent_ad
    refine ⟨_, h0, ?_⟩
    rw [← Finset.sum_subset (Finset.Ico_subset_Ico_left hm) fun i hi hi' => by
      rw [hei_109 i (by rw [Finset.mem_Ico] at hi hi'; omega), map_zero, zero_mul]]
    exact parabolic_lie_automorphism_exp_of_nilpotent_ad

private theorem place_matrix_identity (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero) (hV : intermediate_polynomial_condition_4) (z : F) (n : ℕ) :
    P.exists_extension_of_bounded_punctured z 0 n = 0 := by
  induction n with
  | zero => exact zero_mul _
  | succ n ih =>
    have hr : P.exists_extension_of_bounded_punctured z 0 (n + 1) =
        (P.exists_extension_of_bounded_punctured z 0 n - algebraMap k F (P.val (P.exists_extension_of_bounded_punctured z 0 n))) / z := rfl
    have wed_100 : P.val (0 : F) = 0 := by
      simpa using P.constant_mem_and_eval hM hA hC hV (0 : k)
    rw [hr, ih, wed_100, map_zero, sub_zero, zero_div]

end FiniteIntegerSums

theorem integer_finset_valuation_condition : valuation_field_condition_9 := by
  intro hM hA hC _ hV _
  refine ⟨?_, ?_⟩
  · intro k F _ _ _ _ P z f hz hf
    refine ⟨fun i hi => by unfold Place_1.exists_nonzero_coeff_expansion; simp only [hi, ↓reduceIte], ?_⟩
    unfold Place_1.exists_nonzero_coeff_expansion
    simp only [lt_irrefl, ↓reduceIte, sub_self, Int.toNat_zero]
    intro wed_100
    have h0 := (FiniteIntegerSums.laurent_expansion_remainder_bound P hM hV hz f 0).1
    have h1 := P.sub_residue_mem_next hV h0
    rw [wed_100, map_zero, sub_zero] at h1
    have h_loc_8439 := FiniteIntegerSums.ne_zero_of_order_one_1 P hz
    have hr : P.exists_extension_of_bounded_punctured z f 0 = f * z ^ (-P.valuation_pow_degree_le_of_total_degree_le f) := rfl
    have eva_108 : P.exists_extension_of_bounded_punctured z f 0 ≠ 0 := by
      rw [hr]
      exact mul_ne_zero hf (zpow_ne_zero _ h_loc_8439)
    rw [P.filtration_iff_le_valuation eva_108, hr, hM k F P _ _ hf (zpow_ne_zero _ h_loc_8439), P.valuation_exponent_zpow_1 hM h_loc_8439, hz] at h1
    omega
  · intro k F _ _ _ _ P z f g m N c hz hg hmN hf
    have hei_109 : ∀ i < P.valuation_pow_degree_le_of_total_degree_le f, P.exists_nonzero_coeff_expansion z i f = 0 := fun i hi => by
      unfold Place_1.exists_nonzero_coeff_expansion
      simp only [hi, ↓reduceIte]
    by_cases eq_zero_of_rat_mul_integral : f = 0
    · have h_loc_16179 : ∀ i, P.exists_nonzero_coeff_expansion z i f = 0 := fun i => by
        unfold Place_1.exists_nonzero_coeff_expansion
        split_ifs
        · rfl
        · rw [eq_zero_of_rat_mul_integral, FiniteIntegerSums.place_matrix_identity P hM hA hC hV]
          simpa using P.constant_mem_and_eval hM hA hC hV (0 : k)
      have hsum := hf.symm.trans eq_zero_of_rat_mul_integral
      refine ⟨fun i _ => h_loc_16179 i, fun i hi => ?_⟩
      rw [h_loc_16179 i, eq_comm]
      exact FiniteIntegerSums.coeff_eq_zero_of_expansion_eq_zero P hM hA hC hz c hg (N - m).toNat m N
        (by omega) hsum i hi
    · have has_independent_restrictions : P.finrank_le_sum_local_contributions m f := by
        rw [hf]
        exact FiniteIntegerSums.valuation_bound_of_truncated_sum P hM hA hC hz c hg hmN
      have hm : m ≤ P.valuation_pow_degree_le_of_total_degree_le f := (P.filtration_iff_le_valuation eq_zero_of_rat_mul_integral).mp has_independent_restrictions
      refine ⟨fun i hi => hei_109 i (by omega), fun i hi => ?_⟩
      obtain ⟨g', hg', parabolic_lie_automorphism_exp_of_nilpotent_ad⟩ := FiniteIntegerSums.analytic_bidisc_bound P hM hV hz eq_zero_of_rat_mul_integral hm N
      have hdiff : (∑ j ∈ Finset.Ico m N, algebraMap k F (P.exists_nonzero_coeff_expansion z j f - c j) * z ^ j) +
          z ^ N * (g' - g) = 0 := by
        have h : (∑ j ∈ Finset.Ico m N, algebraMap k F (P.exists_nonzero_coeff_expansion z j f - c j) * z ^ j) +
            z ^ N * (g' - g) =
            ((∑ j ∈ Finset.Ico m N, algebraMap k F (P.exists_nonzero_coeff_expansion z j f) * z ^ j) + z ^ N * g') -
            ((∑ j ∈ Finset.Ico m N, algebraMap k F (c j) * z ^ j) + z ^ N * g) := by
          simp only [map_sub, sub_mul, Finset.sum_sub_distrib]
          ring
        rw [h, ← parabolic_lie_automorphism_exp_of_nilpotent_ad, ← hf, sub_self]
      exact sub_eq_zero.mp (FiniteIntegerSums.coeff_eq_zero_of_expansion_eq_zero P hM hA hC hz _
        (P.local_bound_sub hM hA hg' hg) (N - m).toNat m N (by omega) hdiff i hi)

end w_arith.IntermediateFieldIndependence_2
