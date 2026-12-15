module

public import P.WeightedHeightInequalityWithError_M16860
public import P.LocalFieldConditionHolds_M76837
public import P.LogNegOfLtOne_M76681

@[expose] public section

noncomputable section

namespace Corollaries_1.NumberFieldPolynomials_4

open NumberField IsDedekindDomain Module AbcStatement_1 w_arith.V.EffectiveForm_1 IntegralPolynomialModules

variable {F : Type} [Field F] [NumberField F]

private theorem fin_109 (y : F) :
    {v : HeightOneSpectrum (𝓞 F) | 1 < v.valuation F y}.Finite :=
  HeightOneSpectrum.Support.finite (𝓞 F) y

private theorem fin_111 {y : F} (hy : y ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F y < 1}.Finite :=
  (fin_109 y⁻¹).subset fun v wed_100 => by
    simp only [Set.mem_ofPred_eq, map_inv₀] at wed_100 ⊢
    exact one_lt_inv₀ ((Valuation.pos_iff _).2 hy) |>.2 wed_100

private theorem val_180 {v : HeightOneSpectrum (𝓞 F)} {y : F}
    (h : prime_exponent_1 v y ≠ 0) : v.valuation F y < 1 := by
  have hy : v.valuation F y ≠ 0 := fun hy => h (by simp [prime_exponent_1, hy])
  rw [← WithZero.exp_log hy, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  unfold prime_exponent_1 at h
  omega

private theorem val_121 {v : HeightOneSpectrum (𝓞 F)} {y : F}
    (h : relative_function_degree v y ≠ 0) : 1 < v.valuation F y := by
  have hy : v.valuation F y ≠ 0 := fun hy => h (by simp [relative_function_degree, hy])
  rw [← WithZero.exp_log hy, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  unfold relative_function_degree at h
  omega

private theorem val_137 {y : F} {T : Finset (HeightOneSpectrum (𝓞 F))}
    (hT : ∀ v, v.valuation F y < 1 → v ∈ T) :
    ∑ v ∈ T, (prime_exponent_1 v y : ℝ) * Real.log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * valuation_data_of_nat_units y := by
  rw [valuation_data_of_nat_units, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 finrank_pos.ne')]
  refine (finsum_eq_sum_of_support_subset _ fun v wed_100 => hT v ?_).symm
  exact val_180 (Nat.cast_ne_zero.1 (left_ne_zero_of_mul wed_100))

private theorem sum_102 {y : F} {T : Finset (HeightOneSpectrum (𝓞 F))}
    (hT : ∀ v, 1 < v.valuation F y → v ∈ T) :
    ∑ v ∈ T, (relative_function_degree v y : ℝ) * Real.log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * local_height y := by
  rw [local_height, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 finrank_pos.ne')]
  refine (finsum_eq_sum_of_support_subset _ fun v wed_100 => hT v ?_).symm
  exact val_121 (Nat.cast_ne_zero.1 (left_ne_zero_of_mul wed_100))

private noncomputable def loc_103 {M : ℕ} (v : HeightOneSpectrum (𝓞 F)) (p q : Fin M → F)
    (z w : F) : ℕ :=
  ∑ i, prime_exponent_1 v (z - p i) + relative_function_degree v z + ∑ i, prime_exponent_1 v (w - q i) + relative_function_degree v w

open scoped Classical in
private theorem loc_109 {M : ℕ} {p q : Fin M → F} (hM : 1 ≤ M)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (hlo_168 : ∀ v ∉ S, loc_104 v p q) {z w : F}
    (h_lt_49 : ∀ i, z ≠ p i) (hwq : ∀ i, w ≠ q i) (hsq : ∀ i, ∃ r : F, (z - p i) * (w - q i) = r ^ 2) :
    number_field_pair_height_1 (Finset.univ.image p) (Finset.univ.image q) z w ≤
      ((∑ i, ht (z - p i)) + ht z + (∑ i, ht (w - q i)) + ht w) / 2 + finite_prime_weight S := by
  have hz (i : Fin M) : z - p i ≠ 0 := sub_ne_zero.2 (h_lt_49 i)
  have hw (i : Fin M) : w - q i ≠ 0 := sub_ne_zero.2 (hwq i)
  have hL (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ Real.log (Ideal.absNorm v.asIdeal) :=
    Real.log_natCast_nonneg _
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have int_109 : {v : HeightOneSpectrum (𝓞 F) | 1 < v.valuation F z ∨ 1 < v.valuation F w ∨
      (∃ i, v.valuation F (z - p i) < 1) ∨ ∃ i, v.valuation F (w - q i) < 1}.Finite := by
    simp only [Set.ofPred_or, Set.ofPred_exists]
    exact (fin_109 z).union ((fin_109 w).union
      ((Set.finite_iUnion fun i => fin_111 (hz i)).union
        (Set.finite_iUnion fun i => fin_111 (hw i))))
  set T := int_109.toFinset
  have hne_109 : {v : HeightOneSpectrum (𝓞 F) | 1 < v.valuation F z ∨ 1 < v.valuation F w ∨
      (∃ a ∈ Finset.univ.image p, v.valuation F (z - a) < 1) ∨
        ∃ b ∈ Finset.univ.image q, v.valuation F (w - b) < 1} ⊆
      {v | 1 < v.valuation F z ∨ 1 < v.valuation F w ∨
        (∃ i, v.valuation F (z - p i) < 1) ∨ ∃ i, v.valuation F (w - q i) < 1} := by
    intro v wed_100
    simpa only [Set.mem_ofPred_eq, Finset.mem_image, Finset.mem_univ, true_and,
      exists_exists_eq_and] using wed_100
  have hK := int_109.subset hne_109
  have hlocal : ∀ v ∈ hK.toFinset, v ∉ S →
      Real.log (Ideal.absNorm v.asIdeal) ≤
        (loc_103 v p q z w : ℝ) * Real.log (Ideal.absNorm v.asIdeal) / 2 := by
    intro v h_loc_2970 h_mem_1658
    have h2 : (2 : ℝ) ≤ loc_103 v p q z w := by
      exact_mod_cast height_one_valuation_condition F M p q v z w hM (hlo_168 v h_mem_1658) h_lt_49 hwq hsq
        (hne_109 (hK.mem_toFinset.1 h_loc_2970))
    nlinarith [hL v]
  have h_loc_18314 : ∑ v ∈ hK.toFinset, Real.log (Ideal.absNorm v.asIdeal) ≤
      ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) +
        (∑ v ∈ T, (loc_103 v p q z w : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) / 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not hK.toFinset (· ∈ S), Finset.sum_div]
    refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg
      (fun v wed_100 => (Finset.mem_filter.1 wed_100).2) fun v _ _ => hL v) ?_
    refine (Finset.sum_le_sum fun v wed_100 => hlocal v (Finset.mem_filter.1 wed_100).1
      (Finset.mem_filter.1 wed_100).2).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
        fun v _ _ => div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hL v)) zero_le_two)
    intro v wed_100
    exact int_109.mem_toFinset.2 (hne_109 (hK.mem_toFinset.1 (Finset.mem_filter.1 wed_100).1))
  have hsplit : ∑ v ∈ T, (loc_103 v p q z w : ℝ) * Real.log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * (∑ i, valuation_data_of_nat_units (z - p i) + local_height z + ∑ i, valuation_data_of_nat_units (w - q i) +
        local_height w) := by
    simp only [loc_103, Nat.cast_add, Nat.cast_sum, add_mul, Finset.sum_mul,
      Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := T), Finset.sum_comm (s := T), mul_add, mul_add, mul_add,
      Finset.mul_sum, Finset.mul_sum]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i _ => val_137 fun v h => ?_)
      (sum_102 fun v h => ?_))
      (Finset.sum_congr rfl fun i _ => val_137 fun v h => ?_))
      (sum_102 fun v h => ?_)
    exacts [int_109.mem_toFinset.2 (Or.inr (Or.inr (Or.inl ⟨i, h⟩))), int_109.mem_toFinset.2 (Or.inl h),
      int_109.mem_toFinset.2 (Or.inr (Or.inr (Or.inr ⟨i, h⟩))), int_109.mem_toFinset.2 (Or.inr (Or.inl h))]
  have house_zero_2 : ∑ i, valuation_data_of_nat_units (z - p i) + local_height z + ∑ i, valuation_data_of_nat_units (w - q i) +
      local_height w ≤ ∑ i, ht (z - p i) + ht z + ∑ i, ht (w - q i) + ht w := by
    gcongr with i _ i _
    exacts [(local_field_condition_holds_2 F _).2 (hz i), (local_field_condition_holds_2 F z).1,
      (local_field_condition_holds_2 F _).2 (hw i), (local_field_condition_holds_2 F w).1]
  have hmul := mul_le_mul_of_nonneg_left house_zero_2 hd.le
  calc number_field_pair_height_1 (Finset.univ.image p) (Finset.univ.image q) z w
      = (∑ v ∈ hK.toFinset, Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F := by
        rw [← finsum_mem_eq_finite_toFinset_sum]
        rfl
    _ ≤ (finrank ℚ F * ((∑ i, ht (z - p i) + ht z + ∑ i, ht (w - q i) + ht w) / 2) +
          ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F := by
        gcongr
        linarith
    _ = _ := by
        rw [add_div, mul_div_cancel_left₀ _ hd.ne', finite_prime_weight]

private theorem degree_product_le_cubic (g : ℕ) :
    2 * (2 * g + 2 * g ^ 2) * (2 * g + 1) ≤ 1000 * g * g * g := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · simp
  · nlinarith [Nat.mul_le_mul hg hg]

open scoped Classical in
theorem ded_101 : fin_106 := by
  intro G G' hG h_loc_24408 g F _ _ M p q hM hMg hp hq hpg h_loc_9598 z w h_lt_49 hwq hsq
  set Y : Finset F := Finset.univ.image p ∪ Finset.univ.image q ∪
    Finset.univ.image (fun weighted_polynomial_degree : Fin M × Fin M => p weighted_polynomial_degree.1 - p weighted_polynomial_degree.2) ∪
    Finset.univ.image (fun weighted_polynomial_degree : Fin M × Fin M => q weighted_polynomial_degree.1 - q weighted_polynomial_degree.2) with hY
  have exh_100 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
  have h_loc_19600 : ∀ y ∈ Y, ht y ≤ 2 * g + 1 := by
    intro y hy
    simp only [hY, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Prod.exists] at hy
    rcases hy with ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, j, rfl⟩) | ⟨i, j, rfl⟩
    · linarith [hpg i, ht_nonneg_of_number_field (p i)]
    · linarith [h_loc_9598 i, ht_nonneg_of_number_field (q i)]
    · linarith [height_sub_le_1 (p i) (p j), hpg i, hpg j]
    · linarith [height_sub_le_1 (q i) (q j), h_loc_9598 i, h_loc_9598 j]
  obtain ⟨S, hS, hunit⟩ := h_loc_24408 F Y (2 * g + 1) h_loc_19600
  have com_102 {y : F} (hy : y ∈ Y) {v : HeightOneSpectrum (𝓞 F)} (wed_100 : v ∉ S) :
      v.valuation F y ≤ 1 := by
    rcases eq_or_ne y 0 with rfl | hy0
    · simp
    · exact (hunit v wed_100 y hy hy0).le
  have hsep : ∀ v ∉ S, loc_104 v p q := fun v wed_100 =>
    ⟨fun i => com_102 (by simp [hY]) wed_100, fun i => com_102 (by simp [hY]) wed_100,
      fun i j hij => hunit v wed_100 _ (by simp only [hY, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and, Prod.exists]; exact Or.inl (Or.inr ⟨i, j, rfl⟩))
        (sub_ne_zero.2 (hp.ne hij)),
      fun i j hij => hunit v wed_100 _ (by simp only [hY, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and, Prod.exists]; exact Or.inr ⟨i, j, rfl⟩)
        (sub_ne_zero.2 (hq.ne hij))⟩
  have hcard : Y.card ≤ 2 * g + 2 * g ^ 2 := by
    have h1 := Finset.card_union_le (Finset.univ.image p ∪ Finset.univ.image q ∪
      Finset.univ.image (fun weighted_polynomial_degree : Fin M × Fin M => p weighted_polynomial_degree.1 - p weighted_polynomial_degree.2))
      (Finset.univ.image (fun weighted_polynomial_degree : Fin M × Fin M => q weighted_polynomial_degree.1 - q weighted_polynomial_degree.2))
    have h2 := Finset.card_union_le (Finset.univ.image p ∪ Finset.univ.image q)
      (Finset.univ.image (fun weighted_polynomial_degree : Fin M × Fin M => p weighted_polynomial_degree.1 - p weighted_polynomial_degree.2))
    have h3 := Finset.card_union_le (Finset.univ.image p) (Finset.univ.image q)
    have hp' := (Finset.card_image_le (s := Finset.univ) (f := p)).trans_eq (Finset.card_fin M)
    have hq' := (Finset.card_image_le (s := Finset.univ) (f := q)).trans_eq (Finset.card_fin M)
    have hpp : (Finset.univ.image fun weighted_polynomial_degree : Fin M × Fin M => p weighted_polynomial_degree.1 - p weighted_polynomial_degree.2).card ≤ M * M :=
      Finset.card_image_le.trans (by simp)
    have hlo_172 : (Finset.univ.image fun weighted_polynomial_degree : Fin M × Fin M => q weighted_polynomial_degree.1 - q weighted_polynomial_degree.2).card ≤ M * M :=
      Finset.card_image_le.trans (by simp)
    have h_loc_10984 : M * M ≤ g ^ 2 := by nlinarith
    rw [hY]
    omega
  have hG' : 2 * (2 * g + 2 * g ^ 2) * (2 * g + 1) ≤ G' g := by
    have h2 := hG.1.thousand_le_majorant g
    have hg2 : g ≤ G^[2] g := hG.1.le_iterate_of_growth 2 g
    have h3 := hG.1.mat_101 h2 hg2
    have h4 := hG.1.mat_101 h3 (hG.1.le_iterate_of_growth 3 g)
    have h5 := hG.1.mat_101 h4 (hG.1.le_iterate_of_growth 4 g)
    exact (degree_product_le_cubic g).trans (hG.le h5 (by norm_num))
  have h_loc_22808 : finite_prime_weight S ≤ G' g := by
    refine hS.trans (le_trans ?_ (Nat.cast_le.2 hG'))
    push_cast
    gcongr
    exact_mod_cast hcard
  exact (loc_109 hM S hsep h_lt_49 hwq hsq).trans (by linarith)

end Corollaries_1.NumberFieldPolynomials_4
