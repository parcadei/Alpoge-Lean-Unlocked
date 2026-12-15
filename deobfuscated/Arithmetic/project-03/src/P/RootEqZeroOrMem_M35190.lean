module
public import P.SquareCornerBounds_M12944

@[expose] public section

namespace w_arith.V.number_field_polynomial_2

variable {Ω : Type} [Field Ω] [CharZero Ω] {O : ValuationSubring Ω} {n : ℕ}

omit [CharZero Ω] in
private theorem valuation_add_lt_one_1 {a b : Ω} (ha : O.valuation a < 1) (hb : O.valuation b < 1) :
    O.valuation (a + b) < 1 :=
  Valuation.map_add_lt _ ha hb

omit [CharZero Ω] in
private theorem valuation_aeval_sub_lt_one {a b : Ω} (ha : O.valuation a < 1) (hb : O.valuation b < 1) :
    O.valuation (a - b) < 1 :=
  (Valuation.map_sub _ a b).trans_lt (max_lt ha hb)

omit [CharZero Ω] in
private theorem valuation_mul_lt_one_of_mem_2 {a b : Ω} (ha : O.valuation a ≤ 1) (hb : O.valuation b < 1) :
    O.valuation (a * b) < 1 := by
  rw [map_mul]
  exact (mul_le_of_le_one_left' ha).trans_lt hb

omit [CharZero Ω] in
private theorem unit_chart_member_ne_zero (𝒲 : ValuationUnitChart O n) {y : Ω} (hy : y ∈ 𝒲.H) : y ≠ 0 :=
  fun h => 𝒲.ne_zero (h ▸ hy)

private theorem logarithmic_derivative_product_error (𝒲 : ValuationUnitChart O n) (D : Derivation ℚ Ω Ω) {y y' : Ω} (hy : y ∈ 𝒲.H)
    (hy' : y' ∈ 𝒲.H) :
    O.valuation ((D (y * y') / (y * y') - 𝒲.ch (y * y')) - (D y / y - 𝒲.ch y) -
      (D y' / y' - 𝒲.ch y')) < 1 := by
  have h0 := unit_chart_member_ne_zero 𝒲 hy
  have h_loc_23187 := unit_chart_member_ne_zero 𝒲 hy'
  have key : (D (y * y') / (y * y') - 𝒲.ch (y * y')) - (D y / y - 𝒲.ch y) -
      (D y' / y' - 𝒲.ch y') = -(𝒲.ch (y * y') - 𝒲.ch y - 𝒲.ch y') := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [key, Valuation.map_neg]
  exact (𝒲.mul y hy y' hy').2

private theorem valuation_product_congruence (𝒲 : ValuationUnitChart O n) (D : Derivation ℚ Ω Ω) {y y' : Ω} (hy : 𝒲.SquareCornerBounds D y)
    (hy' : 𝒲.SquareCornerBounds D y') : 𝒲.SquareCornerBounds D (y * y') := by
  unfold ValuationUnitChart.SquareCornerBounds at *
  rcases hy with rfl | ⟨h_loc_3987, hy⟩
  · exact Or.inl (zero_mul _)
  rcases hy' with rfl | ⟨h_loc_2145, hy'⟩
  · exact Or.inl (mul_zero _)
  refine Or.inr ⟨(𝒲.mul y h_loc_3987 y' h_loc_2145).1, ?_⟩
  have h := valuation_add_lt_one_1 (valuation_add_lt_one_1 (logarithmic_derivative_product_error 𝒲 D h_loc_3987 h_loc_2145) hy) hy'
  convert h using 2
  ring

private theorem square_corner_bounds_inv (𝒲 : ValuationUnitChart O n) (D : Derivation ℚ Ω Ω) {y : Ω} (hy : 𝒲.SquareCornerBounds D y) :
    𝒲.SquareCornerBounds D y⁻¹ := by
  unfold ValuationUnitChart.SquareCornerBounds at *
  rcases hy with rfl | ⟨h_loc_3987, hy⟩
  · exact Or.inl inv_zero
  have hinv := 𝒲.inv y h_loc_3987
  refine Or.inr ⟨hinv, ?_⟩
  have h1 := logarithmic_derivative_product_error 𝒲 D h_loc_3987 hinv
  rw [mul_inv_cancel₀ (unit_chart_member_ne_zero 𝒲 h_loc_3987), Derivation.map_one_eq_zero, zero_div,
    zero_sub] at h1
  have hn := (Valuation.map_neg O.valuation _).trans_lt h1
  have bounded_field_representation_one : O.valuation (𝒲.ch 1) < 1 := (𝒲.unit 1 (map_one _)).2
  convert valuation_aeval_sub_lt_one (valuation_aeval_sub_lt_one hn hy) bounded_field_representation_one using 2
  ring

omit [CharZero Ω] in
private theorem valuation_mul_character_sub_lt_one (𝒲 : ValuationUnitChart O n) {z s : Ω} (hz : z ∈ 𝒲.H) (hs : s ∈ 𝒲.H)
    (hle : O.valuation (z / s) ≤ 1) : O.valuation (z / s * (𝒲.ch z - 𝒲.ch s)) < 1 := by
  rcases hle.lt_or_eq with h | h
  · rw [mul_comm]
    refine valuation_mul_lt_one_of_mem_2 ?_ h
    exact (Valuation.map_sub _ _ _).trans (max_le ((O.valuation_le_one_iff _).2
      (𝒲.integral z hz)) ((O.valuation_le_one_iff _).2 (𝒲.integral s hs)))
  · obtain ⟨hq, hch⟩ := 𝒲.unit (z / s) h
    have hm := (𝒲.mul s hs (z / s) hq).2
    have log_height_le_of_size_bound : s * (z / s) = z := by field_simp [unit_chart_member_ne_zero 𝒲 hs]
    rw [log_height_le_of_size_bound] at hm
    refine valuation_mul_lt_one_of_mem_2 h.le ?_
    convert valuation_add_lt_one_1 hm hch using 2
    ring

private theorem square_corner_bounds_add (𝒲 : ValuationUnitChart O n) (D : Derivation ℚ Ω Ω) {y y' : Ω} (hy : 𝒲.SquareCornerBounds D y)
    (hy' : 𝒲.SquareCornerBounds D y') (hs : y + y' ∈ 𝒲.H)
    (hle : O.valuation y ≤ O.valuation (y + y')) : 𝒲.SquareCornerBounds D (y + y') := by
  unfold ValuationUnitChart.SquareCornerBounds at *
  rcases hy with rfl | ⟨h_loc_3987, hy⟩
  · simpa using hy'
  rcases hy' with rfl | ⟨h_loc_2145, hy'⟩
  · simpa using Or.inr (a := y = 0) ⟨h_loc_3987, hy⟩
  refine Or.inr ⟨hs, ?_⟩
  have h0 := unit_chart_member_ne_zero 𝒲 h_loc_3987
  have h_loc_23187 := unit_chart_member_ne_zero 𝒲 h_loc_2145
  have hs0 := unit_chart_member_ne_zero 𝒲 hs
  have hvs : O.valuation (y + y') ≠ 0 := (Valuation.ne_zero_iff _).2 hs0
  have ht : O.valuation (y / (y + y')) ≤ 1 := by
    have h2 : O.valuation (y / (y + y')) * O.valuation (y + y') = O.valuation y := by
      rw [← map_mul, div_mul_cancel₀ _ hs0]
    by_contra hc
    replace hc := not_le.1 hc
    have h3 : 1 * O.valuation (y + y') < O.valuation (y / (y + y')) * O.valuation (y + y') :=
      mul_lt_mul_of_pos_right hc (zero_lt_iff.2 hvs)
    rw [one_mul, h2] at h3
    exact absurd hle (not_le.2 h3)
  have ht' : O.valuation (y' / (y + y')) ≤ 1 := by
    have h4 : y' / (y + y') = 1 - y / (y + y') := by field_simp; ring
    rw [h4]
    exact (Valuation.map_sub _ _ _).trans (max_le (map_one _).le ht)
  have e1 := valuation_mul_lt_one_of_mem_2 ht hy
  have e2 := valuation_mul_lt_one_of_mem_2 ht' hy'
  have bracket_quadratic_form_le := valuation_mul_character_sub_lt_one 𝒲 h_loc_3987 hs ht
  have definable_formula_exists_arrays := valuation_mul_character_sub_lt_one 𝒲 h_loc_2145 hs ht'
  have key : D (y + y') / (y + y') - 𝒲.ch (y + y') =
      y / (y + y') * (D y / y - 𝒲.ch y) + y' / (y + y') * (D y' / y' - 𝒲.ch y') +
      (y / (y + y') * (𝒲.ch y - 𝒲.ch (y + y')) +
        y' / (y + y') * (𝒲.ch y' - 𝒲.ch (y + y'))) := by
    rw [map_add]
    field_simp
    ring
  rw [key]
  exact valuation_add_lt_one_1 (valuation_add_lt_one_1 e1 e2) (valuation_add_lt_one_1 bracket_quadratic_form_le definable_formula_exists_arrays)

private theorem log_derivative_power_error (𝒲 : ValuationUnitChart O n) (D : Derivation ℚ Ω Ω) {y : Ω} (hy : y ∈ 𝒲.H)
    (k : ℕ) : y ^ (k + 1) ∈ 𝒲.H ∧ O.valuation ((D (y ^ (k + 1)) / y ^ (k + 1) -
      𝒲.ch (y ^ (k + 1))) - ((k + 1 : ℕ) : Ω) * (D y / y - 𝒲.ch y)) < 1 := by
  induction k with
  | zero => simp [hy]
  | succ k ih =>
    obtain ⟨hk, he⟩ := ih
    have hm := 𝒲.mul (y ^ (k + 1)) hk y hy
    rw [← pow_succ] at hm
    refine ⟨hm.1, ?_⟩
    have hd := logarithmic_derivative_product_error 𝒲 D hk hy
    rw [← pow_succ] at hd
    convert valuation_add_lt_one_1 hd he using 2
    push_cast
    ring

private theorem square_corner_bound_shift (𝒲 : ValuationUnitChart O n) (D : Derivation ℚ Ω Ω) (y : Ω) (j : ℕ) (hj : 0 < j)
    (hjn : j ≤ n) (h_loc_19040 : 𝒲.SquareCornerBounds D (y ^ j)) : 𝒲.SquareCornerBounds D y := by
  unfold ValuationUnitChart.SquareCornerBounds at *
  rcases h_loc_19040 with h | ⟨hH, he⟩
  · exact Or.inl ((pow_eq_zero_iff hj.ne').1 h)
  have h_loc_3987 := 𝒲.root y j hj hjn hH
  refine Or.inr ⟨h_loc_3987, ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hp := (log_derivative_power_error 𝒲 D h_loc_3987 k).2
  have wed_100 : O.valuation (((k + 1 : ℕ) : Ω) * (D y / y - 𝒲.ch y)) < 1 := by
    convert valuation_aeval_sub_lt_one he hp using 2
    ring
  rwa [map_mul, 𝒲.nat (k + 1) hj hjn, one_mul] at wed_100

private theorem valuation_derivation_error_lt_one (𝒲 : ValuationUnitChart O n) (D : Derivation ℚ Ω Ω) (y : Ω)
    (hy : y ∈ 𝒲.H) (h_mem_1530 : y ∈ O) : O.valuation (D y - y * (D y / y - 𝒲.ch y)) < 1 := by
  have h0 := unit_chart_member_ne_zero 𝒲 hy
  have key : D y - y * (D y / y - 𝒲.ch y) = y * 𝒲.ch y := by
    rw [mul_sub, mul_div_cancel₀ _ h0]
    ring
  rw [key]
  by_cases hu : O.valuation y = 1
  · exact valuation_mul_lt_one_of_mem_2 hu.le (𝒲.unit y hu).2
  · have hlt : O.valuation y < 1 := lt_of_le_of_ne ((O.valuation_le_one_iff _).2 h_mem_1530) hu
    rw [mul_comm]
    exact valuation_mul_lt_one_of_mem_2 ((O.valuation_le_one_iff _).2 (𝒲.integral y hy)) hlt

omit [CharZero Ω] in
private theorem exists_lower_term_equal_valuation {g : Polynomial Ω} {y : Ω} (hg : g ≠ 0) (hy : y ≠ 0)
    (scaled_root_bound : g.eval y = 0) : ∃ i ∈ g.support, ∃ j ∈ g.support, j < i ∧
      O.valuation (g.coeff i * y ^ i) = O.valuation (g.coeff j * y ^ j) := by
  obtain ⟨k₀, hk₀, hmax⟩ := g.support.exists_max_image
    (fun k => O.valuation (g.coeff k * y ^ k)) (Polynomial.support_nonempty.2 hg)
  by_contra eva_108
  push Not at eva_108
  have hlt : ∀ k ∈ g.support.erase k₀,
      O.valuation (g.coeff k * y ^ k) < O.valuation (g.coeff k₀ * y ^ k₀) := by
    intro k hk
    obtain ⟨hne', hk⟩ := Finset.mem_erase.1 hk
    refine lt_of_le_of_ne (hmax k hk) ?_
    rcases lt_or_gt_of_ne hne' with h | h
    · exact (eva_108 k₀ hk₀ k hk h).symm
    · exact eva_108 k hk k₀ hk₀ h
  have hpos : O.valuation (g.coeff k₀ * y ^ k₀) ≠ 0 :=
    (Valuation.ne_zero_iff _).2
      (mul_ne_zero (Polynomial.mem_support_iff.1 hk₀) (pow_ne_zero _ hy))
  have hsum : g.coeff k₀ * y ^ k₀ + ∑ k ∈ g.support.erase k₀, g.coeff k * y ^ k = 0 := by
    rw [Finset.add_sum_erase _ (fun k => g.coeff k * y ^ k) hk₀, ← scaled_root_bound,
      Polynomial.eval_eq_sum, Polynomial.sum_def]
  have h_mem_588 := Valuation.map_sum_lt _ hpos hlt
  rw [eq_neg_of_add_eq_zero_left hsum, Valuation.map_neg] at hpos
  rw [eq_neg_of_add_eq_zero_left hsum, Valuation.map_neg] at h_mem_588
  exact lt_irrefl _ h_mem_588

omit [CharZero Ω] in
private theorem mem_subgroup_of_equal_term_valuations (𝒲 : ValuationUnitChart O n) {y ci exists_alg_equiv_of_fixed_values : Ω} {i j : ℕ} (hy : y ≠ 0)
    (hi : ci ∈ 𝒲.H) (hj : exists_alg_equiv_of_fixed_values ∈ 𝒲.H) (hji : j < i) (combine_arithmetic_bounds : i ≤ n)
    (heq : O.valuation (ci * y ^ i) = O.valuation (exists_alg_equiv_of_fixed_values * y ^ j)) : y ∈ 𝒲.H := by
  have h_loc_25153 := unit_chart_member_ne_zero 𝒲 hj
  have h_loc_6609 := unit_chart_member_ne_zero 𝒲 hi
  have hsplit : y ^ i = y ^ (i - j) * y ^ j := by rw [← pow_add, Nat.sub_add_cancel hji.le]
  have hu : O.valuation (y ^ (i - j) * ci / exists_alg_equiv_of_fixed_values) = 1 := by
    have eva_108 : O.valuation (exists_alg_equiv_of_fixed_values * y ^ j) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (mul_ne_zero h_loc_25153 (pow_ne_zero _ hy))
    have h1 : y ^ (i - j) * ci / exists_alg_equiv_of_fixed_values * (exists_alg_equiv_of_fixed_values * y ^ j) = ci * y ^ i := by
      rw [hsplit]
      field_simp
    have h2 := congrArg O.valuation h1
    rw [map_mul, heq] at h2
    exact mul_right_cancel₀ eva_108 (h2.trans (one_mul _).symm)
  obtain ⟨huH, -⟩ := 𝒲.unit _ hu
  have ten_101 : y ^ (i - j) ∈ 𝒲.H := by
    have h5 : y ^ (i - j) = y ^ (i - j) * ci / exists_alg_equiv_of_fixed_values * (exists_alg_equiv_of_fixed_values * ci⁻¹) := by field_simp
    rw [h5]
    exact (𝒲.mul _ huH _ (𝒲.mul _ hj _ (𝒲.inv _ hi)).1).1
  exact 𝒲.root y (i - j) (Nat.sub_pos_of_lt hji) ((Nat.sub_le _ _).trans combine_arithmetic_bounds) ten_101

omit [CharZero Ω] in
private theorem root_eq_zero_or_mem (𝒲 : ValuationUnitChart O n) (g : Polynomial Ω) (y : Ω) (hg : g ≠ 0)
    (exists_weighted_homogeneous_monic_relation : g.natDegree ≤ n) (h_loc_16179 : ∀ k, g.coeff k = 0 ∨ g.coeff k ∈ 𝒲.H)
    (scaled_root_bound : g.eval y = 0) : y = 0 ∨ y ∈ 𝒲.H := by
  by_cases hy : y = 0
  · exact Or.inl hy
  right
  obtain ⟨i, hi, j, hj, hji, heq⟩ := exists_lower_term_equal_valuation (O := O) hg hy scaled_root_bound
  have mem : ∀ k ∈ g.support, g.coeff k ∈ 𝒲.H :=
    fun k hk => (h_loc_16179 k).resolve_left (Polynomial.mem_support_iff.1 hk)
  exact mem_subgroup_of_equal_term_valuations 𝒲 hy (mem i hi) (mem j hj) hji
    ((Polynomial.le_natDegree_of_mem_supp i hi).trans exists_weighted_homogeneous_monic_relation) heq

theorem absolute_valuation_condition_holds_1 : square_corner_absolute_valuation_condition := by
  intro Ω _ _ O n 𝒲 D
  exact ⟨fun y y' hy hy' => ⟨valuation_product_congruence 𝒲 D hy hy', square_corner_bounds_inv 𝒲 D hy,
      fun hs hle => square_corner_bounds_add 𝒲 D hy hy' hs hle⟩,
    square_corner_bound_shift 𝒲 D, valuation_derivation_error_lt_one 𝒲 D, root_eq_zero_or_mem 𝒲⟩

end w_arith.V.number_field_polynomial_2
