import P.ResidueBasisLifts_M35447
import P.ValuationEqExpNegOrder_M32220

namespace w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle.AdjoinedPolynomialGenerators

open w_arith.IntermediateFieldIndependence_2 w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle

theorem mem_weighted_triangle_iff {a b : ℕ} {p : ℕ × ℕ} :
    p ∈ rank_preserving_evaluation_bound a b ↔ (p.1 < b + 1 ∧ p.2 < a) ∧ a * p.1 + b * p.2 ≤ a * b := by
  simp [rank_preserving_evaluation_bound, Finset.mem_filter, Finset.mem_product]

theorem right_endpoint_mem {a b : ℕ} (ha : 0 < a) : (b, 0) ∈ rank_preserving_evaluation_bound a b := by
  rw [mem_weighted_triangle_iff]
  exact ⟨⟨Nat.lt_succ_self b, ha⟩, by simp⟩

theorem min_weight_lt_of_neg {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {p : ℕ × ℕ} (hp : p ∈ rank_preserving_evaluation_bound a b) (eva_108 : p ≠ (b, 0)) {v w : ℤ} (wed_100 : v < 0) :
    min ((a : ℤ) * w) ((b : ℤ) * v) < (p.1 : ℤ) * v + (p.2 : ℤ) * w := by
  obtain ⟨⟨-, hj⟩, hw⟩ := mem_weighted_triangle_iff.mp hp
  obtain ⟨i, j⟩ := p
  simp only at hj hw ⊢
  have hlt : a * i + b * j < a * b := by
    rcases lt_or_eq_of_le hw with h | h
    · exact h
    exfalso
    have hdvd : a ∣ b * j := ⟨b - i, by rw [Nat.mul_sub, ← h]; omega⟩
    have hj0 : j = 0 := Nat.eq_zero_of_dvd_of_lt (hab.dvd_of_dvd_mul_left hdvd) hj
    subst hj0
    have : i = b := by
      simp only [mul_zero, add_zero] at h
      exact Nat.eq_of_mul_eq_mul_left ha h
    exact eva_108 (by rw [this])
  have hlt' : (a : ℤ) * i + b * j < a * b := by exact_mod_cast hlt
  set M := min ((a : ℤ) * w) ((b : ℤ) * v) with hM
  have h1 : M ≤ a * w := min_le_left _ _
  have h2 : M ≤ b * v := min_le_right _ _
  have hbv : (b : ℤ) * v < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast hb) wed_100
  have first_period_eq : M < 0 := lt_of_le_of_lt h2 hbv
  have e1 : ((a : ℤ) * i) * M ≤ ((a : ℤ) * i) * (b * v) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have e2 : ((b : ℤ) * j) * M ≤ ((b : ℤ) * j) * (a * w) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have spe_100 : ((a : ℤ) * b) * M < ((a : ℤ) * i + b * j) * M := mul_lt_mul_of_neg_right hlt' first_period_eq
  have h_loc_2765 : (0 : ℤ) < a * b := by positivity
  by_contra hcon
  have h_le_4739 := not_lt.mp hcon
  nlinarith

theorem weight_lt_of_nonneg_neg {a b : ℕ} {p : ℕ × ℕ} (hp : p ∈ rank_preserving_evaluation_bound a b) {v w : ℤ}
    (wed_100 : 0 ≤ v) (hw : w < 0) : (a : ℤ) * w < (p.1 : ℤ) * v + (p.2 : ℤ) * w := by
  have hj : (p.2 : ℤ) < a := by exact_mod_cast (mem_weighted_triangle_iff.mp hp).1.2
  have hi : (0 : ℤ) ≤ (p.1 : ℤ) * v := mul_nonneg (by positivity) wed_100
  nlinarith

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

theorem ord_pow_2 (hM : intermediate_field_polynomial_condition_52) (P : Place_1 k F) {y : F} {j : ℕ} (h : y ≠ 0 ∨ j = 0) :
    P.valuation_pow_degree_le_of_total_degree_le (y ^ j) = j * P.valuation_pow_degree_le_of_total_degree_le y := by
  rcases h with h | h
  · exact P.valuation_exponent_pow hM h j
  · subst h
    simp [P.neighborhood_condition_prod hM]

theorem local_bound_scalar_mul_monomial (hM : intermediate_field_polynomial_condition_52) (hC : place_order_of_nonzero_constant_eq_zero) (P : Place_1 k F) {x y : F} (hx : x ≠ 0)
    (c : k) (i j : ℕ) {n : ℤ} (hn : (y ≠ 0 ∨ j = 0) → n ≤ i * P.valuation_pow_degree_le_of_total_degree_le x + j * P.valuation_pow_degree_le_of_total_degree_le y) :
    P.finrank_le_sum_local_contributions n (algebraMap k F c * x ^ i * y ^ j) := by
  by_cases hc : c = 0
  · exact Or.inl (by simp [hc])
  by_cases hy : y = 0 ∧ j ≠ 0
  · exact Or.inl (by simp [hy.1, zero_pow hy.2])
  have h' : y ≠ 0 ∨ j = 0 := by tauto
  have h_loc_23498 : y ^ j ≠ 0 := by
    rcases h' with h' | h'
    · exact pow_ne_zero j h'
    · simp [h']
  refine Or.inr ?_
  rw [mul_assoc, P.valuation_mul_constant hM hC hc, hM k F P _ _ (pow_ne_zero i hx) h_loc_23498,
    P.valuation_exponent_pow hM hx, ord_pow_2 hM P h']
  exact hn h'

theorem add_ne_zero_of_order_lt (hM : intermediate_field_polynomial_condition_52) (P : Place_1 k F) {u s : F} (hu : u ≠ 0)
    (hs : P.finrank_le_sum_local_contributions (P.valuation_pow_degree_le_of_total_degree_le u + 1) s) : u + s ≠ 0 := by
  intro h
  have hus : u = -s := eq_neg_of_add_eq_zero_left h
  have := P.local_bound_neg hM hs
  rw [← hus] at this
  have := (P.filtration_iff_le_valuation hu).mp this
  omega

variable {a b : ℕ} {c : ℕ × ℕ → k}

omit [IsCurveFunctionField k F] in
theorem bivariate_evaluation_expansion (x y : F) :
    MvPolynomial.aeval ![x, y] (energy_gap_le_perturbed_norm_sq a b c) =
      y ^ a + ∑ p ∈ rank_preserving_evaluation_bound a b, algebraMap k F (c p) * x ^ p.1 * y ^ p.2 := by
  simp [energy_gap_le_perturbed_norm_sq, map_sum]

theorem order_of_relation_at_pole (h : Bou_101) (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hc : c (b, 0) ≠ 0) {x y : F} (hx : x ≠ 0)
    (heq : y ^ a + ∑ p ∈ rank_preserving_evaluation_bound a b, algebraMap k F (c p) * x ^ p.1 * y ^ p.2 = 0)
    (P : Place_1 k F) (hP : P.valuation_pow_degree_le_of_total_degree_le x < 0) : (a : ℤ) * P.valuation_pow_degree_le_of_total_degree_le y = b * P.valuation_pow_degree_le_of_total_degree_le x := by
  have hM := h.intermediate_field_polynomial_condition_holds_6
  have hC := h.field_algebra_condition
  have hA := h.to_add_valuation_1
  by_contra eva_108
  rw [← Finset.add_sum_erase _ _ (right_endpoint_mem ha), pow_zero, mul_one] at heq
  dsimp only at heq
  set T := ∑ p ∈ (rank_preserving_evaluation_bound a b).erase (b, 0), algebraMap k F (c p) * x ^ p.1 * y ^ p.2 with hT
  have h_loc_8039 : P.finrank_le_sum_local_contributions (min ((a : ℤ) * P.valuation_pow_degree_le_of_total_degree_le y) ((b : ℤ) * P.valuation_pow_degree_le_of_total_degree_le x) + 1) T := by
    refine P.local_bound_sum hA _ _ _ fun p hp => local_bound_scalar_mul_monomial hM hC P hx _ _ _ fun _ => ?_
    exact min_weight_lt_of_neg ha hb hab (Finset.mem_of_mem_erase hp)
      (Finset.ne_of_mem_erase hp) hP
  have hcx : algebraMap k F (c (b, 0)) * x ^ b ≠ 0 :=
    mul_ne_zero ((map_ne_zero _).mpr hc) (pow_ne_zero _ hx)
  have h_loc_23202 : P.valuation_pow_degree_le_of_total_degree_le (algebraMap k F (c (b, 0)) * x ^ b) = b * P.valuation_pow_degree_le_of_total_degree_le x := by
    rw [P.valuation_mul_constant hM hC hc, P.valuation_exponent_pow hM hx]
  rcases lt_or_gt_of_ne eva_108 with hlt | hlt
  ·
    have hy : y ≠ 0 := by
      rintro rfl
      have := P.valuation_eq_exp_neg_order
      rw [this] at hlt
      have : (b : ℤ) * P.valuation_pow_degree_le_of_total_degree_le x < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast hb) hP
      omega
    have hya : P.valuation_pow_degree_le_of_total_degree_le (y ^ a) = a * P.valuation_pow_degree_le_of_total_degree_le y := P.valuation_exponent_pow hM hy a
    refine add_ne_zero_of_order_lt hM P (u := y ^ a) (s := algebraMap k F (c (b, 0)) * x ^ b + T)
      (pow_ne_zero a hy) ?_ (by linear_combination heq)
    rw [hya]
    refine hA k F P _ _ _ (Or.inr (by rw [h_loc_23202]; omega)) ?_
    rwa [min_eq_left hlt.le] at h_loc_8039
  ·
    refine add_ne_zero_of_order_lt hM P (s := y ^ a + T) hcx ?_ (by linear_combination heq)
    rw [h_loc_23202]
    refine hA k F P _ _ _ ?_ ?_
    · by_cases hy : y = 0
      · exact Or.inl (by simp [hy, ha.ne'])
      · exact Or.inr (by rw [P.valuation_exponent_pow hM hy]; omega)
    · rwa [min_eq_right hlt.le] at h_loc_8039

theorem regular_of_order_nonneg (h : Bou_101) {x y : F} (hx : x ≠ 0)
    (heq : y ^ a + ∑ p ∈ rank_preserving_evaluation_bound a b, algebraMap k F (c p) * x ^ p.1 * y ^ p.2 = 0)
    (P : Place_1 k F) (hP : 0 ≤ P.valuation_pow_degree_le_of_total_degree_le x) : P.finrank_le_sum_local_contributions 0 y := by
  have hM := h.intermediate_field_polynomial_condition_holds_6
  by_cases hy : y = 0
  · exact Or.inl hy
  refine Or.inr (not_lt.mp fun hw => add_ne_zero_of_order_lt hM P (pow_ne_zero a hy) ?_ heq)
  rw [P.valuation_exponent_pow hM hy]
  refine P.local_bound_sum h.to_add_valuation_1 _ _ _ fun p hp => local_bound_scalar_mul_monomial hM h.field_algebra_condition P hx _ _ _ fun _ => ?_
  have := weight_lt_of_nonneg_neg hp hP hw
  omega

end w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle.AdjoinedPolynomialGenerators
