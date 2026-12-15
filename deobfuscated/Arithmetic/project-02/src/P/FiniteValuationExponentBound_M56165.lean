import P.ExistsRationalShiftDiagonal_M83051

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

private lemma valuation_exponent_one (hC : place_order_of_nonzero_constant_eq_zero) (P : Place_1 k F) : P.valuation_pow_degree_le_of_total_degree_le (1 : F) = 0 := by
  simpa using hC k F P 1 one_ne_zero

private lemma valuation_exponent_inv_2 (hM : intermediate_field_polynomial_condition_52) (hC : place_order_of_nonzero_constant_eq_zero) (P : Place_1 k F) {a : F} (ha : a ≠ 0) :
    P.valuation_pow_degree_le_of_total_degree_le a⁻¹ = -P.valuation_pow_degree_le_of_total_degree_le a := by
  have h := hM k F P a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, valuation_exponent_one hC P] at h
  omega

private lemma valuation_exponent_neg (hM : intermediate_field_polynomial_condition_52) (hC : place_order_of_nonzero_constant_eq_zero) (P : Place_1 k F) {a : F} (ha : a ≠ 0) :
    P.valuation_pow_degree_le_of_total_degree_le (-a) = P.valuation_pow_degree_le_of_total_degree_le a := by
  have h1 : P.valuation_pow_degree_le_of_total_degree_le (algebraMap k F (-1)) = 0 := hC k F P (-1) (neg_ne_zero.2 one_ne_zero)
  have h := hM k F P (algebraMap k F (-1)) a (by simp) ha
  rw [h1, zero_add] at h
  simpa using h

private lemma valuation_exponent_pow_1 (hM : intermediate_field_polynomial_condition_52) (hC : place_order_of_nonzero_constant_eq_zero) (P : Place_1 k F) {z : F} (hz : z ≠ 0)
    (n : ℕ) : P.valuation_pow_degree_le_of_total_degree_le (z ^ n) = n * P.valuation_pow_degree_le_of_total_degree_le z := by
  induction n with
  | zero => simp [valuation_exponent_one hC P]
  | succ n ih =>
    rw [pow_succ, hM k F P _ _ (pow_ne_zero _ hz) hz, ih]
    push_cast
    ring

private lemma order_add_of_order_lt_1 (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero) (P : Place_1 k F)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (h : P.valuation_pow_degree_le_of_total_degree_le a < P.valuation_pow_degree_le_of_total_degree_le b) :
    a + b ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le (a + b) = P.valuation_pow_degree_le_of_total_degree_le a := by
  have hnb := valuation_exponent_neg hM hC P hb
  have hs : P.finrank_le_sum_local_contributions (P.valuation_pow_degree_le_of_total_degree_le a) (a + b) := hA k F P _ a b (Or.inr le_rfl) (Or.inr h.le)
  have hab : a + b ≠ 0 := by
    intro h0
    have : a = -b := eq_neg_of_add_eq_zero_left h0
    rw [this, hnb] at h
    exact lt_irrefl _ h
  refine ⟨hab, ?_⟩
  rcases hs with h0 | hle
  · exact absurd h0 hab
  by_contra eva_108
  have hlt : P.valuation_pow_degree_le_of_total_degree_le a + 1 ≤ P.valuation_pow_degree_le_of_total_degree_le (a + b) := by omega
  have hsum : P.finrank_le_sum_local_contributions (P.valuation_pow_degree_le_of_total_degree_le a + 1) (a + b + -b) :=
    hA k F P _ _ _ (Or.inr hlt) (Or.inr (by rw [hnb]; omega))
  rcases hsum with h0 | h1
  · exact ha (by simpa using h0)
  · simp at h1

private lemma exists_element_separating_valuations (hS : distinct_places_order_separation) (hM : intermediate_field_polynomial_condition_52) (hC : place_order_of_nonzero_constant_eq_zero) {P Q : Place_1 k F}
    (hPQ : P ≠ Q) : ∃ z : F, z ≠ 0 ∧ 0 < P.valuation_pow_degree_le_of_total_degree_le z ∧ Q.valuation_pow_degree_le_of_total_degree_le z < 0 := by
  obtain ⟨a, ha, hPa, hQa⟩ := hS k F P Q hPQ
  obtain ⟨b, hb, hQb, hPb⟩ := hS k F Q P hPQ.symm
  refine ⟨a * b⁻¹, mul_ne_zero ha (inv_ne_zero hb), ?_, ?_⟩
  · rw [hM k F P _ _ ha (inv_ne_zero hb), valuation_exponent_inv_2 hM hC P hb]
    omega
  · rw [hM k F Q _ _ ha (inv_ne_zero hb), valuation_exponent_inv_2 hM hC Q hb]
    omega

private lemma exists_element_separating_finite_valuations (hS : distinct_places_order_separation) (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero) (hR : intermediate_field_polynomial_principle)
    (P : Place_1 k F) (T : Finset (Place_1 k F)) (hP : P ∉ T) :
    ∃ u : F, u ≠ 0 ∧ 0 < P.valuation_pow_degree_le_of_total_degree_le u ∧ ∀ Q ∈ T, Q.valuation_pow_degree_le_of_total_degree_le u < 0 := by
  induction T using Finset.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ : ∃ x : F, x ∉ P.R := by
      by_contra h
      push Not at h
      exact P.ne_top (eq_top_iff.2 fun x _ => h x)
    have hx' : ¬ P.finrank_le_sum_local_contributions 0 x := fun h => hx ((hR k F P x).2 h)
    simp only [Place_1.finrank_le_sum_local_contributions, not_or, not_le] at hx'
    refine ⟨x⁻¹, inv_ne_zero hx'.1, ?_, by simp⟩
    rw [valuation_exponent_inv_2 hM hC P hx'.1]
    omega
  | @insert Q T h_loc_21966 ih =>
    have h_le_7061 : P ∉ T := fun h => hP (Finset.mem_insert_of_mem h)
    have hPQ : P ≠ Q := fun h => hP (h ▸ Finset.mem_insert_self P T)
    obtain ⟨y, hy, h_loc_15097, h_loc_2078⟩ := ih h_le_7061
    obtain ⟨z, hz, hPz, hQz⟩ := exists_element_separating_valuations hS hM hC hPQ
    by_cases h_ne_zero_775 : Q.valuation_pow_degree_le_of_total_degree_le y < 0
    · refine ⟨y, hy, h_loc_15097, fun Q' hQ' => ?_⟩
      rcases Finset.mem_insert.1 hQ' with rfl | hQ'
      · exact h_ne_zero_775
      · exact h_loc_2078 Q' hQ'
    push Not at h_ne_zero_775
    set N := T.sup fun Q' => (-(Q'.valuation_pow_degree_le_of_total_degree_le y)).toNat
    set r := N + 1 with hr
    have hzr : z ^ r ≠ 0 := pow_ne_zero _ hz
    have h_loc_11950 : ∀ Q' : Place_1 k F, Q'.valuation_pow_degree_le_of_total_degree_le (z ^ r) = (r : ℤ) * Q'.valuation_pow_degree_le_of_total_degree_le z :=
      fun Q' => valuation_exponent_pow_1 hM hC Q' hz r
    have hr1 : (1 : ℤ) ≤ r := by simp [hr]
    have h_lt_1353 : Q.valuation_pow_degree_le_of_total_degree_le (z ^ r) < Q.valuation_pow_degree_le_of_total_degree_le y := by
      rw [h_loc_11950]; nlinarith
    obtain ⟨hu, h_loc_16678⟩ := order_add_of_order_lt_1 hM hA hC Q hzr hy h_lt_1353
    rw [add_comm] at hu h_loc_16678
    refine ⟨y + z ^ r, hu, ?_, fun Q' hQ' => ?_⟩
    · have hsum : P.finrank_le_sum_local_contributions 1 (y + z ^ r) :=
        hA k F P 1 y (z ^ r) (Or.inr (by omega)) (Or.inr (by rw [h_loc_11950]; nlinarith))
      rcases hsum with h0 | h1
      · exact absurd h0 hu
      · omega
    rcases Finset.mem_insert.1 hQ' with rfl | hQ'
    · rw [h_loc_16678, h_loc_11950]; nlinarith
    have h_loc_22216 := h_loc_2078 Q' hQ'
    by_cases h_loc_12673 : 0 ≤ Q'.valuation_pow_degree_le_of_total_degree_le z
    · have hlt : Q'.valuation_pow_degree_le_of_total_degree_le y < Q'.valuation_pow_degree_le_of_total_degree_le (z ^ r) := by rw [h_loc_11950]; nlinarith
      rw [(order_add_of_order_lt_1 hM hA hC Q' hy hzr hlt).2]
      exact h_loc_22216
    · push Not at h_loc_12673
      have hle : (((-(Q'.valuation_pow_degree_le_of_total_degree_le y)).toNat : ℕ) : ℤ) ≤ N :=
        Nat.cast_le.2 (Finset.le_sup (f := fun Q' => (-(Q'.valuation_pow_degree_le_of_total_degree_le y)).toNat) hQ')
      have homogeneous_component_eq_self_1 : -(Q'.valuation_pow_degree_le_of_total_degree_le y) ≤ (((-(Q'.valuation_pow_degree_le_of_total_degree_le y)).toNat : ℕ) : ℤ) := Int.self_le_toNat _
      have hrN : (r : ℤ) = N + 1 := by simp [hr]
      have hlt : Q'.valuation_pow_degree_le_of_total_degree_le (z ^ r) < Q'.valuation_pow_degree_le_of_total_degree_le y := by rw [h_loc_11950]; nlinarith
      have h := (order_add_of_order_lt_1 hM hA hC Q' hzr hy hlt).2
      rw [add_comm] at h
      rw [h, h_loc_11950]
      nlinarith

theorem finite_valuation_exponent_bound : valuation_field_extension_condition_3 := by
  intro hS hM hA hC hR k F _ _ _ _ S P _
  obtain ⟨u, hu, h_loc_14659, hT⟩ := exists_element_separating_finite_valuations hS hM hA hC hR P (S.erase P) (by simp)
  exact ⟨u, hu, h_loc_14659, fun Q hQ hQP => hT Q (Finset.mem_erase.2 ⟨hQP, hQ⟩)⟩

end w_arith.IntermediateFieldIndependence_2
