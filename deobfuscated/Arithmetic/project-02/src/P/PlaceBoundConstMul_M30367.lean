import P.ValuationEqExpNegOrder_M93538

noncomputable section
namespace w_arith.EffectiveForm_1.FiniteSupportSpan
open IntermediateFieldIndependence_2 IdealGenerators_1
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] (L : Bou_101)
include L

theorem place_order_antitone {P : Place_1 k K} {a b : ℤ} {f : K} (h : P.finrank_le_sum_local_contributions a f) (hb : b ≤ a) : P.finrank_le_sum_local_contributions b f :=
  h.imp id (le_trans hb)

theorem local_contribution_add {P : Place_1 k K} {a : ℤ} {f g : K} (h1 : P.finrank_le_sum_local_contributions a f) (h2 : P.finrank_le_sum_local_contributions a g) :
    P.finrank_le_sum_local_contributions a (f + g) := L.to_add_valuation_1 k K P a f g h1 h2

theorem place_bound_const_mul {P : Place_1 k K} {a b : ℤ} {f g : K} (h1 : P.finrank_le_sum_local_contributions a f) (h2 : P.finrank_le_sum_local_contributions b g) :
    P.finrank_le_sum_local_contributions (a + b) (f * g) := by
  by_cases hf : f = 0
  · left; simp [hf]
  by_cases hg : g = 0
  · left; simp [hg]
  rcases h1 with h1 | h1
  · exact absurd h1 hf
  rcases h2 with h2 | h2
  · exact absurd h2 hg
  right; rw [L.intermediate_field_polynomial_condition_holds_6 k K P f g hf hg]; omega

theorem constant_regular_at_place (P : Place_1 k K) (c : k) : P.finrank_le_sum_local_contributions 0 (algebraMap k K c) := by
  by_cases hc : c = 0
  · left; simp [hc]
  · right; rw [L.field_algebra_condition k K P c hc]

theorem place_nat_cast (P : Place_1 k K) (m : ℕ) : P.finrank_le_sum_local_contributions 0 (m : K) := by
  rw [← map_natCast (algebraMap k K) m]; exact constant_regular_at_place L P _

theorem local_bound_neg {P : Place_1 k K} {a : ℤ} {f : K} (h : P.finrank_le_sum_local_contributions a f) : P.finrank_le_sum_local_contributions a (-f) := by
  have h1 : P.finrank_le_sum_local_contributions 0 (algebraMap k K (-1)) := constant_regular_at_place L P (-1)
  have := place_bound_const_mul L h1 h
  rw [map_neg, map_one, neg_one_mul, zero_add] at this
  exact this

theorem local_bound_sub {P : Place_1 k K} {a : ℤ} {f g : K} (h1 : P.finrank_le_sum_local_contributions a f) (h2 : P.finrank_le_sum_local_contributions a g) :
    P.finrank_le_sum_local_contributions a (f - g) := by
  rw [sub_eq_add_neg]; exact local_contribution_add L h1 (local_bound_neg L h2)

theorem ord_div {P : Place_1 k K} {f g : K} (hf : f ≠ 0) (hg : g ≠ 0) :
    P.valuation_pow_degree_le_of_total_degree_le (f / g) = P.valuation_pow_degree_le_of_total_degree_le f - P.valuation_pow_degree_le_of_total_degree_le g := by
  rw [div_eq_mul_inv, L.intermediate_field_polynomial_condition_holds_6 k K P f g⁻¹ hf (inv_ne_zero hg), valuation_exponent_inv_3 L hg]; ring

theorem valuation_exponent_pow {P : Place_1 k K} {f : K} (hf : f ≠ 0) (m : ℕ) : P.valuation_pow_degree_le_of_total_degree_le (f ^ m) = m * P.valuation_pow_degree_le_of_total_degree_le f := by
  induction m with
  | zero =>
    have := L.field_algebra_condition k K P 1 one_ne_zero
    rw [map_one] at this; simp [this]
  | succ m ih =>
    rw [pow_succ, L.intermediate_field_polynomial_condition_holds_6 k K P _ _ (pow_ne_zero _ hf) hf, ih]; push_cast; ring

theorem order_bound_iff_le_order {P : Place_1 k K} {a : ℤ} {f : K} (hf : f ≠ 0) : P.finrank_le_sum_local_contributions a f ↔ a ≤ P.valuation_pow_degree_le_of_total_degree_le f := by
  constructor
  · rintro (h | h)
    · exact absurd h hf
    · exact h
  · exact Or.inr

theorem ne_zero_of_place_value_ne_zero {P : Place_1 k K} {z : K} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) : z ≠ 0 := by
  rintro rfl; rw [valuation_eq_exp_neg_order] at hz; exact absurd hz (by norm_num)

theorem uniformizer_ne_constant_1 {P : Place_1 k K} {z : K} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) :
    ∀ c : k, z ≠ algebraMap k K c := by
  rintro c rfl
  by_cases hc : c = 0
  · rw [hc, map_zero, valuation_eq_exp_neg_order] at hz; exact absurd hz (by norm_num)
  · rw [L.field_algebra_condition k K P c hc] at hz; exact absurd hz (by norm_num)

theorem derivation_mem_of_is_algebraic {P : Place_1 k K} {z : K} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) (D : Derivation k K K) (hD : D z = 1)
    {f : K} (hf : P.finrank_le_sum_local_contributions 0 f) : P.finrank_le_sum_local_contributions 0 (D f) := by
  let a : Derivation ℤ K K := D.restrictScalars ℤ
  have hc : ∀ c : k, a (algebraMap k K c) = algebraMap k K ((0 : Derivation ℤ k k) c) := by
    intro c; simp [a]
  have h := (L.field_finset_condition k K P z a 0 hz hc).1
  have coordinate_height_bound_one : a z ∈ P.R := by
    show D z ∈ P.R
    rw [hD]; exact P.R.one_mem
  have := h.mpr coordinate_height_bound_one f ((L.field_algebra_condition_4 k K P f).mpr hf)
  exact (L.field_algebra_condition_4 k K P _).mp this

theorem derivative_order_lower_bound {P : Place_1 k K} {z : K} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) (D : Derivation k K K) (hD : D z = 1)
    {f : K} (hf : f ≠ 0) : P.finrank_le_sum_local_contributions (P.valuation_pow_degree_le_of_total_degree_le f - 1) (D f) := by
  have h_loc_8439 := ne_zero_of_place_value_ne_zero L hz
  rcases le_or_gt 0 (P.valuation_pow_degree_le_of_total_degree_le f) with hn | hn
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, P.valuation_pow_degree_le_of_total_degree_le f = m := ⟨(P.valuation_pow_degree_le_of_total_degree_le f).toNat, by omega⟩
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      exact place_order_antitone L (derivation_mem_of_is_algebraic L hz D hD (Or.inr (by omega))) (by omega)
    have hu : P.finrank_le_sum_local_contributions 0 (f / z ^ m) := by
      right; rw [ord_div L hf (pow_ne_zero _ h_loc_8439), valuation_exponent_pow L h_loc_8439, hz, hm]; simp
    have hfu : f = f / z ^ m * z ^ m := by field_simp
    have hDf : D f = f / z ^ m * (m * z ^ (m - 1)) + z ^ m * D (f / z ^ m) := by
      conv_lhs => rw [hfu]
      rw [Derivation.leibniz, Derivation.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul, hD, mul_one]
    rw [hDf]
    apply local_contribution_add L
    · have h1 := place_bound_const_mul L hu (place_bound_const_mul L (place_nat_cast L P m) (Or.inr (by
        rw [valuation_exponent_pow L h_loc_8439, hz, mul_one]) : P.finrank_le_sum_local_contributions ((m - 1 : ℕ) : ℤ) (z ^ (m - 1))))
      exact place_order_antitone L h1 (by omega)
    · have h2 := place_bound_const_mul L (Or.inr (by rw [valuation_exponent_pow L h_loc_8439, hz, mul_one]) : P.finrank_le_sum_local_contributions (m : ℤ) (z ^ m))
        (derivation_mem_of_is_algebraic L hz D hD hu)
      exact place_order_antitone L h2 (by omega)
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, P.valuation_pow_degree_le_of_total_degree_le f = -m := ⟨(-P.valuation_pow_degree_le_of_total_degree_le f).toNat, by omega⟩
    have hm1 : 1 ≤ m := by omega
    have hu : P.finrank_le_sum_local_contributions 0 (f * z ^ m) := by
      right; rw [L.intermediate_field_polynomial_condition_holds_6 k K P _ _ hf (pow_ne_zero _ h_loc_8439), valuation_exponent_pow L h_loc_8439, hz, hm]; simp
    have hlb := D.leibniz f (z ^ m)
    rw [Derivation.leibniz_pow] at hlb
    simp only [smul_eq_mul, nsmul_eq_mul, hD, mul_one] at hlb
    have h_loc_5154 : z ^ m * D f = D (f * z ^ m) - f * (m * z ^ (m - 1)) := by rw [hlb]; ring
    have h1 : P.finrank_le_sum_local_contributions (-1) (z ^ m * D f) := by
      rw [h_loc_5154]
      apply local_bound_sub L (place_order_antitone L (derivation_mem_of_is_algebraic L hz D hD hu) (by norm_num))
      have := place_bound_const_mul L (Or.inr (le_of_eq hm.symm) : P.finrank_le_sum_local_contributions (-(m : ℤ)) f)
        (place_bound_const_mul L (place_nat_cast L P m) (Or.inr (by
        rw [valuation_exponent_pow L h_loc_8439, hz, mul_one]) : P.finrank_le_sum_local_contributions ((m - 1 : ℕ) : ℤ) (z ^ (m - 1))))
      exact place_order_antitone L this (by omega)
    have h2 : P.finrank_le_sum_local_contributions (-(m : ℤ)) (z ^ m)⁻¹ := by
      right; rw [valuation_exponent_inv_3 L (pow_ne_zero _ h_loc_8439), valuation_exponent_pow L h_loc_8439, hz]; simp
    have := place_bound_const_mul L h1 h2
    rw [mul_comm (z ^ m) (D f), mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ h_loc_8439), mul_one] at this
    exact place_order_antitone L this (by omega)

end w_arith.EffectiveForm_1.FiniteSupportSpan
