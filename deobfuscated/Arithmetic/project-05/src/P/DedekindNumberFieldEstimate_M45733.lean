module
public import P.DedekindConditionOfLocalHypotheses_M15260
public import P.HeightMulLe_M99787
public import P.LogRadicalLeOfSupportSubset_M30933

@[expose] public section

namespace Corollaries_1

open NumberField IsDedekindDomain Module Polynomial AbcStatement_1

theorem dedekind_number_field_estimate_7 : degree_bound_of_etale_solution := by
  classical
  intro d A hA F _ _ hd S a b u v ha hb hu wed_100 huv
  set w := a * u with hw
  have hw0 : w ≠ 0 := mul_ne_zero ha hu.1
  have hw1 : w - 1 = -(b * v) := by rw [hw]; linear_combination huv
  have h_loc_3062 : w ≠ 1 := by
    intro h
    have : -(b * v) = 0 := by rw [← hw1, h, sub_self]
    exact mul_ne_zero hb wed_100.1 (neg_eq_zero.mp this)
  have abs_val_eq_one_of_valuation_eq_one {x : F} (hx : x ≠ 0) {p : HeightOneSpectrum (𝓞 F)} (hp : p ∉ prime_support x) :
      p.valuation F x = 1 := by
    by_contra h
    exact hp ((mem_valuation_support_iff hx).mpr h)
  set T := S ∪ prime_support a ∪ prime_support b
  have hT : ∀ p ∉ T, p.valuation F w = 1 ∧ p.valuation F (w - 1) = 1 := by
    intro p hp
    simp only [T, Finset.mem_union, not_or] at hp
    obtain ⟨⟨hpS, hpa⟩, hpb⟩ := hp
    refine ⟨?_, ?_⟩
    · rw [hw, map_mul, abs_val_eq_one_of_valuation_eq_one ha hpa, hu.2 p hpS, one_mul]
    · rw [hw1, Valuation.map_neg, map_mul, abs_val_eq_one_of_valuation_eq_one hb hpb, wed_100.2 p hpS, one_mul]
  have h_loc_6105 : logarithmicRadical_1 w ≤ finite_prime_weight S + 2 * ht a + 2 * ht b := by
    calc logarithmicRadical_1 w ≤ finite_prime_weight T := log_radical_le_of_unit_outside T hT
      _ ≤ finite_prime_weight (S ∪ prime_support a) + finite_prime_weight (prime_support b) :=
          ideal_bound_union_le _ _
      _ ≤ finite_prime_weight S + finite_prime_weight (prime_support a) + finite_prime_weight (prime_support b) := by
          gcongr; exact ideal_bound_union_le _ _
      _ ≤ finite_prime_weight S + 2 * ht a + 2 * ht b := by
          gcongr
          · exact ideal_height_le_twice_height a
          · exact ideal_height_le_twice_height b
  have habc := hA F hd w hw0 h_loc_3062
  have hu_le : ht u ≤ ht w + ht a := by
    have : u = w / a := by rw [hw]; field_simp
    rw [this]; exact height_div_le_2 w a
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have h_loc_11541 := ht_nonneg_of_number_field a
  have h_loc_885 := ht_nonneg_of_number_field b
  have h_loc_19071 := finite_place_sum_nonneg S
  have hA' : A * (1 + Real.log |(discr F : ℝ)|) ≤ |A| * (1 + Real.log |(discr F : ℝ)|) :=
    mul_le_mul_of_nonneg_right (le_abs_self A) (by linarith)
  have h_lt_84 := abs_nonneg A
  nlinarith [mul_nonneg h_lt_84 h_loc_11541, mul_nonneg h_lt_84 h_loc_885, mul_nonneg h_lt_84 h_loc_19071]

end Corollaries_1
