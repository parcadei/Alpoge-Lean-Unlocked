import P.MapProductLeDegreeFiltration_M38354
import P.SeparatingFormFamily_M85440

noncomputable section

namespace w_arith.PlaneOctic_1

open NumberField IsDedekindDomain Height Module w_arith.LevelSeven_1 w_arith.LevelSeven_1.Field w_arith.BaseValGeom w_arith.ValueGroupArithmetic

namespace is_birational

theorem exists_quartic_duplication_matrix {K : Type} [Field K] [CharZero K] (F : Subfield K) (x y : K)
    (hP : y ^ 2 = x ^ 3 + x + 2) (h0 : (x ^ 2 + 3 - 2 * y) ^ 2 ∈ F)
    (h1 : (x ^ 2 + 3 + 2 * y) ^ 2 ∈ F) (h2 : -2 * (x + 1) ^ 4 ∈ F) (ht : x + 1 ≠ 0)
    (hq : x ^ 2 + 3 ≠ 0) (hA : (x + 1) ^ 2 + 4 ≠ 0) (hB : (x + 1) ^ 4 + 16 ≠ 0)
    (coefficient_norm_4 : (x - 1) ^ 4 + 8 * (x + 1) ^ 2 ≠ 0)
    (hL2 : (x - 1) ^ 4 + 8 * (x + 1) * (x - 1) ^ 2 + 32 * (x + 1) ^ 2 ≠ 0)
    (period_coordinates_2 : (x - 1) ^ 4 + 2 * (x + 1) * (x - 1) ^ 2 + 2 * (x + 1) ^ 2 ≠ 0) :
    x ∈ F ∧ y ∈ F := by
  have hQ : ∀ q : ℚ, (q : K) ∈ F := fun q => SubfieldClass.ratCast_mem F q
  have c2 : (2 : K) ∈ F := by exact_mod_cast hQ 2
  have integer_ring_criterion_of_saturation : (4 : K) ∈ F := by exact_mod_cast hQ 4
  have polynomial_criterion_of_valuation_bounds : (8 : K) ∈ F := by exact_mod_cast hQ 8
  have h_loc_8892 : (16 : K) ∈ F := by exact_mod_cast hQ 16
  have hw : (x + 1) ^ 4 ∈ F := by
    have e : (x + 1) ^ 4 = -(-2 * (x + 1) ^ 4) / 2 := by ring
    rw [e]; exact F.div_mem (F.neg_mem h2) c2
  have h_loc_4881 : (x ^ 2 + 3) * y ∈ F := by
    have e : (x ^ 2 + 3) * y = ((x ^ 2 + 3 + 2 * y) ^ 2 - (x ^ 2 + 3 - 2 * y) ^ 2) / 8 := by ring
    rw [e]; exact F.div_mem (F.sub_mem h1 h0) polynomial_criterion_of_valuation_bounds
  have hm : (x ^ 2 + 3 - 2 * y) ^ 2 * (x ^ 2 + 3 + 2 * y) ^ 2 = (x - 1) ^ 8 := by
    linear_combination (-4 * (2 * (x ^ 2 + 3) ^ 2 - 4 * y ^ 2 - 4 * (x ^ 3 + x + 2))) * hP
  have hz2 : ((x ^ 2 + 3) * y) ^ 2 = (x ^ 2 + 3) ^ 2 * (x ^ 3 + x + 2) := by
    linear_combination (x ^ 2 + 3) ^ 2 * hP
  obtain ⟨W, hW⟩ : ∃ W : K, W = -(x - 1) ^ 2 / (2 * (x + 1)) := ⟨_, rfl⟩
  have hr : (x ^ 2 + 3 - 2 * y) ^ 2 * (x ^ 2 + 3 + 2 * y) ^ 2 / (16 * (x + 1) ^ 4) = W ^ 4 := by
    rw [hm, hW]; field_simp; ring
  have hc : 1 - ((x ^ 2 + 3) * y) ^ 2 / (4 * (x + 1) ^ 4) = 2 * W ^ 3 - 5 * W ^ 2 + 4 * W := by
    rw [hz2, hW]; field_simp; ring
  have h_le_5674 : number_field_finiteness_condition_holds.Lw W ≠ 0 := by
    have e : number_field_finiteness_condition_holds.Lw W = ((x - 1) ^ 4 + 8 * (x + 1) ^ 2) *
        ((x - 1) ^ 4 + 8 * (x + 1) * (x - 1) ^ 2 + 32 * (x + 1) ^ 2) *
        ((x - 1) ^ 4 + 2 * (x + 1) * (x - 1) ^ 2 + 2 * (x + 1) ^ 2) / (32 * (x + 1) ^ 6) := by
      unfold number_field_finiteness_condition_holds.Lw; rw [hW]; field_simp; ring
    rw [e]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero coefficient_norm_4 hL2) period_coordinates_2)
      (mul_ne_zero (by norm_num) (pow_ne_zero _ ht))
  have h_loc_11683 : (x ^ 2 + 3 - 2 * y) ^ 2 * (x ^ 2 + 3 + 2 * y) ^ 2 / (16 * (x + 1) ^ 4) ∈ F :=
    F.div_mem (F.mul_mem h0 h1) (F.mul_mem h_loc_8892 hw)
  have hcF : 1 - ((x ^ 2 + 3) * y) ^ 2 / (4 * (x + 1) ^ 4) ∈ F :=
    F.sub_mem F.one_mem (F.div_mem (F.pow_mem h_loc_4881 2) (F.mul_mem integer_ring_criterion_of_saturation hw))
  have h_le_1248 : W ∈ F := by
    rw [number_field_finiteness_condition_holds.rational_expression_identity W _ _ hr hc h_le_5674]
    generalize (x ^ 2 + 3 - 2 * y) ^ 2 * (x ^ 2 + 3 + 2 * y) ^ 2 / (16 * (x + 1) ^ 4) = r at h_loc_11683
    generalize 1 - ((x ^ 2 + 3) * y) ^ 2 / (4 * (x + 1) ^ 4) = c at hcF
    have curve_point_bound_of_auxiliary_bounds : (5 : K) ∈ F := by exact_mod_cast hQ 5
    have h_loc_21489 : (45 : K) ∈ F := by exact_mod_cast hQ 45
    have h_loc_19861 : (40 : K) ∈ F := by exact_mod_cast hQ 40
    have h_le_6857 : (34 : K) ∈ F := by exact_mod_cast hQ 34
    have h_loc_24977 : (64 : K) ∈ F := by exact_mod_cast hQ 64
    refine F.div_mem (F.neg_mem ?_) ?_
    · exact F.sub_mem (F.sub_mem (F.sub_mem (F.mul_mem curve_point_bound_of_auxiliary_bounds (F.pow_mem hcF 2))
        (F.mul_mem (F.mul_mem integer_ring_criterion_of_saturation hcF) h_loc_11683)) (F.mul_mem h_loc_8892 hcF)) (F.mul_mem h_loc_21489 h_loc_11683)
    · exact F.add_mem (F.add_mem (F.sub_mem (F.mul_mem c2 (F.pow_mem hcF 2))
        (F.mul_mem h_loc_19861 hcF)) (F.mul_mem h_le_6857 h_loc_11683)) h_loc_24977
  obtain ⟨a, ha⟩ : ∃ a : K, a = 4 - 2 * W := ⟨_, rfl⟩
  have haF : a ∈ F := by rw [ha]; exact F.sub_mem integer_ring_criterion_of_saturation (F.mul_mem c2 h_le_1248)
  have ha' : a = ((x + 1) ^ 2 + 4) / (x + 1) := by rw [ha, hW]; field_simp; ring
  have eva_108 : a ^ 3 - 8 * a ≠ 0 := by
    have e : a ^ 3 - 8 * a = ((x + 1) ^ 2 + 4) * ((x + 1) ^ 4 + 16) / (x + 1) ^ 3 := by
      rw [ha']; field_simp; ring
    rw [e]; exact div_ne_zero (mul_ne_zero hA hB) (pow_ne_zero _ ht)
  have hX : x + 1 = ((x + 1) ^ 4 + 4 * (a ^ 2 - 4)) / (a ^ 3 - 8 * a) := by
    rw [eq_div_iff eva_108, ha']; field_simp; ring
  have hxF : x ∈ F := by
    have e : x = ((x + 1) ^ 4 + 4 * (a ^ 2 - 4)) / (a ^ 3 - 8 * a) - 1 := by
      rw [← hX]; ring
    rw [e]
    refine F.sub_mem (F.div_mem (F.add_mem hw (F.mul_mem integer_ring_criterion_of_saturation (F.sub_mem (F.pow_mem haF 2) integer_ring_criterion_of_saturation))) ?_)
      F.one_mem
    exact F.sub_mem (F.pow_mem haF 3) (F.mul_mem polynomial_criterion_of_valuation_bounds haF)
  refine ⟨hxF, ?_⟩
  have e : y = (x ^ 2 + 3) * y / (x ^ 2 + 3) := by field_simp
  rw [e]
  have curve_point_vanishing_of_fiber_hypotheses : (3 : K) ∈ F := by exact_mod_cast hQ 3
  exact F.div_mem h_loc_4881 (F.add_mem (F.pow_mem hxF 2) curve_point_vanishing_of_fiber_hypotheses)

def d : Polynomial ℚ :=
  (Polynomial.X + 1) * (Polynomial.X ^ 2 + 3) * ((Polynomial.X + 1) ^ 2 + 4) *
    ((Polynomial.X + 1) ^ 4 + 16) * ((Polynomial.X - 1) ^ 4 + 8 * (Polynomial.X + 1) ^ 2) *
    ((Polynomial.X - 1) ^ 4 + 8 * (Polynomial.X + 1) * (Polynomial.X - 1) ^ 2 +
      32 * (Polynomial.X + 1) ^ 2) *
    ((Polynomial.X - 1) ^ 4 + 2 * (Polynomial.X + 1) * (Polynomial.X - 1) ^ 2 +
      2 * (Polynomial.X + 1) ^ 2)

end is_birational

theorem is_birational : Birational_1 := by
  refine ⟨is_birational.d, ?_, ?_⟩
  · intro h
    have := congrArg (Polynomial.eval 0) h
    norm_num [is_birational.d] at this
  · rintro K _ _ F ⟨x, y⟩ hP hd hF
    simp only [is_birational.d, map_mul, map_add, map_sub, map_pow, Polynomial.aeval_X,
      map_ofNat, map_one] at hd
    simp only [mul_ne_zero_iff] at hd
    obtain ⟨⟨⟨⟨⟨⟨ht, hq⟩, hA⟩, hB⟩, coefficient_norm_4⟩, hL2⟩, period_coordinates_2⟩ := hd
    have h0 := hF 0
    have h1 := hF 1
    have h2 := hF 2
    simp only [exists_bounded_integral_realization, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons] at h0 h1 h2
    exact is_birational.exists_quartic_duplication_matrix F x y hP h0 h1 h2 ht hq hA hB coefficient_norm_4 hL2 period_coordinates_2

end w_arith.PlaneOctic_1
