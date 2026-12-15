module
public import P.UniformBoxBounds_M87300

@[expose] public section

noncomputable section
namespace w_arith.V.weighted_order_bound.directional_derivative_nonneg_criterion
open NumberField Height Module AbcStatement_1

section Height
variable {F : Type} [Field F] [NumberField F]

private lemma real_cast_finrank_rat_pos_1 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos

private lemma total_weight_eq_finrank_2 : ((totalWeight F : ℕ) : ℝ) = finrank ℚ F := by
  exact_mod_cast totalWeight_eq_finrank F

private lemma ht_nonneg_of_number_field (x : F) : 0 ≤ ht x := div_nonneg (zero_le_logHeight₁ x) real_cast_finrank_rat_pos_1.le

private lemma height_zero : ht (0 : F) = 0 := by unfold ht; rw [logHeight₁_zero, zero_div]

private lemma height_singleton_le : ht (1 : F) = 0 := by unfold ht; rw [logHeight₁_one, zero_div]

private lemma ht_add_le (x y : F) : ht (x + y) ≤ Real.log 2 + ht x + ht y := by
  have hd := real_cast_finrank_rat_pos_1 (F := F)
  have h := logHeight₁_add_le x y
  rw [total_weight_eq_finrank_2] at h
  unfold ht
  rw [show Real.log 2 = finrank ℚ F * Real.log 2 / finrank ℚ F from
    (mul_div_cancel_left₀ (Real.log 2) hd.ne').symm, ← add_div, ← add_div]
  gcongr

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

private lemma height_mul_le_2 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  unfold ht
  rw [← add_div]
  gcongr
  exact logHeight₁_mul_le x y

private lemma height_axioms_inv (x : F) : ht x⁻¹ = ht x := by unfold ht; rw [logHeight₁_inv]

private lemma height_neg (x : F) : ht (-x) = ht x := by unfold ht; rw [logHeight₁_neg]

private lemma height_nat_cast_2 (n : ℕ) : ht (n : F) ≤ n * Real.log 2 := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul, height_zero, le_refl]
  | succ n ih =>
    push_cast
    have h := ht_add_le (n : F) 1
    rw [height_singleton_le] at h
    linarith

private lemma height_int_cast_1 (a : ℤ) : ht (a : F) ≤ a.natAbs * Real.log 2 := by
  rcases Int.natAbs_eq a with h | h
  · have e : (a : F) = (a.natAbs : F) := by
      conv_lhs => rw [h]
      exact Int.cast_natCast _
    rw [e]
    exact height_nat_cast_2 _
  · have e : (a : F) = -(a.natAbs : F) := by
      conv_lhs => rw [h]
      rw [Int.cast_neg, Int.cast_natCast]
    rw [e, height_neg]
    exact height_nat_cast_2 _

private lemma height_rat_cast (r : ℚ) : ht (r : F) ≤ (r.num.natAbs + r.den) * Real.log 2 := by
  rw [Rat.cast_def, div_eq_mul_inv]
  have h1 := height_mul_le_2 (r.num : F) (r.den : F)⁻¹
  rw [height_axioms_inv] at h1
  have h2 := height_int_cast_1 (F := F) r.num
  have h3 := height_nat_cast_2 (F := F) r.den
  linarith

end Height

theorem uniform_box_bounds_1 : UniformBoxBounds := by
  refine ⟨fun F _ _ => ⟨height_zero, height_singleton_le, fun x y => ⟨ht_nonneg_of_number_field x, ?_, height_mul_le_2 x y, height_neg x, height_axioms_inv x⟩⟩,
    fun q => ⟨(q.num.natAbs + q.den) * Real.log 2, fun F _ _ => height_rat_cast q⟩⟩
  have h := ht_add_le x y
  have h2 := log_two_le_one
  linarith

end w_arith.V.weighted_order_bound.directional_derivative_nonneg_criterion
