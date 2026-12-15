import P.OneLeLogarithmicFieldHeight_M39189
import P.HouseZero_M69078

noncomputable section
namespace w_arith.AllDegreesForm_1
open NumberField Module Height Polynomial w_arith.D

variable {F : Type} [Field F] [NumberField F]

theorem height_add_le (x y : F) : AbcStatement_1.ht (x + y) ≤ AbcStatement_1.ht x + AbcStatement_1.ht y + Real.log 2 := by
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have exists_ring_maps_with_nilpotent_images : ((totalWeight F : ℕ) : ℝ) = finrank ℚ F := by exact_mod_cast totalWeight_eq_finrank F
  have h := logHeight₁_add_le x y
  rw [exists_ring_maps_with_nilpotent_images] at h
  unfold AbcStatement_1.ht
  rw [div_le_iff₀ hd]
  have e : (logHeight₁ x / finrank ℚ F + logHeight₁ y / finrank ℚ F + Real.log 2) * finrank ℚ F =
      logHeight₁ x + logHeight₁ y + finrank ℚ F * Real.log 2 := by
    field_simp
  rw [e]
  linarith

theorem height_nat_cast_le_4 (n : ℕ) : AbcStatement_1.ht (n : F) ≤ Real.log (1 + n) := by
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have exists_ring_maps_with_nilpotent_images : ((totalWeight F : ℕ) : ℝ) = finrank ℚ F := by exact_mod_cast totalWeight_eq_finrank F
  have e : (n : F) = ∑ _k ∈ Finset.range n, (1 : F) := by simp
  have h := logHeight₁_sum_le (Finset.range n) (fun _ => (1 : F))
  simp only [logHeight₁_one, Finset.sum_const_zero, add_zero, Finset.card_range, exists_ring_maps_with_nilpotent_images] at h
  have exh_100 : Real.log n ≤ Real.log (1 + n) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact Real.log_le_log (by exact_mod_cast hn) (by linarith)
  unfold AbcStatement_1.ht
  rw [e, div_le_iff₀ hd]
  nlinarith

theorem height_add_nat_cast_le (u : F) (n : ℕ) :
    AbcStatement_1.ht (u + n) ≤ AbcStatement_1.ht u + Real.log 2 + Real.log (1 + n) := by
  linarith [height_add_le u (n : F), height_nat_cast_le_4 (F := F) n]

theorem height_sub_nat_le (u : F) (n : ℕ) :
    AbcStatement_1.ht (u - n) ≤ AbcStatement_1.ht u + Real.log 2 + Real.log (1 + n) := by
  have h1 := (w_arith.F.uniform_box_bounds_1 F (u - n)).2.2.2.2
  have h2 := height_add_nat_cast_le (-u) n
  have h3 := (w_arith.F.uniform_box_bounds_1 F u).2.2.2.2
  rw [show -(u - n) = -u + n by ring] at h1
  linarith

theorem log_one_add_le_of_le_add {d D j : ℕ} (hd : 1 ≤ d) (hj : j ≤ d + D) :
    Real.log (1 + j) ≤ 1 + Real.log d + D := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hj' : (j : ℝ) ≤ d + D := by exact_mod_cast hj
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have h1 : (1 : ℝ) + j ≤ (2 * d) * (1 + D) := by nlinarith
  have h2 : Real.log (1 + j) ≤ Real.log 2 + Real.log d + Real.log (1 + D) := by
    rw [← Real.log_mul (by norm_num) (by linarith), ← Real.log_mul (by positivity) (by linarith)]
    exact Real.log_le_log (by positivity) h1
  have h3 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have h4 : Real.log (1 + D) ≤ D := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + D by linarith)
    linarith
  linarith

theorem one_add_log_rank_le_field_height : 1 + Real.log (finrank ℚ F) ≤ logarithmic_field_height F := by
  have h0 : 0 ≤ Real.log (finrank ℚ F) := Real.log_natCast_nonneg _
  have h1 := log_discriminant_nonneg_3 F
  unfold logarithmic_field_height
  nlinarith

end w_arith.AllDegreesForm_1
