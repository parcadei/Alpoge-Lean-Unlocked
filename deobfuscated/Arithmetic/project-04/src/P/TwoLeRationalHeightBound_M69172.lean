import P.UniformCardinalityBoundForPrimeResidue_M51623
import P.HeightAlgebraMap_M65979
import P.WittCoordinateLift_M28223

namespace w_arith.siegel_family_valued_extension_condition.analytic_function_measure_condition

open AbcStatement_1 NumberField Module IntermediateField IsDedekindDomain

variable {F : Type} [Field F] [NumberField F]

theorem affine_height_eq_height (x : F) : residue_matrix_condition_6.affineHeight_1 x = ht x := by
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  have h := Corollaries_1.height_algebra_map (L := F) (AdjoinSimple.gen ℚ x)
  rw [AdjoinSimple.algebraMap_gen] at h
  rw [h, residue_matrix_condition_6.affineHeight_1, absLogHeight₁, absMulHeight₁, dite_eq_left hx, Real.log_rpow (Height.mulHeight₁_pos _), ht,
    Height.logHeight₁_eq_log_mulHeight₁, div_eq_inv_mul]

theorem number_field_height_eq_log_radical (x : F) : residue_matrix_condition_6.number_field_height_1 F x = logarithmicRadical_1 x := by
  unfold residue_matrix_condition_6.number_field_height_1 residue_matrix_condition_6.weierstrass_height logarithmicRadical_1
  rw [Real.log_finprod fun v => ?_]
  · congr 1
    refine finsum_congr fun v => ?_
    rw [finsum_eq_if, Valuation.map_sub_swap]
    split_ifs <;> simp
  · split_ifs
    · exact Nat.cast_pos.2 (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v))
    · exact one_pos

def rational_height_bound_2 (D : ℕ) : ℕ := 2 ^ 2 ^ (5000 * 2 ^ D)

theorem two_le_rational_height_bound (D : ℕ) : 2 ≤ rational_height_bound_2 D := Nat.le_self_pow (Nat.two_pow_pos _).ne' 2

theorem affine_height_le_rational_height_bound_mul {D : ℕ} (hF : finrank ℚ F ≤ D) (t : F) (h0 : t ≠ 0) (h1 : t ≠ 1) :
    residue_matrix_condition_6.affineHeight_1 t ≤ rational_height_bound_2 D * (finrank ℚ F : ℝ) ^ 1 * (1 + residue_matrix_condition_6.number_field_height_1 F t + residue_matrix_condition_6.weierstrass_field_constant F) := by
  have h : EtaleSolution (finrank ℚ F) (1 / (((0 : ℕ) : ℝ) + 1)) (2 ^ 2 ^ (2500 * 2 ^ finrank ℚ F * (0 + 2)) : ℕ) :=
    w_arith.rational_abc_bound_holds _ 0
  have hle : 2 ^ 2 ^ (2500 * 2 ^ finrank ℚ F * (0 + 2)) ≤ rational_height_bound_2 D := by
    have := Nat.pow_le_pow_right two_pos hF
    exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega))
  have hL : 0 ≤ Real.log |(discr F : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  have H := (h F rfl t h0 h1).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hle) (by linarith)))
  have hA : (2 : ℝ) ≤ rational_height_bound_2 D := by exact_mod_cast two_le_rational_height_bound D
  have hd : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  have hN : 0 ≤ logarithmicRadical_1 t := div_nonneg
    (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have hrd : (finrank ℚ F : ℝ) * residue_matrix_condition_6.weierstrass_field_constant F = Real.log |(discr F : ℝ)| := mul_div_cancel₀ _ (by positivity)
  rw [affine_height_eq_height, number_field_height_eq_log_radical, pow_one, mul_assoc, mul_add, hrd]
  rw [show (1 + 1 / (((0 : ℕ) : ℝ) + 1)) = 2 by norm_num] at H
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd (by linarith : 0 ≤ 1 + logarithmicRadical_1 t))
    (by linarith : (0 : ℝ) ≤ rational_height_bound_2 D)
  have h4 := mul_le_mul_of_nonneg_right hA hN
  linarith

end w_arith.siegel_family_valued_extension_condition.analytic_function_measure_condition
