import P.ShiftedPolynomialRelations_M75211
import P.PadicInvNormLeOfDvd_M01568

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1
open NumberField Module w_arith.translated_modular_norm w_arith.AllDegreesForm_1

namespace shifted_number_field_polynomial_relation

variable {F : Type} [Field F] [NumberField F]

theorem norm_factor_sum_over_places (x : 𝓞 F) (hx : x ≠ 0) :
    w_arith.derivation_finset_prod (Algebra.norm ℤ x) = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have h1 := w_arith.F.NumberFieldIntegers_1.one_le_abs_norm x hx
  unfold w_arith.derivation_finset_prod
  rw [max_eq_right h1]

theorem log_norm_eq_finrank_mul_log_residue_norm (x : 𝓞 F) (hx : x ≠ 0) :
    Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| = finrank ℚ F * log_residue_norm x := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold log_residue_norm
  rw [norm_factor_sum_over_places x hx, mul_div_cancel₀ _ hd.ne']

theorem log_residue_norm_eq_log_abs_norm (x : 𝓞 F) (hx : x ≠ 0) :
    log_residue_norm x = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| / finrank ℚ F := by
  unfold log_residue_norm
  rw [norm_factor_sum_over_places x hx]

end shifted_number_field_polynomial_relation

open shifted_number_field_polynomial_relation in
theorem number_field_polynomial_relation_holds : shifted_number_field_polynomial_relation := by
  intro F _ _ x y hx hy
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  obtain ⟨hlo, hhi⟩ := (w_arith.F.integral_extension_condition_holds_2 F x y).2.2.2.2.2.1 hx
  refine ⟨?_, ?_, ?_, ?_, log_norm_eq_finrank_mul_log_residue_norm x hx⟩
  · rw [log_residue_norm_eq_log_abs_norm x hx]
    exact div_nonneg hlo hd.le
  · rw [log_residue_norm_eq_log_abs_norm x hx, div_le_iff₀ hd, mul_comm]
    exact hhi
  · rw [log_residue_norm_eq_log_abs_norm x hx, log_residue_norm_eq_log_abs_norm y hy, log_residue_norm_eq_log_abs_norm (x * y) (mul_ne_zero hx hy), ← add_div, map_mul,
      Int.cast_mul, abs_mul, Real.log_mul]
    · exact abs_ne_zero.mpr (Int.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hx))
    · exact abs_ne_zero.mpr (Int.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hy))
  · intro k
    rw [log_residue_norm_eq_log_abs_norm x hx, log_residue_norm_eq_log_abs_norm (x ^ k) (pow_ne_zero k hx), map_pow, Int.cast_pow, abs_pow, Real.log_pow,
      mul_div_assoc]

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1
