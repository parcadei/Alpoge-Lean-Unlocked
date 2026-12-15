module
public import P.PermutedDensityOperator_M02563

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
open w_arith.exists_symplectic_action_with_shift.Core NumberField IsDedekindDomain

variable {L : Type} [Field L] [NumberField L]

private theorem normalized_order_eq_log_ratio (w : IntegralFieldRealization L) (q : ℕ) (y : L) :
    exists_invariant_of_bounded_degree w q y = -((WithZero.log (w.valuation L y) : ℤ) : ℝ) / (valuation_pow_degree_le_of_total_degree_le w (q : L) : ℝ) := by
  simp [exists_invariant_of_bounded_degree, valuation_pow_degree_le_of_total_degree_le]

private theorem valuation_exponent_prime_pos {w : IntegralFieldRealization L} {q : ℕ} (hw : Over w q) : (0 : ℝ) < valuation_pow_degree_le_of_total_degree_le w (q : L) := by
  have tan_101 : (q : L) ≠ 0 := Nat.cast_ne_zero.mpr hw.1.ne_zero
  have hlt : w.valuation L (q : L) < 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L) q, HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact hw.2
  have h0 : w.valuation L (q : L) ≠ 0 := (Valuation.ne_zero_iff _).mpr tan_101
  have h := (WithZero.log_lt_log h0 one_ne_zero).2 hlt
  rw [WithZero.log_one] at h
  have : (0 : ℤ) < valuation_pow_degree_le_of_total_degree_le w (q : L) := by
    unfold valuation_pow_degree_le_of_total_degree_le
    omega
  exact_mod_cast this

private theorem local_weight_eq_zero (w : IntegralFieldRealization L) (q : ℕ) {y : L} (h : w.valuation L y = 1) :
    exists_invariant_of_bounded_degree w q y = 0 := by
  rw [normalized_order_eq_log_ratio, h, WithZero.log_one]
  simp

private theorem invariant_pos_of_valuation_lt_one {w : IntegralFieldRealization L} {q : ℕ} (hw : Over w q) {y : L} (hy : y ≠ 0)
    (h : w.valuation L y < 1) : 0 < exists_invariant_of_bounded_degree w q y := by
  have h0 : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  have hl := (WithZero.log_lt_log h0 one_ne_zero).2 h
  rw [WithZero.log_one] at hl
  rw [normalized_order_eq_log_ratio]
  have : (0 : ℝ) < -((WithZero.log (w.valuation L y) : ℤ) : ℝ) := by
    have : ((WithZero.log (w.valuation L y) : ℤ) : ℝ) < 0 := by exact_mod_cast hl
    linarith
  exact div_pos this (valuation_exponent_prime_pos hw)

private theorem invariant_neg_of_one_lt_valuation {w : IntegralFieldRealization L} {q : ℕ} (hw : Over w q) {y : L}
    (h : 1 < w.valuation L y) : exists_invariant_of_bounded_degree w q y < 0 := by
  have h0 : w.valuation L y ≠ 0 := ne_of_gt (lt_trans zero_lt_one h)
  have hl := (WithZero.log_lt_log one_ne_zero h0).2 h
  rw [WithZero.log_one] at hl
  rw [normalized_order_eq_log_ratio]
  have : -((WithZero.log (w.valuation L y) : ℤ) : ℝ) < 0 := by
    have : (0 : ℝ) < ((WithZero.log (w.valuation L y) : ℤ) : ℝ) := by exact_mod_cast hl
    linarith
  exact div_neg_of_neg_of_pos this (valuation_exponent_prime_pos hw)

private theorem normalized_valuation_inv (w : IntegralFieldRealization L) (q : ℕ) (y : L) : exists_invariant_of_bounded_degree w q y⁻¹ = -exists_invariant_of_bounded_degree w q y := by
  rw [normalized_order_eq_log_ratio, normalized_order_eq_log_ratio, map_inv₀, WithZero.log_inv]
  push_cast
  ring

private theorem normalized_valuation_neg_inv_sq (w : IntegralFieldRealization L) (q : ℕ) (y : L) : exists_invariant_of_bounded_degree w q (-(y ^ 2)⁻¹) = -2 * exists_invariant_of_bounded_degree w q y := by
  rw [normalized_order_eq_log_ratio, normalized_order_eq_log_ratio, Valuation.map_neg, map_inv₀, map_pow, WithZero.log_inv, WithZero.log_pow]
  simp only [nsmul_eq_mul, Int.cast_neg, Int.cast_mul, Int.cast_natCast]
  push_cast
  ring

theorem number_field_local_estimate_1 : exists_transform_with_valuation_le_one := by
  intro L _ _ w q y hy0 hy1 hw
  have h_loc_11266 : (1 : L) - y ≠ 0 := sub_ne_zero.2 (Ne.symm hy1)
  have h_loc_15234 : exists_invariant_of_bounded_degree w q 1 = 0 := local_weight_eq_zero w q (map_one _)
  have h_loc_16031 : exists_invariant_of_bounded_degree w q (-1) = 0 := local_weight_eq_zero w q (by rw [Valuation.map_neg, map_one])
  rcases lt_trichotomy (w.valuation L y) 1 with h | h | h
  ·
    have hv1 : w.valuation L (1 - y) = 1 := Valuation.map_one_sub_of_lt _ h
    have hpos := invariant_pos_of_valuation_lt_one hw hy0 h
    have h1 := local_weight_eq_zero w q hv1
    refine ⟨0, by simpa [coordinate_transform_triple] using h.le, ?_, fun hu => absurd hu.1 h.ne⟩
    simp only [local_value, coordinate_transform_triple, triple_transform, Matrix.cons_val_zero, h1, h_loc_15234]
    simp only [max_def]
    split_ifs <;> linarith
  ·
    have hle : w.valuation L (1 - y) ≤ 1 := Valuation.map_sub_le _ (map_one _).le h.le
    have h0 := local_weight_eq_zero w q h
    rcases hle.lt_or_eq with h' | h'
    · have hpos := invariant_pos_of_valuation_lt_one hw h_loc_11266 h'
      refine ⟨1, by simpa [coordinate_transform_triple] using h'.le, ?_, fun hu => absurd hu.2 h'.ne⟩
      simp only [local_value, coordinate_transform_triple, triple_transform, Matrix.cons_val_one, Matrix.cons_val_zero, h0, h_loc_16031]
      simp only [max_def]
      split_ifs <;> linarith
    · have h1 := local_weight_eq_zero w q h'
      refine ⟨0, by simpa [coordinate_transform_triple] using h.le, ?_, fun _ => by simpa [coordinate_transform_triple] using h0⟩
      simp only [local_value, coordinate_transform_triple, triple_transform, Matrix.cons_val_zero, h0, h1, h_loc_15234]
      simp only [max_def]
      split_ifs <;> linarith
  ·
    have hv1 : w.valuation L (1 - y) = w.valuation L y := by
      rw [Valuation.map_sub_eq_of_lt_right _ (by rwa [map_one])]
    have hneg := invariant_neg_of_one_lt_valuation hw h
    have h_gt_3 := invariant_neg_of_one_lt_valuation hw (hv1 ▸ h)
    refine ⟨2, ?_, ?_, fun hu => absurd hu.1 h.ne'⟩
    · change w.valuation L y⁻¹ ≤ 1
      rw [map_inv₀]
      exact (inv_lt_one_of_one_lt₀ h).le
    · change local_value (exists_invariant_of_bounded_degree w q) y = exists_invariant_of_bounded_degree w q y⁻¹ - exists_invariant_of_bounded_degree w q (-(y ^ 2)⁻¹)
      rw [normalized_valuation_inv, normalized_valuation_neg_inv_sq, local_value]
      have wed_100 := normalized_order_eq_log_ratio w q (1 - y)
      rw [hv1, ← normalized_order_eq_log_ratio] at wed_100
      rw [wed_100]
      simp only [max_def]
      split_ifs <;> linarith

end w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
