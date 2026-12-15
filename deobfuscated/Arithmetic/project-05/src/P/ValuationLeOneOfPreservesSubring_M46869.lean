module
public import P.PermutedDensityOperator_M02563
public import P.ValuationEqOneIffExponentZero_M89840

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
open NumberField IsDedekindDomain w_arith.exists_symplectic_action_with_shift.Core w_arith.exists_symplectic_action_with_shift.DifferentialExactness

variable {L : Type} [Field L] [NumberField L]

theorem valuation_exponent_one (w : IntegralFieldRealization L) : valuation_pow_degree_le_of_total_degree_le w (1 : L) = 0 := by
  unfold valuation_pow_degree_le_of_total_degree_le
  rw [map_one, WithZero.log_one, neg_zero]

theorem valuation_exponent_inv (w : IntegralFieldRealization L) {y : L} (hy : y ≠ 0) : valuation_pow_degree_le_of_total_degree_le w y⁻¹ = -valuation_pow_degree_le_of_total_degree_le w y := by
  have h := submodule_exponent_add w hy (inv_ne_zero hy)
  rw [mul_inv_cancel₀ hy, valuation_exponent_one] at h
  omega

theorem valuation_le_one_of_preserves_subring {w : IntegralFieldRealization L} {γ : L ≃ₐ[ℚ] L} (hγ : preserves_valuation_subring w γ) {y : L}
    (hy : w.valuation L y ≤ 1) : w.valuation L (γ y) ≤ 1 := by
  rw [← sub_add_cancel (γ y) y]
  exact Valuation.map_add_le _ (hγ y hy).le hy

theorem valuation_lt_one_of_preserves_subring {w : IntegralFieldRealization L} {γ : L ≃ₐ[ℚ] L} (hγ : preserves_valuation_subring w γ) {y : L}
    (hy : w.valuation L y < 1) : w.valuation L (γ y) < 1 := by
  rw [← sub_add_cancel (γ y) y]
  exact Valuation.map_add_lt _ (hγ y hy.le) hy

theorem valuation_exponent_map_nonneg {w : IntegralFieldRealization L} {γ : L ≃ₐ[ℚ] L} (hγ : preserves_valuation_subring w γ) {y : L} (hy : y ≠ 0)
    (h : 0 ≤ valuation_pow_degree_le_of_total_degree_le w y) : 0 ≤ valuation_pow_degree_le_of_total_degree_le w (γ y) :=
  (valuation_eq_one_iff_exponent_zero w ((map_ne_zero γ).2 hy)).1.1
    (valuation_le_one_of_preserves_subring hγ ((valuation_eq_one_iff_exponent_zero w hy).1.2 h))

theorem valuation_exponent_aut_pos {w : IntegralFieldRealization L} {γ : L ≃ₐ[ℚ] L} (hγ : preserves_valuation_subring w γ) {y : L} (hy : y ≠ 0)
    (h : 0 < valuation_pow_degree_le_of_total_degree_le w y) : 0 < valuation_pow_degree_le_of_total_degree_le w (γ y) := by
  have h_loc_14829 : γ y ≠ 0 := (map_ne_zero γ).2 hy
  have wed_100 : w.valuation L y < 1 := lt_of_le_of_ne ((valuation_eq_one_iff_exponent_zero w hy).1.2 h.le)
    fun he => by
      have := (valuation_eq_one_iff_exponent_zero w hy).2.1 he
      omega
  have hv' := valuation_lt_one_of_preserves_subring hγ wed_100
  have h1 := (valuation_eq_one_iff_exponent_zero w h_loc_14829).1.1 hv'.le
  have h2 : valuation_pow_degree_le_of_total_degree_le w (γ y) ≠ 0 := fun h0 => hv'.ne ((valuation_eq_one_iff_exponent_zero w h_loc_14829).2.2 h0)
  omega

theorem valuation_exponent_map_eq {w : IntegralFieldRealization L} {γ : L ≃ₐ[ℚ] L} (hγ : preserves_valuation_subring w γ) {y z : L} (hy : y ≠ 0) (hz : z ≠ 0)
    (h : valuation_pow_degree_le_of_total_degree_le w y = valuation_pow_degree_le_of_total_degree_le w z) : valuation_pow_degree_le_of_total_degree_le w (γ y) = valuation_pow_degree_le_of_total_degree_le w (γ z) := by
  have h_loc_14829 : γ y ≠ 0 := (map_ne_zero γ).2 hy
  have h_loc_16058 : γ z ≠ 0 := (map_ne_zero γ).2 hz
  have a := valuation_exponent_map_nonneg hγ (div_ne_zero hy hz) (by rw [submodule_exponent_difference w hy hz]; omega)
  have b := valuation_exponent_map_nonneg hγ (div_ne_zero hz hy) (by rw [submodule_exponent_difference w hz hy]; omega)
  rw [map_div₀, submodule_exponent_difference w h_loc_14829 h_loc_16058] at a
  rw [map_div₀, submodule_exponent_difference w h_loc_16058 h_loc_14829] at b
  omega

theorem valuation_exponent_map_eq_mul {w : IntegralFieldRealization L} {γ : L ≃ₐ[ℚ] L} (hγ : preserves_valuation_subring w γ) {π : L} (hπ : valuation_pow_degree_le_of_total_degree_le w π = 1)
    {y : L} (hy : y ≠ 0) : valuation_pow_degree_le_of_total_degree_le w (γ y) = valuation_pow_degree_le_of_total_degree_le w y * valuation_pow_degree_le_of_total_degree_le w (γ π) := by
  have uniformizer_ne_zero_1 : π ≠ 0 := by
    intro h
    rw [h] at hπ
    simp [valuation_pow_degree_le_of_total_degree_le] at hπ
  obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg (valuation_pow_degree_le_of_total_degree_le w y)
  · have h1 : valuation_pow_degree_le_of_total_degree_le w y = valuation_pow_degree_le_of_total_degree_le w (π ^ n) := by rw [valuation_exponent_pow_1, hπ, hn, mul_one]
    rw [valuation_exponent_map_eq hγ hy (pow_ne_zero                   n uniformizer_ne_zero_1) h1, map_pow, valuation_exponent_pow_1, hn]
  · have h1 : valuation_pow_degree_le_of_total_degree_le w y⁻¹ = valuation_pow_degree_le_of_total_degree_le w (π ^ n) := by rw [valuation_exponent_inv w hy, valuation_exponent_pow_1, hπ, hn, mul_one, neg_neg]
    have h2 := valuation_exponent_map_eq hγ (inv_ne_zero                 hy) (pow_ne_zero n uniformizer_ne_zero_1) h1
    rw [map_inv₀, valuation_exponent_inv w ((map_ne_zero              γ).2 hy), map_pow, valuation_exponent_pow_1] at h2
    rw [hn]
    linear_combination -h2

end w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1

theorem w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.integral_polynomial_model_condition : w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.valuation_invariant_under_automorphism_1 := by
  intro L _ _ w γ hγ y
  obtain ⟨π, uniformizer_valuation_lt_one⟩ := w.valuation_exists_uniformizer L
  have hπ : w_arith.exists_symplectic_action_with_shift.Core.valuation_pow_degree_le_of_total_degree_le w π = 1 := by
    unfold w_arith.exists_symplectic_action_with_shift.Core.valuation_pow_degree_le_of_total_degree_le
    rw [uniformizer_valuation_lt_one]
    simp
  have uniformizer_ne_zero_1 : π ≠ 0 := by
    intro h
    rw [h] at hπ
    simp [w_arith.exists_symplectic_action_with_shift.Core.valuation_pow_degree_le_of_total_degree_le] at hπ
  have hk : 0 < w_arith.exists_symplectic_action_with_shift.Core.valuation_pow_degree_le_of_total_degree_le w (γ π) :=
    w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.valuation_exponent_aut_pos hγ uniformizer_ne_zero_1 (by rw [hπ]; exact one_pos)
  have h1 := w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.valuation_exponent_map_eq_mul hγ hπ ((map_ne_zero γ.symm).2 uniformizer_ne_zero_1)
  rw [AlgEquiv.apply_symm_apply, hπ] at h1
  have val_151 : w_arith.exists_symplectic_action_with_shift.Core.valuation_pow_degree_le_of_total_degree_le w (γ π) = 1 := by
    have ha : 1 ≤ w_arith.exists_symplectic_action_with_shift.Core.valuation_pow_degree_le_of_total_degree_le w (γ.symm π) := by
      by_contra hc
      have hc' : w_arith.exists_symplectic_action_with_shift.Core.valuation_pow_degree_le_of_total_degree_le w (γ.symm π) ≤ 0 := by omega
      nlinarith [mul_le_mul_of_nonneg_right hc' hk.le]
    have hk' : 1 ≤ w_arith.exists_symplectic_action_with_shift.Core.valuation_pow_degree_le_of_total_degree_le w (γ π) := by omega
    nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hk')]
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · have h2 := w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.valuation_exponent_map_eq_mul hγ hπ hy
    rw [val_151, mul_one] at h2
    unfold w_arith.exists_symplectic_action_with_shift.Core.valuation_pow_degree_le_of_total_degree_le at h2
    rw [← WithZero.exp_log ((Valuation.ne_zero_iff (w.valuation L)).2 ((map_ne_zero γ).2 hy)),
      ← WithZero.exp_log ((Valuation.ne_zero_iff (w.valuation L)).2 hy)]
    congr 1
    omega
