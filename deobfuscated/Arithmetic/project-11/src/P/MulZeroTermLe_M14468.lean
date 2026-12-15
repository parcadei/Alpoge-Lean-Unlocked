import P.AffineRelationSystem_M56484

namespace ExplicitBounds_1.ArithmeticGrowth
open w_arith

theorem le_sub_reciprocal_mul_of_gap {a τ t e R J : ℝ} (blo_104 : 0 ≤ J) (ha : a ≤ τ * J)
    (ht : τ + e ≤ t) (he : 1 / R ≤ e) :
    a ≤ (t - 1 / R) * J :=
  ha.trans (mul_le_mul_of_nonneg_right (by linarith) blo_104)

theorem le_gap_mul_index {a t R J : ℝ} (ht : t = 1) (blo_104 : 0 ≤ J) (ha : a ≤ J / 4)
    (hR : 24 ≤ R) :
    a ≤ (t - 1 / R) * J := by
  subst ht
  have h1 : 1 / R ≤ 3 / 4 := by rw [div_le_iff₀ (by linarith)]; linarith
  nlinarith [mul_le_mul_of_nonneg_right h1 blo_104]

theorem double_le_gap_mul_index {a t R J : ℝ} (ht : t = 1) (blo_104 : 0 ≤ J)
    (ha : a ≤ J / 4) (hR : 24 ≤ R) :
    2 * a ≤ (t - 1 / R) * J := by
  subst ht
  have h1 : 1 / R ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  nlinarith [mul_le_mul_of_nonneg_right h1 blo_104]

theorem mul_zero_term_le {Q J : ℝ} (blo_104 : 0 ≤ J) : Q * w_arith.derivation_finset_prod 0 ≤ J := by
  rwa [show w_arith.derivation_finset_prod 0 = 0 by simp [w_arith.derivation_finset_prod], mul_zero]

theorem mul_le_of_scale_bounds_1 {a L Q R J e : ℝ} (hQ : 0 ≤ Q) (ha : a ≤ L) (hL : L + 2 ≤ e * R)
    (he : e ≤ 1 / 12) (hR : 0 < R) (blo_104 : (Q + 1) * R ≤ J) : Q * a ≤ J := by
  have h1 : L ≤ R := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left (ha.trans h1) hQ]

theorem scaled_index_le {a L Q Q' R J e : ℝ} (hQ : 0 ≤ Q) (ha : a ≤ J / Q' + L)
    (hQ' : (Q + 1) * R ≤ Q') (hR : 24 ≤ R) (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12)
    (blo_104 : (Q + 1) * R ≤ J) : Q * a ≤ J := by
  have h_lt_205 : 0 < R := by linarith
  have h_loc_16021 : 0 ≤ J := by nlinarith
  have h_lt_518 : 0 < Q' := by nlinarith
  have h1 : Q * (J / Q') ≤ J / R := by
    rw [mul_div_assoc', div_le_div_iff₀ h_lt_518 h_lt_205]
    nlinarith [mul_le_mul_of_nonneg_left hQ' h_loc_16021]
  have h2 : J / R ≤ J / 24 := div_le_div_of_nonneg_left h_loc_16021 (by norm_num) hR
  have h3 : L ≤ R / 12 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h3 hQ, mul_le_mul_of_nonneg_left ha hQ]

theorem integer_height_le_log_1 (k : ℕ) {a B : ℕ} (h : a ≤ B) :
    w_arith.derivation_finset_prod (a : ℤ) ≤ (k + 1 : ℝ) * Real.log ((B + 2) * (k + 1)) := by
  have h_lt_297 : (a : ℝ) ≤ B := by exact_mod_cast h
  have h1 : (1 : ℝ) ≤ ((B : ℝ) + 2) * (k + 1) := by
    nlinarith [(B.cast_nonneg : (0 : ℝ) ≤ B), (k.cast_nonneg : (0 : ℝ) ≤ k)]
  have hmax : max 1 |((a : ℤ) : ℝ)| ≤ ((B : ℝ) + 2) * (k + 1) := by
    refine max_le h1 ?_
    rw [Int.cast_natCast, abs_of_nonneg a.cast_nonneg]
    nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  have h2 : w_arith.derivation_finset_prod (a : ℤ) ≤ Real.log (((B : ℝ) + 2) * (k + 1)) :=
    Real.log_le_log (one_pos.trans_le (le_max_left _ _)) hmax
  nlinarith [Real.log_nonneg h1, (k.cast_nonneg : (0 : ℝ) ≤ k)]

end ExplicitBounds_1.ArithmeticGrowth
