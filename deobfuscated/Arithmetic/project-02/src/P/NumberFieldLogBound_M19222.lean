module
public import P.PolynomialAtlasIndexCondition_M01166

public section

namespace w_arith.scalar_extension_condition_1.FramePoleData

open NumberField

private lemma sum_log_finite_places {F : Type} [Field F] [NumberField F] {x : F}
    (hx : x ≠ 0) :
    ∑ᶠ w : FinitePlace F, Real.log (w x) =
      -∑ v : InfinitePlace F, v.mult * Real.log (v x) := by
  have hinf (v : InfinitePlace F) : 0 < v x := v.pos_iff.mpr hx
  have hfin (w : FinitePlace F) : 0 < w x := w.pos_iff.mpr hx
  have height_bound_prod := prod_abs_eq_one hx
  have h := congrArg Real.log height_bound_prod
  rw [Real.log_mul (left_ne_zero_of_mul_eq_one height_bound_prod) (right_ne_zero_of_mul_eq_one height_bound_prod),
    Real.log_prod fun v _ ↦ (pow_pos (hinf v) _).ne', Real.log_finprod hfin, Real.log_one] at h
  simp only [Real.log_pow] at h
  linarith

theorem number_field_log_bound_9 : place_log_sum_nat_ratio := by
  intro F _ _ U q hU hq
  have hU₀ : (U : ℝ) ≠ 0 := (Nat.cast_pos.mpr hU).ne'
  have hq₀ : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
  have h_loc_2456 : ∑ v : InfinitePlace F, (v.mult : ℝ) = Module.finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hinf : ∑ v : InfinitePlace F, v.mult * Real.log (v ((U : F) / q)) =
      Module.finrank ℚ F * (Real.log U - Real.log q) := by
    simp only [map_div₀, InfinitePlace.map_natCast, ← Finset.sum_mul, h_loc_2456,
      Real.log_div hU₀ hq₀]
  have hfin : ∑ᶠ w : FinitePlace F, Real.log (w (1 / (U : F))) =
      Module.finrank ℚ F * Real.log U := by
    simp only [one_div, map_inv₀, Real.log_inv, finsum_neg_distrib,
      sum_log_finite_places (Nat.cast_ne_zero.mpr hU.ne' : (U : F) ≠ 0),
      InfinitePlace.map_natCast, ← Finset.sum_mul, h_loc_2456, neg_neg]
  rw [hinf, hfin]
  ring

end w_arith.scalar_extension_condition_1.FramePoleData
