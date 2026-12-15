module
public import P.ShortWeierstrassForm_M43139

@[expose] public section

namespace Corollaries_1

open IsDedekindDomain NumberField WeierstrassCurve Module

variable {K : Type} [Field K] {val : Valuation K (WithZero (Multiplicative ℤ))}
  {W : WeierstrassCurve K}

private lemma two_cubic_of_short_form (hW : ShortWeierstrassForm val W) (x : K) :
    twoCubic_1 W x = 4 * (x ^ 3 + W.a₄ * x + W.a₆) := by
  simp only [twoCubic_1, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, hW.a₁_eq,
    hW.a₂_eq, hW.a₃_eq]
  ring

private lemma valuation_four_eq_one (hW : ShortWeierstrassForm val W) : val (4 : K) = 1 := by
  have h : (4 : K) = 2 * 2 := by norm_num
  rw [h, map_mul, hW.quadratic_discr_eq_leading_mul_diff_sq, one_mul]

private lemma two_cubic_integral (hW : ShortWeierstrassForm val W) {x : K} (hx : val x ≤ 1) :
    val (twoCubic_1 W x) ≤ 1 := by
  rw [two_cubic_of_short_form hW, map_mul, valuation_four_eq_one hW, one_mul]
  refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans (max_le ?_ ?_))
    hW.val_a_six_le_one)
  · rw [map_pow]
    exact pow_le_one' hx 3
  · rw [map_mul]
    exact mul_le_one' hW.val_a_four_le_one hx

private lemma two_cubic_valuation_of_one_lt (hW : ShortWeierstrassForm val W) {x : K} (hx : 1 < val x) :
    val (twoCubic_1 W x) = val x ^ 3 := by
  rw [two_cubic_of_short_form hW, map_mul, valuation_four_eq_one hW, one_mul, add_assoc]
  have hei_109 : val (W.a₄ * x + W.a₆) < val (x ^ 3) := by
    have h1 : val (W.a₄ * x + W.a₆) ≤ val x := by
      refine (Valuation.map_add _ _ _).trans (max_le ?_ (hW.val_a_six_le_one.trans hx.le))
      rw [map_mul]
      exact mul_le_of_le_one_left' hW.val_a_four_le_one
    refine h1.trans_lt ?_
    rw [map_pow]
    calc val x = val x ^ 1 := (pow_one _).symm
      _ < val x ^ 3 := pow_lt_pow_right₀ hx (by norm_num)
  rw [Valuation.map_add_eq_of_lt_left _ hei_109, map_pow]

open Classical in
private lemma valuation_torsion_invariant_product (hW : ShortWeierstrassForm val W) (p : ℕ) (T : W.toAffine.Point) :
    val (torsion_point_invariant W p T) = (∏ k ∈ Finset.Ico 1 p, val (twoCubic_1 W ((k • T).xRep 0))) ^ 2 := by
  rw [torsion_point_invariant, map_div₀, map_pow, map_pow, hW.discriminant_eq, one_pow, div_one, map_prod]

open Classical in
theorem valuation_torsion_invariant_le_one (hW : ShortWeierstrassForm val W) {p : ℕ} {T : W.toAffine.Point}
    (h : ∀ k ∈ Finset.Ico 1 p, val ((k • T).xRep 0) ≤ 1) :
    val (torsion_point_invariant W p T) ≤ 1 := by
  rw [valuation_torsion_invariant_product hW]
  exact pow_le_one' (Finset.prod_le_one fun k hk => two_cubic_integral hW (h k hk)) 2

open Classical in
theorem valuation_torsion_invariant (hW : ShortWeierstrassForm val W) {p : ℕ} {T : W.toAffine.Point}
    (h : ∀ k ∈ Finset.Ico 1 p, 1 < val ((k • T).xRep 0)) :
    val (torsion_point_invariant W p T) = ∏ k ∈ Finset.Ico 1 p, val ((k • T).xRep 0) ^ 6 := by
  rw [valuation_torsion_invariant_product hW, Finset.prod_congr rfl fun k hk => two_cubic_valuation_of_one_lt hW (h k hk),
    ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← pow_mul]

end Corollaries_1
