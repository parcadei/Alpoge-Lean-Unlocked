module
public import P.TwoCubic_M22568

public section

namespace Corollaries_1

open Real MeasureTheory Set

private lemma sqrt_add_three_le {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    √(p + q + r) ≤ √p + √q + √r := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [Real.sq_sqrt hp, Real.sq_sqrt hq, Real.sq_sqrt hr, Real.sqrt_nonneg p,
    Real.sqrt_nonneg q, Real.sqrt_nonneg r, mul_nonneg (Real.sqrt_nonneg p) (Real.sqrt_nonneg q),
    mul_nonneg (Real.sqrt_nonneg p) (Real.sqrt_nonneg r),
    mul_nonneg (Real.sqrt_nonneg q) (Real.sqrt_nonneg r)]

private lemma interval_integrable_abs_sub_rpow (a : ℝ) {r : ℝ} (hr : -1 < r) (u v : ℝ) :
    IntervalIntegrable (fun t : ℝ => |t - a| ^ r) volume u v := by
  have key : ∀ c : ℝ, IntervalIntegrable (fun t : ℝ => |t - a| ^ r) volume a c := by
    intro c
    rcases le_total a c with hac | hca
    · have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := c - a) hr).comp_sub_right a
      simp only [zero_add, sub_add_cancel] at h
      rw [intervalIntegrable_iff] at h ⊢
      refine h.congr_fun (fun t ht => ?_) measurableSet_uIoc
      rw [uIoc_of_le hac] at ht
      simp only [abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
    · have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := a - c) hr).comp_sub_left a
      simp only [sub_zero, sub_sub_cancel] at h
      rw [intervalIntegrable_iff] at h ⊢
      refine h.congr_fun (fun t ht => ?_) measurableSet_uIoc
      rw [uIoc_of_ge hca] at ht
      simp only [abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub]
  exact (key u).symm.trans (key v)

private lemma integrable_inv_sqrt_abs_sub (a : ℝ) {u v : ℝ} (huv : u ≤ v) :
    IntegrableOn (fun t : ℝ => (√|t - a|)⁻¹) (Icc u v) := by
  have h := (intervalIntegrable_iff_integrableOn_Icc_of_le huv).mp
    (interval_integrable_abs_sub_rpow a (r := -(1 / 2)) (by norm_num) u v)
  refine h.congr_fun (fun t _ => ?_) measurableSet_Icc
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (abs_nonneg _)]

private lemma inv_sqrt_cubic_le {x y z : ℂ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    {t v : ℝ} (wed_100 : 0 < v) (hfv : (v : ℂ) = 4 * ((t : ℂ) - x) * ((t : ℂ) - y) * ((t : ℂ) - z))
    (htx : t ≠ x.re) (h_loc_18247 : t ≠ y.re) (h_loc_7232 : t ≠ z.re) :
    (√v)⁻¹ ≤ √‖(4 * (x - y) * (x - z))⁻¹‖ * (√|t - x.re|)⁻¹ +
      √‖(4 * (y - x) * (y - z))⁻¹‖ * (√|t - y.re|)⁻¹ +
      √‖(4 * (z - x) * (z - y))⁻¹‖ * (√|t - z.re|)⁻¹ := by
  have height_cons_one_le_sum : (v : ℂ) ≠ 0 := by exact_mod_cast wed_100.ne'
  have has_deriv_at_linear_exp_action : (t : ℂ) - x ≠ 0 := fun h => height_cons_one_le_sum (by rw [hfv, h]; ring)
  have exists_gl_of_dyadic_inverse : (t : ℂ) - y ≠ 0 := fun h => height_cons_one_le_sum (by rw [hfv, h]; ring)
  have derivation_eq_on_transcendence_basis : (t : ℂ) - z ≠ 0 := fun h => height_cons_one_le_sum (by rw [hfv, h]; ring)
  have h_ne_zero_765 : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have integer_matrix_extension_factor : x - z ≠ 0 := sub_ne_zero.mpr hxz
  have h_ne_zero_409 : y - z ≠ 0 := sub_ne_zero.mpr hyz
  have h_ne_zero_242 : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  have h_ne_zero_137 : z - x ≠ 0 := sub_ne_zero.mpr hxz.symm
  have h_ne_zero_972 : z - y ≠ 0 := sub_ne_zero.mpr hyz.symm
  have hsplit : (v : ℂ)⁻¹ = (4 * (x - y) * (x - z))⁻¹ / ((t : ℂ) - x) +
      (4 * (y - x) * (y - z))⁻¹ / ((t : ℂ) - y) + (4 * (z - x) * (z - y))⁻¹ / ((t : ℂ) - z) := by
    rw [hfv]
    field_simp
    ring
  have term : ∀ (w A : ℂ), (t : ℂ) - w ≠ 0 → t ≠ w.re →
      ‖A / ((t : ℂ) - w)‖ ≤ ‖A‖ / |t - w.re| := by
    intro w A hw hlo_166
    rw [norm_div]
    refine div_le_div_of_nonneg_left (norm_nonneg _) (abs_pos.mpr (sub_ne_zero.mpr hlo_166)) ?_
    have := Complex.abs_re_le_norm ((t : ℂ) - w)
    simpa using this
  have hnorm : v⁻¹ ≤ ‖(4 * (x - y) * (x - z))⁻¹‖ / |t - x.re| +
      ‖(4 * (y - x) * (y - z))⁻¹‖ / |t - y.re| + ‖(4 * (z - x) * (z - y))⁻¹‖ / |t - z.re| := by
    have h1 : v⁻¹ = ‖(v : ℂ)⁻¹‖ := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos wed_100]
    rw [h1, hsplit]
    refine (norm_add₃_le).trans ?_
    gcongr
    · exact term x _ has_deriv_at_linear_exp_action htx
    · exact term y _ exists_gl_of_dyadic_inverse h_loc_18247
    · exact term z _ derivation_eq_on_transcendence_basis h_loc_7232
  have hs : ∀ (A : ℂ) (u : ℝ), √(‖A‖ / |u|) = √‖A‖ * (√|u|)⁻¹ := by
    intro A u
    rw [Real.sqrt_div' _ (abs_nonneg u), div_eq_mul_inv]
  calc (√v)⁻¹ = √v⁻¹ := (Real.sqrt_inv v).symm
    _ ≤ √(‖(4 * (x - y) * (x - z))⁻¹‖ / |t - x.re| +
        ‖(4 * (y - x) * (y - z))⁻¹‖ / |t - y.re| +
        ‖(4 * (z - x) * (z - y))⁻¹‖ / |t - z.re|) := Real.sqrt_le_sqrt hnorm
    _ ≤ _ := by
      rw [← hs, ← hs, ← hs]
      exact sqrt_add_three_le (by positivity) (by positivity) (by positivity)

private lemma exists_weierstrass_cubic_tail_bounds (W : WeierstrassCurve ℝ) : ∃ M : ℝ, 1 ≤ M ∧
    (∀ x, x ≤ -M → twoCubic_1 W x < 0) ∧ (∀ x, M ≤ x → x ^ 3 ≤ twoCubic_1 W x) := by
  set B := |W.b₂| + 2 * |W.b₄| + |W.b₆| with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨B + 1, by linarith, ?_, ?_⟩ <;> intro x hx
  all_goals
    have hx1 : 1 ≤ |x| := by
      rcases le_or_gt 0 x with h | h
      · rw [abs_of_nonneg h]; linarith
      · rw [abs_of_neg h]; linarith
    have hxx : |x| ≤ x ^ 2 := by
      rw [← sq_abs]; nlinarith
    have h_mem_588 : |W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆| ≤ B * x ^ 2 := by
      calc |W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆|
          ≤ |W.b₂ * x ^ 2| + |2 * W.b₄ * x| + |W.b₆| := abs_add_three _ _ _
        _ = |W.b₂| * x ^ 2 + 2 * |W.b₄| * |x| + |W.b₆| := by
          rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg (sq_nonneg x)]
        _ ≤ |W.b₂| * x ^ 2 + 2 * |W.b₄| * x ^ 2 + |W.b₆| * x ^ 2 := by
          have hx2 : 1 ≤ x ^ 2 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_left hxx (abs_nonneg W.b₄),
            mul_le_mul_of_nonneg_left hx2 (abs_nonneg W.b₆)]
        _ = B * x ^ 2 := by rw [hB]; ring
    have hr := abs_le.mp h_mem_588
    unfold twoCubic_1
  · have hxn : x < 0 := by linarith
    have : B * x ^ 2 ≤ (-x - 1) * x ^ 2 := by nlinarith
    nlinarith
  · have : B * x ^ 2 ≤ (x - 1) * x ^ 2 := by nlinarith
    nlinarith

theorem weierstrass_integrability_theorem : integrable_on_inv_sqrt_two_cubic := by
  intro W hΔ
  have hcont : Continuous (twoCubic_1 W) := by unfold twoCubic_1; fun_prop
  have hmeas : AEStronglyMeasurable (fun x : ℝ => (√(twoCubic_1 W x))⁻¹) volume :=
    (hcont.sqrt.measurable.inv).aestronglyMeasurable
  obtain ⟨M, hM1, hneg, hpos⟩ := exists_weierstrass_cubic_tail_bounds W
  have hsub : {x : ℝ | 0 < twoCubic_1 W x} ⊆ Icc (-M) M ∪ Ioi M := by
    intro x hx
    have : -M ≤ x := by
      by_contra h
      exact absurd (hneg x (by linarith)) (not_lt.mpr (le_of_lt hx))
    rcases le_or_gt x M with h | h
    · exact Or.inl ⟨this, h⟩
    · exact Or.inr h
  refine IntegrableOn.mono_set (IntegrableOn.union ?_ ?_) hsub
  · set P := W.twoTorsionPolynomial
    have ha : P.a ≠ 0 := by simp [P, WeierstrassCurve.twoTorsionPolynomial]
    have hsplit : (P.toPoly.map Complex.ofRealHom).Splits := IsAlgClosed.splits _
    obtain ⟨x, y, z, h3⟩ := (Cubic.splits_iff_roots_eq_three (φ := Complex.ofRealHom) ha).mp hsplit
    have hd : P.discr ≠ 0 := by
      rw [WeierstrassCurve.twoTorsionPolynomial_discr]
      exact mul_ne_zero (by norm_num) hΔ
    obtain ⟨hxy, hxz, hyz⟩ := (Cubic.discr_ne_zero_iff_roots_ne ha h3).mp hd
    have hb := Cubic.b_eq_three_roots ha h3
    have hc := Cubic.c_eq_three_roots ha h3
    have hd' := Cubic.d_eq_three_roots ha h3
    simp only [P, WeierstrassCurve.twoTorsionPolynomial, Complex.ofRealHom_eq_coe] at hb hc hd'
    push_cast at hb hc hd'
    have com_102 : ∀ t : ℝ, ((twoCubic_1 W t : ℝ) : ℂ) =
        4 * ((t : ℂ) - x) * ((t : ℂ) - y) * ((t : ℂ) - z) := by
      intro t
      unfold twoCubic_1
      push_cast
      linear_combination (t : ℂ) ^ 2 * hb + (t : ℂ) * hc + hd'
    set G : ℝ → ℝ := fun t => √‖(4 * (x - y) * (x - z))⁻¹‖ * (√|t - x.re|)⁻¹ +
      √‖(4 * (y - x) * (y - z))⁻¹‖ * (√|t - y.re|)⁻¹ +
      √‖(4 * (z - x) * (z - y))⁻¹‖ * (√|t - z.re|)⁻¹ with hG
    have h_loc_10984 : -M ≤ M := by linarith
    have h_mem_879 : IntegrableOn G (Icc (-M) M) :=
      (((integrable_inv_sqrt_abs_sub x.re h_loc_10984).const_mul _).add
        ((integrable_inv_sqrt_abs_sub y.re h_loc_10984).const_mul _)).add
        ((integrable_inv_sqrt_abs_sub z.re h_loc_10984).const_mul _)
    have eva_108 : ∀ a : ℝ, ∀ᵐ t ∂volume, t ≠ a := by
      intro a
      rw [ae_iff]
      simp
    refine Integrable.mono' h_mem_879 hmeas.restrict (ae_restrict_of_ae ?_)
    filter_upwards [eva_108 x.re, eva_108 y.re, eva_108 z.re] with t htx h_loc_18247 h_loc_7232
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    rcases le_or_gt (twoCubic_1 W t) 0 with hle | hgt
    · rw [Real.sqrt_eq_zero'.mpr hle, inv_zero, hG]
      positivity
    · exact inv_sqrt_cubic_le hxy hxz hyz hgt (com_102 t) htx h_loc_18247 h_loc_7232
  · have first_period_eq : 0 < M := by linarith
    refine Integrable.mono'     (integrableOn_Ioi_rpow_of_lt (by norm_num : (-(3 / 2) : ℝ) < -1) first_period_eq)
      hmeas.restrict (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_)
    have hx3 : x ^ 3 ≤ twoCubic_1  W x := hpos x (le_of_lt hx)
    replace hx : 0 < x := first_period_eq.trans hx
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    have ten_101 : x ^ (-(3 / 2) : ℝ) = (x * √x)⁻¹ := by
      rw [Real.rpow_neg hx.le,  show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx,
        Real.rpow_one, Real.sqrt_eq_rpow]
    have scaled_root_bound : x * √x = √(x ^ 2 * x) := by
      rw [Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.le]
    rw [ten_101]
    refine inv_anti₀ (by positivity) ?_
    rw [scaled_root_bound]
    exact Real.sqrt_le_sqrt     (by nlinarith)

end Corollaries_1
