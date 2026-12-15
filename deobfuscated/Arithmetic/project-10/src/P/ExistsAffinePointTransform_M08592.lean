module
public import P.ArithmeticComparisonCondition_M18146
import P.WeierstrassMvPolynomialCriterion_M30244
import P.WeierstrassEstimate_M54984
import P.WeierstrassLogEstimate_M84241

@[expose] public section

namespace Corollaries_1

open Filter Topology WeierstrassCurve

private lemma exists_variable_change_of_invariants (W : WeierstrassCurve ℚ) {u : ℚ} (hu : u ≠ 0)
    {A B : ℤ} (hA : -27 * W.c₄ = u ^ 4 * A) (hB : -54 * W.c₆ = u ^ 6 * B) :
    ∃ C : VariableChange ℚ, C • W = curve_of_invariants A B := by
  have abv_100 : u / 6 ≠ 0 := div_ne_zero hu (by norm_num)
  refine ⟨⟨Units.mk0 (u / 6) abv_100, -W.b₂ / 12, -W.a₁ / 2, -(W.a₃ + -W.b₂ / 12 * W.a₁) / 2⟩, ?_⟩
  have hc₄ : W.c₄ = -(u ^ 4 * A) / 27 := by linear_combination (-1 / 27 : ℚ) * hA
  have h_loc_21644 : W.c₆ = -(u ^ 6 * B) / 54 := by linear_combination (-1 / 54 : ℚ) * hB
  have e₄ : W.a₄ - -W.a₁ / 2 * W.a₃ + 2 * (-W.b₂ / 12) * W.a₂ -
      (-(W.a₃ + -W.b₂ / 12 * W.a₁) / 2 + -W.b₂ / 12 * (-W.a₁ / 2)) * W.a₁ +
      3 * (-W.b₂ / 12) ^ 2 - 2 * (-W.a₁ / 2) * (-(W.a₃ + -W.b₂ / 12 * W.a₁) / 2) = -W.c₄ / 48 := by
    simp only [c₄, b₂, b₄]; ring
  have e₆ : W.a₆ + -W.b₂ / 12 * W.a₄ + (-W.b₂ / 12) ^ 2 * W.a₂ + (-W.b₂ / 12) ^ 3 -
      -(W.a₃ + -W.b₂ / 12 * W.a₁) / 2 * W.a₃ - (-(W.a₃ + -W.b₂ / 12 * W.a₁) / 2) ^ 2 -
      -W.b₂ / 12 * (-(W.a₃ + -W.b₂ / 12 * W.a₁) / 2) * W.a₁ = -W.c₆ / 864 := by
    simp only [c₆, b₂, b₄, b₆]; ring
  ext
  · simp only [variableChange_a₁, curve_of_invariants]; ring
  · simp only [variableChange_a₂, curve_of_invariants, b₂]; ring
  · simp only [variableChange_a₃, curve_of_invariants]; ring
  · simp only [variableChange_a₄, curve_of_invariants, Units.val_inv_eq_inv_val, Units.val_mk0]
    rw [e₄, hc₄]; field_simp; ring
  · simp only [variableChange_a₆, curve_of_invariants, Units.val_inv_eq_inv_val, Units.val_mk0]
    rw [e₆, h_loc_21644]; field_simp; ring

private lemma exists_integral_szpiro_model (W : WeierstrassCurve ℚ) (hΔ : W.Δ ≠ 0) :
    ∃ A B : ℤ, weierstrass_invariant A B ≠ 0 ∧ szpiro_pair_condition A B ∧
      ∃ C : VariableChange ℚ, C • W = curve_of_invariants A B := by
  set h_le_4040 : ℕ := W.c₄.den
  set h_loc_3906 : ℕ := W.c₆.den
  have hn : ((h_le_4040 * h_loc_3906 : ℕ) : ℚ) ≠ 0 := by positivity
  have e₄ : W.c₄ * (h_le_4040 : ℚ) = W.c₄.num := Rat.mul_den_eq_num W.c₄
  have e₆ : W.c₆ * (h_loc_3906 : ℚ) = W.c₆.num := Rat.mul_den_eq_num W.c₆
  set A₀ : ℤ := -27 * W.c₄.num * (h_le_4040 : ℤ) ^ 3 * (h_loc_3906 : ℤ) ^ 4
  set B₀ : ℤ := -54 * W.c₆.num * (h_le_4040 : ℤ) ^ 6 * (h_loc_3906 : ℤ) ^ 5
  have hA₀ : (A₀ : ℚ) = -27 * W.c₄ * ((h_le_4040 * h_loc_3906 : ℕ) : ℚ) ^ 4 := by
    simp only [A₀]; push_cast
    linear_combination (27 * (h_le_4040 : ℚ) ^ 3 * (h_loc_3906 : ℚ) ^ 4) * e₄
  have hB₀ : (B₀ : ℚ) = -54 * W.c₆ * ((h_le_4040 * h_loc_3906 : ℕ) : ℚ) ^ 6 := by
    simp only [B₀]; push_cast
    linear_combination (54 * (h_le_4040 : ℚ) ^ 6 * (h_loc_3906 : ℚ) ^ 5) * e₆
  have h_loc_8654 : (weierstrass_invariant A₀ B₀ : ℚ) = -136048896 * ((h_le_4040 * h_loc_3906 : ℕ) : ℚ) ^ 12 * W.Δ := by
    simp only [weierstrass_invariant]; push_cast
    rw [hA₀, hB₀]
    push_cast
    linear_combination 78732 * ((h_le_4040 : ℚ) * h_loc_3906) ^ 12 * W.c_relation
  have h_le_2370 : weierstrass_invariant A₀ B₀ ≠ 0 := by
    intro h
    have : (weierstrass_invariant A₀ B₀ : ℚ) = 0 := by exact_mod_cast h
    rw [h_loc_8654] at this
    exact hΔ ((mul_eq_zero.1 this).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hn)))
  obtain ⟨A, B, v, wed_100, hR, hAv, h_loc_12674⟩ := weierstrass_mv_polynomial_criterion A₀ B₀ h_le_2370
  have hD : weierstrass_invariant A B ≠ 0 := by
    intro h
    apply h_le_2370
    rw [hAv, h_loc_12674]
    simp only [weierstrass_invariant] at h ⊢
    linear_combination v ^ 12 * h
  refine ⟨A, B, hD, hR, exists_variable_change_of_invariants W (u := (v : ℚ) / (h_le_4040 * h_loc_3906 : ℕ))
    (div_ne_zero (by exact_mod_cast wed_100) hn) ?_ ?_⟩
  · have h_loc_21906 : (A₀ : ℚ) = (v : ℚ) ^ 4 * A := by exact_mod_cast hAv
    rw [div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 4 hn)]
    linear_combination h_loc_21906 - hA₀
  · have h_loc_21580 : (B₀ : ℚ) = (v : ℚ) ^ 6 * B := by exact_mod_cast h_loc_12674
    rw [div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 6 hn)]
    linear_combination h_loc_21580 - hB₀

private lemma exists_affine_point_transform {W W' : WeierstrassCurve ℚ}
    (e : W.toAffine.Point ≃+ W'.toAffine.Point) {a b : ℚ} (ha : a ≠ 0)
    (he : ∀ (x y : ℚ) (h : W.toAffine.Nonsingular x y), ∃ (y' : ℚ)
      (h' : W'.toAffine.Nonsingular (a * x + b) y'), e (.some x y h) = .some (a * x + b) y' h') :
    ∃ C : ℝ, ∀ Q : W.toAffine.Point, |(e Q).naiveHeight - Q.naiveHeight| ≤ C := by
  obtain ⟨C, hC⟩ := weierstrass_log_estimate_2 a b ha
  refine ⟨C, fun Q ↦ ?_⟩
  match Q with
  | 0 =>
    have h0 : ∀ V : WeierstrassCurve ℚ, (0 : V.toAffine.Point).naiveHeight = 0 := fun V ↦ by
      rw [Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.xRep_zero]
      simp
    rw [map_zero, h0, h0, sub_self, abs_zero]
    exact (abs_nonneg _).trans (hC 0)
  | .some x y h =>
    obtain ⟨y', h', hxy⟩ := he x y h
    rw [hxy, Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.naiveHeight_eq_logHeight₁,
      Affine.Point.xRep_some, Affine.Point.xRep_some]
    simpa using hC x

private lemma height_comparison_of_affine_equiv (hL : weierstrass_polynomial_condition) {W : WeierstrassCurve ℚ}
    {A B : ℤ} (hD : weierstrass_invariant A B ≠ 0) (e : W.toAffine.Point ≃+ weierstrass_model A B) {a b : ℚ}
    (ha : a ≠ 0)
    (he : ∀ (x y : ℚ) (h : W.toAffine.Nonsingular x y), ∃ (y' : ℚ)
      (h' : (curve_of_invariants A B).toAffine.Nonsingular (a * x + b) y'),
      e (.some x y h) = .some (a * x + b) y' h') (P : W.toAffine.Point) :
    Tendsto (fun m : ℕ ↦ ((2 ^ m) • P).naiveHeight / 4 ^ m) atTop (𝓝 (binary_map_height (e P))) := by
  obtain ⟨C, hC⟩ := exists_affine_point_transform e ha he
  have hdiff : Tendsto (fun m : ℕ ↦ ((2 ^ m) • e P).naiveHeight / 4 ^ m -
      ((2 ^ m) • P).naiveHeight / 4 ^ m) atTop (𝓝 0) := by
    have h_loc_24468 : Tendsto (fun m : ℕ ↦ C / (4 : ℝ) ^ m) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    refine squeeze_zero_norm (fun m ↦ ?_) h_loc_24468
    rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ m)]
    gcongr
    have h := hC ((2 ^ m) • P)
    rwa [map_nsmul] at h
  simpa using (hL A B hD (e P)).sub hdiff

private lemma eq_naive_height_of_coordinates {W : WeierstrassCurve ℚ} (h : W.toAffine.Point → ℝ) (h0 : h 0 = 0)
    (hs : ∀ x y hxy, h (.some x y hxy) = Real.log (max |((x.num : ℤ) : ℝ)| ((x.den : ℕ) : ℝ))) :
    h = fun Q ↦ Q.naiveHeight := by
  funext Q
  match Q with
  | 0 =>
    rw [h0, Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.xRep_zero]
    simp
  | .some x y hxy =>
    rw [hs, Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.xRep_some]
    simp [Rat.logHeight₁_eq_log_max, Nat.cast_max, Nat.cast_natAbs]

theorem weierstrass_height_comparison_1 : height_comparison_condition_3 := by
  intro hL c t hc h_arg_9440 h_loc_21809 W hΔ
  obtain ⟨A, B, hD, hR, C, hC⟩ := exists_integral_szpiro_model W hΔ
  obtain ⟨e, a, b, ha, he⟩ : ∃ e : W.toAffine.Point ≃+ weierstrass_model A B, ∃ a b : ℚ, a ≠ 0 ∧
      ∀ (x y : ℚ) (h : W.toAffine.Nonsingular x y), ∃ (y' : ℚ)
        (h' : (curve_of_invariants A B).toAffine.Nonsingular (a * x + b) y'),
        e (.some x y h) = .some (a * x + b) y' h' := by
    have key : ∀ W₂ : WeierstrassCurve ℚ, C • W = W₂ →
        ∃ e : W.toAffine.Point ≃+ W₂.toAffine.Point, ∃ a b : ℚ, a ≠ 0 ∧
          ∀ (x y : ℚ) (h : W.toAffine.Nonsingular x y), ∃ (y' : ℚ)
            (h' : W₂.toAffine.Nonsingular (a * x + b) y'),
            e (.some x y h) = .some (a * x + b) y' h' := by
      rintro _ rfl
      exact weierstrass_estimate_1 W C
    exact key _ hC
  refine ⟨fun s hs ↦ ?_, fun h h0 hh P hP ↦ ?_⟩
  · have hcard := h_loc_21809 A B hD (s.map e.toEquiv.toEmbedding) (by
      intro Q hQ
      obtain ⟨P, hP, rfl⟩ := Finset.mem_map.1 hQ
      simpa using e.toAddMonoidHom.isOfFinAddOrder (hs P hP))
    simpa using hcard
  · obtain rfl := eq_naive_height_of_coordinates h h0 hh
    rw [(height_comparison_of_affine_equiv hL hD e ha he P).limUnder_eq]
    have hnt : ¬ IsOfFinAddOrder (e P) := by
      intro h
      apply hP
      simpa using e.symm.toAddMonoidHom.isOfFinAddOrder h
    have hei_109 := h_arg_9440 A B hD hR (e P) hnt
    have blo_104 : Real.log 2 ≤ weierstrass_height_1 A B := Real.log_le_log (by norm_num) (le_max_right _ _)
    have hJ' : (1 / 2 : ℝ) ≤ weierstrass_height_1 A B := by linarith [Real.log_two_gt_d9]
    nlinarith

end Corollaries_1
