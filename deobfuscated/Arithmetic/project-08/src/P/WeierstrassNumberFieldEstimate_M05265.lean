module
public import P.AffinePointParameter_M57350

@[expose] public section

namespace Corollaries_1

open WeierstrassCurve

private lemma mul_congr_mod_maximal_ideal {L : Type} [Field L] {v : AbsoluteValue L ℝ}
    (wed_100 : IsNonarchimedean v) {a b c d : L} (ha : v a ≤ 1) (hd : v d ≤ 1)
    (hab : v (a - b) < 1) (hcd : v (c - d) < 1) : v (a * c - b * d) < 1 := by
  have h1 : v (a * (c - d)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (v.nonneg _) ha) hcd
  have h2 : v ((a - b) * d) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (v.nonneg _) hd) hab
  have h : a * c - b * d = a * (c - d) + (a - b) * d := by ring
  rw [h]
  exact lt_of_le_of_lt (wed_100 _ _) (max_lt h1 h2)

private lemma nonarchimedean_le_one_of_close {L : Type} [Field L] {v : AbsoluteValue L ℝ}
    (wed_100 : IsNonarchimedean v) {a b : L} (hb : v b ≤ 1) (hab : v (a - b) < 1) : v a ≤ 1 := by
  have h : a = (a - b) + b := by ring
  rw [h]
  exact (wed_100 _ _).trans (max_le hab.le hb)

private lemma pow_aut_congr_mod_maximal_ideal {F L : Type} [Field F] [Field L] [Algebra F L]
    {v : AbsoluteValue L ℝ} (wed_100 : IsNonarchimedean v) {σ : L ≃ₐ[F] L}
    (hσ : ∀ x, v x ≤ 1 → v (σ x - x) < 1) (n : ℕ) :
    ∀ x, v x ≤ 1 → v ((σ ^ n) x - x) < 1 := by
  induction n with
  | zero => intro x _; simp
  | succ n ih =>
    intro x hx
    have h1 := hσ x hx
    have h2 : v (σ x) ≤ 1 := nonarchimedean_le_one_of_close wed_100 hx h1
    rw [pow_succ, AlgEquiv.mul_apply]
    have h : (σ ^ n) (σ x) - x = ((σ ^ n) (σ x) - σ x) + (σ x - x) := by ring
    rw [h]
    exact lt_of_le_of_lt (wed_100 _ _) (max_lt (ih _ h2) h1)

private lemma valuation_prod_sub_pow_lt_one {L : Type} [Field L] {v : AbsoluteValue L ℝ}
    (wed_100 : IsNonarchimedean v) {f : ℕ → L} {b : L} (hb : v b ≤ 1)
    (hf : ∀ j, v (f j - b) < 1) (n : ℕ) :
    v (∏ j ∈ Finset.range n, f j - b ^ n) < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, pow_succ]
    have admissible_forms_criterion : v (b ^ n) ≤ 1 := by
      rw [map_pow]
      exact pow_le_one₀ (v.nonneg _) hb
    exact mul_congr_mod_maximal_ideal wed_100 (nonarchimedean_le_one_of_close wed_100 admissible_forms_criterion ih) hb ih (hf n)

open scoped Classical in
private lemma galois_action_x_rep {F : Type} [Field F] (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : weierstrass_representation_space W) :
    (galois_action_on_points W σ P).xRep 0 = σ (P.xRep 0) := by
  cases P with
  | zero => exact (map_one σ).symm
  | some x y h => rfl

open scoped Classical in
private lemma x_rep_pow_smul_eq_galois {F : Type} [Field F] (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : weierstrass_representation_space W) (c : ℤ)
    (hP : galois_action_on_points W σ P = c • P) (n : ℕ) :
    ((c ^ n) • P).xRep 0 = (σ ^ n) (P.xRep 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (c ^ (n + 1)) • P = galois_action_on_points W σ ((c ^ n) • P) := by
      rw [map_zsmul, hP, smul_smul, ← pow_succ]
    rw [h, galois_action_x_rep, ih, pow_succ', AlgEquiv.mul_apply]

open scoped Classical in
theorem weierstrass_number_field_estimate_10 : weierstrass_reduction_condition_29 := by
  intro F _ _ W v δ p σ P c wed_100 hΔ _ _ _ hδ hσ hP hX
  set W' := W.baseChange (AlgebraicClosure F) with hW'
  have h_loc_21985 : W'.Δ = algebraMap F _ W.Δ := by simp [W', WeierstrassCurve.baseChange]
  have hb₂ : W'.b₂ = algebraMap F _ W.b₂ := by simp [W', WeierstrassCurve.baseChange]
  have h_ne_zero_178 : δ ^ 12 ≠ 0 := by
    rw [hδ, h_loc_21985]
    exact (map_ne_zero _).mpr hΔ
  have prime_bound_le : δ ^ 2 ≠ 0 := by
    intro h0
    apply h_ne_zero_178
    rw [show 12 = 2 * 6 by norm_num, pow_mul, h0, zero_pow (by norm_num)]
  set η := σ (δ ^ 2) / δ ^ 2 with h_arg_1263
  have h_loc_1000 : ∀ n : ℕ, (σ ^ n) (δ ^ 2) = (∏ j ∈ Finset.range n, (σ ^ j) η) * δ ^ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, AlgEquiv.mul_apply, show σ (δ ^ 2) = η * δ ^ 2 from
        (div_mul_cancel₀ _ prime_bound_le).symm, map_mul, ih, Finset.prod_range_succ]
      ring
  have hfix : σ (δ ^ 12) = δ ^ 12 := by rw [hδ, h_loc_21985, AlgEquiv.commutes]
  have h_loc_418 : η ^ 6 = 1 := by
    rw [h_arg_1263, div_pow, ← map_pow, ← pow_mul, show 2 * 6 = 12 from rfl, hfix, div_self h_ne_zero_178]
  have hη : v η ≤ 1 := by
    have h : v η ^ 6 = 1 := by rw [← map_pow, h_loc_418, map_one]
    exact ((pow_eq_one_iff_of_nonneg (v.nonneg _) (by norm_num)).mp h).le
  have hu : v (∏ j ∈ Finset.range 6, (σ ^ j) η - 1) < 1 := by
    have h := valuation_prod_sub_pow_lt_one wed_100 hη (fun j ↦ pow_aut_congr_mod_maximal_ideal wed_100 hσ j η hη) 6
    rwa [h_loc_418] at h
  have hN : (σ ^ 6) (36 * P.xRep 0 + 3 * W'.b₂) =
      36 * ((c ^ 6) • P).xRep 0 + 3 * W'.b₂ := by
    rw [x_rep_pow_smul_eq_galois W σ P c hP 6, hb₂, map_add, map_mul, map_mul, AlgEquiv.commutes,
      map_ofNat, map_ofNat]
  have h_ne_zero_11 : (σ ^ 6) (δ ^ 2) ≠ 0 := (map_ne_zero _).mpr prime_bound_le
  have h_le_6370 : affine_point_parameter W' δ ((c ^ 6) • P) =
      (σ ^ 6) (affine_point_parameter W' δ P) * ∏ j ∈ Finset.range 6, (σ ^ j) η := by
    rw [show ∏ j ∈ Finset.range 6, (σ ^ j) η = (σ ^ 6) (δ ^ 2) / δ ^ 2 by
      rw [h_loc_1000, mul_div_cancel_right₀ _ prime_bound_le]]
    simp only [affine_point_parameter]
    rw [map_div₀, hN]
    field_simp
  rw [h_le_6370]
  have h_loc_23703 := pow_aut_congr_mod_maximal_ideal wed_100 hσ 6 _ hX
  have h := mul_congr_mod_maximal_ideal wed_100 (nonarchimedean_le_one_of_close wed_100 hX h_loc_23703) (by simp) h_loc_23703 hu
  simpa using h

end Corollaries_1
