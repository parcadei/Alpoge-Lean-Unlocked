module
public import P.LaurentMultipleXTaylorRealization_M73945
public import P.ShortWeierstrassReduction_M76740
public import P.CoeffTaylorSeries_M16915

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 PowerSeries WeierstrassCurve Filter Topology
open scoped Classical
open AnalyticExpansion_1

private theorem j_parameter_curve_short {K : Type} [CommRing K] (j₀ : ℤ) (t : K) :
    (weierstrass_curve_of_j_parameter j₀ t).a₁ = 0 ∧ (weierstrass_curve_of_j_parameter j₀ t).a₂ = 0 ∧ (weierstrass_curve_of_j_parameter j₀ t).a₃ = 0 := by
  unfold weierstrass_curve_of_j_parameter
  split_ifs <;> exact ⟨rfl, rfl, rfl⟩

private theorem short_curve_discriminant_1 {K : Type} [CommRing K] {W : WeierstrassCurve K} (h₁ : W.a₁ = 0)
    (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) : W.Δ = -16 * (4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2) := by
  simp only [Δ, b₂, b₄, b₆, b₈, h₁, h₂, h₃]
  ring

private theorem short_curve_c_four {K : Type} [CommRing K] {W : WeierstrassCurve K} (h₁ : W.a₁ = 0)
    (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) : W.c₄ = -48 * W.a₄ := by
  simp only [c₄, b₂, b₄, h₁, h₂, h₃]
  ring

private def weierstrass_series_term_1 {R : Type} [CommRing R] (a b : R) (x : ℕ → R) (e : R) (p : ℕ) : R :=
  (-48 * a + 120 * ∑ k ∈ Finset.Ico 1 p, (6 * x k ^ 2 + 2 * a)) ^ 3 *
    (∏ k ∈ Finset.Ico 1 p, (4 * (x k ^ 3 + a * x k + b))) ^ 2 * e ^ p

private theorem map_point_value_expression {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (a b : R) (x : ℕ → R) (e : R) (p : ℕ) :
    φ (weierstrass_series_term_1 a b x e p) = weierstrass_series_term_1 (φ a) (φ b) (fun k ↦ φ (x k)) (φ e) p := by
  simp [weierstrass_series_term_1, map_sum, map_prod, map_ofNat]

private theorem point_value_eq_coordinate_expression {K : Type} [Field K] {W : WeierstrassCurve K} (h₁ : W.a₁ = 0)
    (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) {p : ℕ} (hp : 1 ≤ p) (T : W.toAffine.Point) :
    weierstrass_point_value W p T = weierstrass_series_term_1 W.a₄ W.a₆ (fun k ↦ (k • T).xRep 0) W.Δ⁻¹ p := by
  have hb₂ : W.b₂ = 0 := by simp [b₂, h₁, h₂]
  have h_ne_zero_235 : W.b₄ = 2 * W.a₄ := by simp [b₄, h₁, h₃]
  have h_loc_19943 : W.b₆ = 4 * W.a₆ := by simp [b₆, h₃]
  have hs : ∑ k ∈ Finset.Ico 1 p, (6 * (k • T).xRep 0 ^ 2 + W.b₂ * (k • T).xRep 0 + W.b₄) =
      ∑ k ∈ Finset.Ico 1 p, (6 * (k • T).xRep 0 ^ 2 + 2 * W.a₄) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [hb₂, h_ne_zero_235]; ring
  have hq : ∏ k ∈ Finset.Ico 1 p, twoCubic_1 W ((k • T).xRep 0) =
      ∏ k ∈ Finset.Ico 1 p, (4 * ((k • T).xRep 0 ^ 3 + W.a₄ * (k • T).xRep 0 + W.a₆)) :=
    Finset.prod_congr rfl fun k _ ↦ by simp only [twoCubic_1, hb₂, h_ne_zero_235, h_loc_19943]; ring
  rw [weierstrass_point_value, torsion_point_invariant, hs, hq, short_curve_c_four h₁ h₂ h₃, weierstrass_series_term_1, mul_div_assoc, div_div,
    ← pow_succ, Nat.sub_add_cancel hp, div_eq_mul_inv, ← inv_pow, mul_assoc]

private def curve_addition_polynomial {R : Type} [CommRing R] (a b x₁ x₂ : R) : R :=
  x₂ * (4 * (x₁ ^ 3 + a * x₁ + b)) - (x₁ ^ 4 - 2 * a * x₁ ^ 2 - 8 * b * x₁ + a ^ 2)

private def weierstrass_analytic_expression {R : Type} [CommRing R] (a b u v w z : R) : R :=
  (w + z) * (u - v) ^ 2 - (2 * (u ^ 3 + v ^ 3 + a * (u + v) + 2 * b) - 2 * (u + v) * (u - v) ^ 2)

private theorem map_binary_curve_expression {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (a b x₁ x₂ : R) : φ (curve_addition_polynomial a b x₁ x₂) = curve_addition_polynomial (φ a) (φ b) (φ x₁) (φ x₂) := by
  simp [curve_addition_polynomial, map_ofNat]

private theorem map_curve_coordinate_expression {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (a b u v w z : R) :
    φ (weierstrass_analytic_expression a b u v w z) = weierstrass_analytic_expression (φ a) (φ b) (φ u) (φ v) (φ w) (φ z) := by
  simp [weierstrass_analytic_expression, map_ofNat]

private theorem short_add_formula {F : Type} [Field F] {W : WeierstrassCurve F} (h₁ : W.a₁ = 0)
    (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) {P Q : W.toAffine.Point} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hx : P.xRep 0 ≠ Q.xRep 0) :
    P + Q ≠ 0 ∧ weierstrass_analytic_expression W.a₄ W.a₆ (P.xRep 0) (Q.xRep 0) ((P + Q).xRep 0) ((P - Q).xRep 0) = 0 := by
  classical
  rcases P with _ | ⟨x₁, y₁, hP'⟩
  · exact (hP rfl).elim
  rcases Q with _ | ⟨x₂, y₂, hQ'⟩
  · exact (hQ rfl).elim
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at hx ⊢
  refine ⟨by rw [Affine.Point.add_of_X_ne hx]; exact Affine.Point.some_ne_zero _, ?_⟩
  rw [Affine.Point.xRep_add_of_X_ne hP' hQ' hx, Affine.Point.xRep_sub_of_X_ne hP' hQ' hx]
  have e₁ := (W.toAffine.equation_iff x₁ y₁).1 hP'.1
  have e₂ := (W.toAffine.equation_iff x₂ y₂).1 hQ'.1
  have hd : (x₁ - x₂) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.2 hx)
  simp only [Matrix.cons_val_zero, weierstrass_analytic_expression]
  rw [← add_div, div_mul_cancel₀ _ hd]
  simp only [h₁, h₂, h₃] at e₁ e₂ ⊢
  linear_combination 2 * e₁ + 2 * e₂

private theorem short_double_formula {F : Type} [Field F] {W : WeierstrassCurve F} (h₁ : W.a₁ = 0)
    (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) (h2 : (2 : F) ≠ 0) {x y : F}
    (h : W.toAffine.Nonsingular x y) (hy : y ≠ 0) :
    2 • Affine.Point.some x y h ≠ 0 ∧
      curve_addition_polynomial W.a₄ W.a₆ x ((2 • Affine.Point.some x y h).xRep 0) = 0 := by
  classical
  have eva_108 : y ≠ W.toAffine.negY x y := by
    simp only [Affine.negY, h₁, h₃, zero_mul, sub_zero]
    intro e
    apply hy
    have h_loc_21959 : 2 * y = 0 := by linear_combination e
    exact (mul_eq_zero.1 h_loc_21959).resolve_left h2
  have e := (W.toAffine.equation_iff x y).1 h.1
  simp only [h₁, h₃, h₂] at e
  have hc : 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ = 4 * (x ^ 3 + W.a₄ * x + W.a₆) := by
    simp only [b₂, b₄, b₆, h₁, h₂, h₃]
    ring
  have hc0 : 4 * (x ^ 3 + W.a₄ * x + W.a₆) ≠ 0 := by
    have h4 : (4 : F) ≠ 0 := by
      have : (4 : F) = 2 * 2 := by norm_num
      rw [this]
      exact mul_ne_zero h2 h2
    refine mul_ne_zero h4 ?_
    intro h0
    apply hy
    have : y ^ 2 = 0 := by linear_combination e + h0
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  rw [two_nsmul]
  refine ⟨by rw [Affine.Point.add_self_of_Y_ne eva_108]; exact Affine.Point.some_ne_zero _, ?_⟩
  rw [Affine.Point.xRep_add_self_of_Y_ne h eva_108]
  simp only [Matrix.cons_val_zero, curve_addition_polynomial]
  rw [hc, div_mul_cancel₀ _ hc0]
  simp only [b₄, b₆, b₈, h₁, h₂, h₃]
  ring

private theorem x_rep_eq_of_apply_zero_eq {F : Type} [Field F] {W : WeierstrassCurve F}
    {P Q : W.toAffine.Point} (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) :
    P.xRep = Q.xRep := by
  rcases P with _ | ⟨x₁, y₁, hP'⟩
  · exact (hP rfl).elim
  rcases Q with _ | ⟨x₂, y₂, hQ'⟩
  · exact (hQ rfl).elim
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at h ⊢
  rw [h]

private theorem x_rep_nsmul_ne_self {F : Type} [Field F] {W : WeierstrassCurve F} {P : W.toAffine.Point}
    {p k : ℕ} (hP : addOrderOf P = p) (hk : 2 ≤ k) (hkp : k + 2 ≤ p) :
    (k • P).xRep 0 ≠ P.xRep 0 := by
  intro h
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, addOrderOf_zero] at hP
    omega
  have ultrafilter_prime_weight : k • P ≠ 0 :=
    nsmul_ne_zero_of_lt_addOrderOf (by omega) (by omega)
  rcases (Affine.Point.xRep_eq_xRep_iff.1 (x_rep_eq_of_apply_zero_eq ultrafilter_prime_weight hP0 h)) with h' | h'
  · have : (k - 1) • P = 0 := by
      have : k • P = (k - 1) • P + P := by
        rw [← succ_nsmul, Nat.sub_add_cancel (by omega)]
      rw [this] at h'
      simpa using h'
    have hd := addOrderOf_dvd_of_nsmul_eq_zero this
    rw [hP] at hd
    have := Nat.le_of_dvd (by omega) hd
    omega
  · have : (k + 1) • P = 0 := by rw [succ_nsmul, h', neg_add_cancel]
    have hd := addOrderOf_dvd_of_nsmul_eq_zero this
    rw [hP] at hd
    have := Nat.le_of_dvd (by omega) hd
    omega

private theorem short_curve_torsion_recurrence {W : WeierstrassCurve ℂ} (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0)
    (h₃ : W.a₃ = 0) {p : ℕ} (hp : p.Prime) (five_le_prime_1 : 5 ≤ p) (x : ℕ → ℂ) {y : ℂ}
    (hS : W.toAffine.Nonsingular (x 1) y) (hy : y ≠ 0)
    (hd : curve_addition_polynomial W.a₄ W.a₆ (x 1) (x 2) = 0)
    (hs : ∀ k ∈ Finset.Icc 2 (p - 2), weierstrass_analytic_expression W.a₄ W.a₆ (x k) (x 1) (x (k + 1)) (x (k - 1)) = 0)
    (eva_108 : ∀ k ∈ Finset.Icc 2 (p - 2), x k ≠ x 1) (hlast : x (p - 1) = x 1) :
    addOrderOf (Affine.Point.some _ _ hS) = p ∧
      ∀ k, 0 < k → k < p → (k • Affine.Point.some _ _ hS).xRep 0 = x k := by
  have := Fact.mk hp
  set S := Affine.Point.some _ _ hS with h_loc_17124
  have hS0 : S ≠ 0 := Affine.Point.some_ne_zero _
  have h_le_2334 : S.xRep 0 = x 1 := by simp [h_loc_17124]
  have key : ∀ k, 1 ≤ k → k + 1 ≤ p - 1 → (k • S ≠ 0 ∧ (k • S).xRep 0 = x k) ∧
      ((k + 1) • S ≠ 0 ∧ ((k + 1) • S).xRep 0 = x (k + 1)) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro _
      refine ⟨⟨by simpa using hS0, by simp [h_le_2334]⟩, ?_⟩
      obtain ⟨h_le_950, h_mem_842⟩ := short_double_formula h₁ h₂ h₃ two_ne_zero hS hy
      refine ⟨h_le_950, ?_⟩
      have e := (W.toAffine.equation_iff (x 1) y).1 hS.1
      simp only [h₁, h₂, h₃] at e
      have hc0 : 4 * (x 1 ^ 3 + W.a₄ * x 1 + W.a₆) ≠ 0 := by
        refine mul_ne_zero (by norm_num) ?_
        intro h0
        apply hy
        have : y ^ 2 = 0 := by linear_combination e + h0
        exact pow_eq_zero_iff two_ne_zero |>.1 this
      simp only [curve_addition_polynomial] at hd h_mem_842
      have : ((2 • S).xRep 0 - x 2) * (4 * (x 1 ^ 3 + W.a₄ * x 1 + W.a₆)) = 0 := by
        linear_combination h_mem_842 - hd
      simpa [sub_eq_zero] using (mul_eq_zero.1 this).resolve_right hc0
    | succ k hk ih =>
      intro hk'
      obtain ⟨⟨matrix_comparison_of_local_data, hkx⟩, ⟨h_loc_10401, h_arg_7589⟩⟩ := ih (by omega)
      refine ⟨⟨h_loc_10401, h_arg_7589⟩, ?_⟩
      have hmem : k + 1 ∈ Finset.Icc 2 (p - 2) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
      have h_loc_7303 : ((k + 1) • S).xRep 0 ≠ S.xRep 0 := by rw [h_arg_7589, h_le_2334]; exact eva_108 _ hmem
      obtain ⟨h_loc_544, hsum⟩ := short_add_formula h₁ h₂ h₃ h_loc_10401 hS0 h_loc_7303
      have log_height_add_le_of_finrank_le : (k + 1) • S + S = (k + 1 + 1) • S := (succ_nsmul S (k + 1)).symm
      have hsub : (k + 1) • S - S = k • S := by rw [succ_nsmul, add_sub_cancel_right]
      rw [log_height_add_le_of_finrank_le, hsub, h_arg_7589, h_le_2334, hkx] at hsum
      rw [log_height_add_le_of_finrank_le] at h_loc_544
      refine ⟨h_loc_544, ?_⟩
      have h' := hs _ hmem
      simp only [Nat.add_sub_cancel] at h'
      simp only [weierstrass_analytic_expression] at hsum h'
      have has_deriv_at_linear_mul_difference : (x (k + 1) - x 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.2 (eva_108 _ hmem))
      have : (((k + 1 + 1) • S).xRep 0 - x (k + 1 + 1)) * (x (k + 1) - x 1) ^ 2 = 0 := by
        linear_combination hsum - h'
      simpa [sub_eq_zero] using (mul_eq_zero.1 this).resolve_right has_deriv_at_linear_mul_difference
  have szp_100 : ∀ k, 0 < k → k < p → k • S ≠ 0 ∧ (k • S).xRep 0 = x k := by
    intro k hk hkp
    by_cases valuation_condition_of_analytic_hypotheses : k + 1 ≤ p - 1
    · exact (key k hk valuation_condition_of_analytic_hypotheses).1
    · have h := (key (p - 2) (by omega) (by omega)).2
      have hk' : p - 2 + 1 = k := by omega
      rw [hk'] at h
      exact h
  refine ⟨?_, fun k hk hkp ↦ (szp_100 k hk hkp).2⟩
  obtain ⟨hlo_200, h_le_2154⟩ := szp_100 (p - 1) (by omega) (by omega)
  have hxr : ((p - 1) • S).xRep = S.xRep :=
    x_rep_eq_of_apply_zero_eq hlo_200 hS0 (by rw [h_le_2154, hlast, h_le_2334])
  have hsplit : (p - 1) • S = (p - 2) • S + S := by
    rw [← succ_nsmul]
    congr 1
    omega
  have hpS : p • S = 0 := by
    rcases Affine.Point.xRep_eq_xRep_iff.1 hxr with h | h
    · exfalso
      rw [hsplit, add_eq_right] at h
      exact (szp_100 (p - 2) (by omega) (by omega)).1 h
    · have : p • S = (p - 1) • S + S := by
        rw [← succ_nsmul]
        congr 1
        omega
      rw [this, h, neg_add_cancel]
  exact addOrderOf_eq_prime hpS hS0

private noncomputable def local_analytic_model (j₀ : ℤ) : analytic_function_subring_2 :=
  if j₀ = 1728 then -27 else -27 * analytic_parameter

private noncomputable def auxiliary_analytic_model (j₀ : ℤ) : analytic_function_subring_2 :=
  if j₀ = 1728 then -54 * analytic_parameter else -54

private theorem complex_eval_parameter (t : ℂ) : complex_eval_hom t analytic_parameter = t := rfl

private theorem eval_linear_weierstrass_coeff (j₀ : ℤ) (t : ℂ) :
    complex_eval_hom t (local_analytic_model j₀) = (weierstrass_curve_of_j_parameter j₀ t).a₄ := by
  unfold local_analytic_model weierstrass_curve_of_j_parameter
  split_ifs <;> simp [complex_eval_parameter, map_ofNat]

private theorem eval_constant_weierstrass_coeff (j₀ : ℤ) (t : ℂ) :
    complex_eval_hom t (auxiliary_analytic_model j₀) = (weierstrass_curve_of_j_parameter j₀ t).a₆ := by
  unfold auxiliary_analytic_model weierstrass_curve_of_j_parameter
  split_ifs <;> simp [complex_eval_parameter, map_ofNat]

private theorem laurent_linear_weierstrass_coeff (j₀ : ℤ) :
    laurent_expansion_hom (local_analytic_model j₀) = (laurent_curve ℂ j₀).a₄ := by
  unfold local_analytic_model laurent_curve weierstrass_curve_of_j_parameter
  split_ifs <;> simp [laurent_expansion_eq_single, map_ofNat]

private theorem laurent_constant_weierstrass_coeff (j₀ : ℤ) :
    laurent_expansion_hom (auxiliary_analytic_model j₀) = (laurent_curve ℂ j₀).a₆ := by
  unfold auxiliary_analytic_model laurent_curve weierstrass_curve_of_j_parameter
  split_ifs <;> simp [laurent_expansion_eq_single, map_ofNat]

private noncomputable def analytic_germ_family (f : ℕ → ℂ → ℂ) (p : ℕ)
    (hf : ∀ k, 0 < k → k < p → AnalyticAt ℂ (f k) 0) (k : ℕ) : analytic_function_subring_2 :=
  ⟨if 0 < k ∧ k < p then f k else 0, by
    show AnalyticAt ℂ _ 0
    split_ifs with h
    exacts [hf k h.1 h.2, analyticAt_const]⟩

private theorem eval_analytic_family {f : ℕ → ℂ → ℂ} {p : ℕ}
    (hf : ∀ k, 0 < k → k < p → AnalyticAt ℂ (f k) 0) {k : ℕ} (h1 : 0 < k) (h2 : k < p) (t : ℂ) :
    complex_eval_hom t (analytic_germ_family f p hf k) = f k t := by
  show (if 0 < k ∧ k < p then f k else 0) t = f k t
  rw [ite_eq_left_iff.2 (fun h ↦ (h ⟨h1, h2⟩).elim)]

private theorem analytic_family_eq_taylor_series {f : ℕ → ℂ → ℂ} {p : ℕ}
    (hf : ∀ k, 0 < k → k < p → AnalyticAt ℂ (f k) 0) {k : ℕ} (h1 : 0 < k) (h2 : k < p) :
    laurent_expansion_hom (analytic_germ_family f p hf k) = HahnSeries.ofPowerSeries ℤ ℂ (derivation_taylor_series_1 (f k)) := by
  show HahnSeries.ofPowerSeries ℤ ℂ (derivation_taylor_series_1 (if 0 < k ∧ k < p then f k else 0)) = _
  rw [ite_eq_left_iff.2 (fun h ↦ (h ⟨h1, h2⟩).elim)]

private theorem torsion_sum_congr {R : Type} [CommRing R] (a b e : R) {x x' : ℕ → R} {p : ℕ}
    (h : ∀ k ∈ Finset.Ico 1 p, x k = x' k) :
    weierstrass_series_term_1 a b x e p = weierstrass_series_term_1 a b x' e p := by
  unfold weierstrass_series_term_1
  rw [Finset.sum_congr rfl fun k hk ↦ by rw [h k hk], Finset.prod_congr rfl fun k hk ↦ by rw [h k hk]]

private theorem y_ne_zero_of_order_ge_three {F : Type} [Field F] {W : WeierstrassCurve F}
    (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) {x y : F} (h : W.toAffine.Nonsingular x y) {p : ℕ}
    (hP : addOrderOf (Affine.Point.some x y h) = p) (hp : 3 ≤ p) : y ≠ 0 := by
  intro hy0
  have hneg : y = W.toAffine.negY x y := by simp [Affine.negY, h₁, h₃, hy0]
  have h2 : 2 • Affine.Point.some x y h = 0 := by
    rw [two_nsmul, Affine.Point.add_self_of_Y_eq hneg]
  have hd := addOrderOf_dvd_of_nsmul_eq_zero h2
  rw [hP] at hd
  have := Nat.le_of_dvd two_pos hd
  omega

private theorem torsion_x_doubling_relation {F : Type} [Field F] {W : WeierstrassCurve F}
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) (h2 : (2 : F) ≠ 0) {P : W.toAffine.Point}
    {p : ℕ} (hP : addOrderOf P = p) (hp : 3 ≤ p) :
    curve_addition_polynomial W.a₄ W.a₆ (P.xRep 0) ((2 • P).xRep 0) = 0 := by
  rcases P with _ | ⟨x, y, h⟩
  · exfalso
    have h0 : addOrderOf (0 : W.toAffine.Point) = p := hP
    rw [addOrderOf_zero] at h0
    omega
  · have := (short_double_formula h₁ h₂ h₃ h2 h (y_ne_zero_of_order_ge_three h₁ h₃ h hP hp)).2
    simpa only [Affine.Point.xRep_some, Matrix.cons_val_zero] using this

private theorem cubic_ne_zero_of_order_ge_three {F : Type} [Field F] {W : WeierstrassCurve F}
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) {P : W.toAffine.Point}
    {p : ℕ} (hP : addOrderOf P = p) (hp : 3 ≤ p) :
    P.xRep 0 ^ 3 + W.a₄ * P.xRep 0 + W.a₆ ≠ 0 := by
  rcases P with _ | ⟨x, y, h⟩
  · exfalso
    have h0 : addOrderOf (0 : W.toAffine.Point) = p := hP
    rw [addOrderOf_zero] at h0
    omega
  · have hy := y_ne_zero_of_order_ge_three h₁ h₃ h hP hp
    have e := (W.toAffine.equation_iff x y).1 h.1
    simp only [h₁, h₂, h₃] at e
    simp only [Affine.Point.xRep_some, Matrix.cons_val_zero]
    intro h0
    apply hy
    have : y ^ 2 = 0 := by linear_combination e + h0
    exact pow_eq_zero_iff two_ne_zero |>.1 this

private theorem torsion_x_addition_relation {F : Type} [Field F] {W : WeierstrassCurve F}
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) {P : W.toAffine.Point} {p k : ℕ}
    (hP : addOrderOf P = p) (hk : 2 ≤ k) (hkp : k + 2 ≤ p) :
    weierstrass_analytic_expression W.a₄ W.a₆ ((k • P).xRep 0) (P.xRep 0) (((k + 1) • P).xRep 0)
      (((k - 1) • P).xRep 0) = 0 := by
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, addOrderOf_zero] at hP
    omega
  have ultrafilter_prime_weight : k • P ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf (by omega) (by omega)
  have h := (short_add_formula h₁ h₂ h₃ ultrafilter_prime_weight hP0 (x_rep_nsmul_ne_self hP hk hkp)).2
  have hs : k • P = (k - 1) • P + P := by rw [← succ_nsmul, Nat.sub_add_cancel (by omega)]
  rw [← succ_nsmul] at h
  rwa [show k • P - P = (k - 1) • P by rw [hs, add_sub_cancel_right]] at h

private theorem x_rep_order_sub_one {F : Type} [Field F] {W : WeierstrassCurve F}
    {P : W.toAffine.Point} {p : ℕ} (hP : addOrderOf P = p) (hp : 1 ≤ p) :
    ((p - 1) • P).xRep 0 = P.xRep 0 := by
  have h : (p - 1) • P + P = 0 := by
    rw [← succ_nsmul, Nat.sub_add_cancel hp, ← hP, addOrderOf_nsmul_eq_zero]
  rw [eq_neg_of_add_eq_zero_left h, Affine.Point.xRep_neg]

theorem analytic_prime_estimate : local_curve_point_with_prescribed_multiples := by
  intro j₀ p T f degree_budget hp five_le_prime_1 hT hf
  have period_pairing_add_left_1 : ∀ k, 0 < k → k < p → AnalyticAt ℂ (f k) 0 := fun k h1 h2 ↦ (hf k h1 h2).1
  set X := analytic_germ_family f p period_pairing_add_left_1 with h_loc_21112
  set A := local_analytic_model j₀ with h_arg_14139
  set B := auxiliary_analytic_model j₀ with h_arg_4920
  set D : analytic_function_subring_2 := -16 * (4 * A ^ 3 + 27 * B ^ 2) with h_arg_1973
  have hsL := j_parameter_curve_short j₀ (HahnSeries.single 1 1 : LaurentSeries ℂ)
  have hs := fun t : ℂ ↦ j_parameter_curve_short j₀ t
  have h_loc_14065 : ∀ t, complex_eval_hom t A = (weierstrass_curve_of_j_parameter j₀ t).a₄ := eval_linear_weierstrass_coeff j₀
  have hBt : ∀ t, complex_eval_hom t B = (weierstrass_curve_of_j_parameter j₀ t).a₆ := eval_constant_weierstrass_coeff j₀
  have h_loc_9617 : ∀ t, complex_eval_hom t D = (weierstrass_curve_of_j_parameter j₀ t).Δ := by
    intro t
    rw [short_curve_discriminant_1 (hs t).1 (hs t).2.1 (hs t).2.2, ← h_loc_14065, ← hBt]
    simp [h_arg_1973, map_ofNat]
  have hD0 : complex_eval_hom 0 D ≠ 0 := by
    rw [h_loc_9617, short_curve_discriminant_1 (hs 0).1 (hs 0).2.1 (hs 0).2.2]
    rcases degree_budget with h | h <;> simp [h, weierstrass_curve_of_j_parameter]
  set E := analytic_reciprocal D hD0 with h_loc_18443
  have h_le_3843 : ∀ k, 0 < k → k < p → laurent_expansion_hom (X k) = (k • T).xRep 0 := fun k h1 h2 ↦ by
    rw [h_loc_21112, analytic_family_eq_taylor_series period_pairing_add_left_1 h1 h2, (hf k h1 h2).2]
  have h_loc_4551 : ∀ k, 0 < k → k < p → ∀ t, complex_eval_hom t (X k) = f k t := fun k h1 h2 t ↦
    eval_analytic_family period_pairing_add_left_1 h1 h2 t
  have h_loc_18930 : laurent_expansion_hom A = (laurent_curve ℂ j₀).a₄ := laurent_linear_weierstrass_coeff j₀
  have h_loc_12207 : laurent_expansion_hom B = (laurent_curve ℂ j₀).a₆ := laurent_constant_weierstrass_coeff j₀
  have hDL : laurent_expansion_hom D = (laurent_curve ℂ j₀).Δ := by
    rw [short_curve_discriminant_1 hsL.1 hsL.2.1 hsL.2.2]
    simp [h_arg_1973, h_loc_18930, h_loc_12207, map_ofNat]
  have h_loc_24591 : laurent_expansion_hom E = (laurent_curve ℂ j₀).Δ⁻¹ := by rw [h_loc_18443, analytic_transform_inv, hDL]
  have hp1 : 0 < 1 := one_pos
  have h_ne_197 : 1 < p := by omega
  have h_loc_24037 : T.xRep 0 = HahnSeries.ofPowerSeries ℤ ℂ (derivation_taylor_series_1 (f 1)) := by
    have := (hf 1 hp1 h_ne_197).2
    rwa [one_nsmul] at this
  obtain ⟨T₀, hT₀, h_arg_2487⟩ := prime_field_matrix_bound ℂ j₀ p T (derivation_taylor_series_1 (f 1)) hp five_le_prime_1 hT h_loc_24037
  have hx0 : ∀ k, 0 < k → k < p → (k • T₀).xRep 0 = f k 0 := by
    intro k h1 h2
    obtain ⟨x, hx, hc⟩ := h_arg_2487 k h1 h2
    rw [(hf k h1 h2).2] at hx
    rw [← hc, ← HahnSeries.ofPowerSeries_injective hx, taylor_series_constant_coeff]
  have hL2 : (2 : LaurentSeries ℂ) ≠ 0 := by
    have h := (map_ne_zero_iff (HahnSeries.C (Γ := ℤ) (R := ℂ)) HahnSeries.C_injective).2
      (two_ne_zero : (2 : ℂ) ≠ 0)
    rwa [map_ofNat] at h
  have h_le_3399 : ∀ᶠ t in 𝓝 (0 : ℂ), complex_eval_hom t (curve_addition_polynomial A B (X 1) (X 2)) = 0 := by
    refine eventually_zero_of_series_zero ?_
    rw [map_binary_curve_expression, h_loc_18930, h_loc_12207, h_le_3843 1 hp1 h_ne_197, h_le_3843 2 two_pos (by omega), one_nsmul]
    exact torsion_x_doubling_relation hsL.1 hsL.2.1 hsL.2.2 hL2 hT (by omega)
  have hsG : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ k ∈ Finset.Icc 2 (p - 2),
      complex_eval_hom t (weierstrass_analytic_expression A B (X k) (X 1) (X (k + 1)) (X (k - 1))) = 0 := by
    refine (Filter.eventually_all_finset _).2 fun k hk ↦ eventually_zero_of_series_zero ?_
    obtain ⟨val_151, valuation_condition_of_analytic_hypotheses⟩ := Finset.mem_Icc.1 hk
    rw [map_curve_coordinate_expression, h_loc_18930, h_loc_12207, h_le_3843 k (by omega) (by omega), h_le_3843 1 hp1 h_ne_197,
      h_le_3843 (k + 1) (by omega) (by omega), h_le_3843 (k - 1) (by omega) (by omega), one_nsmul]
    exact torsion_x_addition_relation hsL.1 hsL.2.1 hsL.2.2 hT val_151 (by omega)
  have h_loc_18329 : ∀ᶠ t in 𝓝 (0 : ℂ), complex_eval_hom t (X (p - 1) - X 1) = 0 := by
    refine eventually_zero_of_series_zero ?_
    rw [map_sub, h_le_3843 (p - 1) (by omega) (by omega), h_le_3843 1 hp1 h_ne_197, one_nsmul,
      x_rep_order_sub_one hT (by omega), sub_self]
  have h_loc_19040 : ∀ g : analytic_function_subring_2, complex_eval_hom 0 g ≠ 0 → ∀ᶠ t in 𝓝 (0 : ℂ), complex_eval_hom t g ≠ 0 :=
    fun g hg ↦ (analytic_at_zero g).continuousAt.eventually_ne hg
  have h_loc_2000 : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ k ∈ Finset.Icc 2 (p - 2), complex_eval_hom t (X k - X 1) ≠ 0 := by
    refine (Filter.eventually_all_finset _).2 fun k hk ↦ h_loc_19040 _ ?_
    obtain ⟨val_151, valuation_condition_of_analytic_hypotheses⟩ := Finset.mem_Icc.1 hk
    rw [map_sub, h_loc_4551 k (by omega) (by omega), h_loc_4551 1 hp1 h_ne_197, ← hx0 k (by omega) (by omega),
      ← hx0 1 hp1 h_ne_197, one_nsmul, sub_ne_zero]
    exact x_rep_nsmul_ne_self hT₀ val_151 (by omega)
  have combine_polynomial_atlases : ∀ᶠ t in 𝓝 (0 : ℂ), complex_eval_hom t (X 1 ^ 3 + A * X 1 + B) ≠ 0 := by
    refine h_loc_19040 _ ?_
    have hs0 := hs 0
    simp only [map_add, map_mul, map_pow, h_loc_4551 1 hp1 h_ne_197, h_loc_14065, hBt, ← hx0 1 hp1 h_ne_197, one_nsmul]
    exact cubic_ne_zero_of_order_ge_three hs0.1 hs0.2.1 hs0.2.2 hT₀ (by omega)
  have h_le_4780 : ∀ᶠ t in 𝓝 (0 : ℂ), complex_eval_hom t D ≠ 0 := h_loc_19040 D hD0
  let y : ℂ → ℂ := fun t ↦ Classical.choose
    (IsAlgClosed.exists_eq_mul_self (f 1 t ^ 3 + (weierstrass_curve_of_j_parameter j₀ t).a₄ * f 1 t + (weierstrass_curve_of_j_parameter j₀ t).a₆))
  have hy : ∀ t, f 1 t ^ 3 + (weierstrass_curve_of_j_parameter j₀ t).a₄ * f 1 t + (weierstrass_curve_of_j_parameter j₀ t).a₆ = y t * y t :=
    fun t ↦ Classical.choose_spec
      (IsAlgClosed.exists_eq_mul_self (f 1 t ^ 3 + (weierstrass_curve_of_j_parameter j₀ t).a₄ * f 1 t + (weierstrass_curve_of_j_parameter j₀ t).a₆))
  let S : (t : ℂ) → (weierstrass_curve_of_j_parameter j₀ t).toAffine.Point := fun t ↦
    if h : (weierstrass_curve_of_j_parameter j₀ t).toAffine.Nonsingular (f 1 t) (y t) then Affine.Point.some _ _ h else 0
  set J : analytic_function_subring_2 := (-48 * A) ^ 3 * E with h_loc_2352
  have blo_104 : (fun t : ℂ ↦ jInv_1 (weierstrass_curve_of_j_parameter j₀ t)) = (J : ℂ → ℂ) := by
    funext t
    show _ = complex_eval_hom t J
    rw [jInv_1, short_curve_c_four (hs t).1 (hs t).2.1 (hs t).2.2, div_eq_mul_inv, h_loc_2352, map_mul, map_pow,
      map_mul, h_loc_18443, complex_eval_inv, h_loc_9617, h_loc_14065]
    simp [map_ofNat]
  refine ⟨(weierstrass_series_term_1 A B X E p : analytic_function_subring_2), S, analytic_at_zero _, ?_, ?_, ?_, ?_,
    ?_⟩
  · show laurent_expansion_hom _ = _
    rw [map_point_value_expression, h_loc_18930, h_loc_12207, h_loc_24591, point_value_eq_coordinate_expression hsL.1 hsL.2.1 hsL.2.2 (by omega) T]
    refine torsion_sum_congr _ _ _ fun k hk ↦ ?_
    obtain ⟨val_151, valuation_condition_of_analytic_hypotheses⟩ := Finset.mem_Ico.1 hk
    exact h_le_3843 k (by omega) valuation_condition_of_analytic_hypotheses
  · rw [blo_104]
    exact analytic_at_zero J
  · rw [blo_104]
    show laurent_expansion_hom J = _
    rw [h_loc_2352, map_mul, map_pow, map_mul, h_loc_24591, h_loc_18930, jInv_1, short_curve_c_four hsL.1 hsL.2.1 hsL.2.2,
      div_eq_mul_inv]
    simp [map_ofNat]
  · filter_upwards [nhdsWithin_le_nhds h_le_4780, self_mem_nhdsWithin] with t hΔ ht
    rw [h_loc_9617] at hΔ
    have exc_101 : t ≠ 0 := ht
    intro h
    rw [jInv_1, div_eq_iff hΔ, short_curve_c_four (hs t).1 (hs t).2.1 (hs t).2.2,
      short_curve_discriminant_1 (hs t).1 (hs t).2.1 (hs t).2.2] at h
    rcases degree_budget with hj | hj <;> simp [hj, weierstrass_curve_of_j_parameter] at h
    · exact exc_101 h
    · exact exc_101 (pow_eq_zero_iff two_ne_zero |>.1
        (by linear_combination (1 / 2176782336 : ℂ) * h))
  · filter_upwards [h_le_3399, hsG, h_loc_18329, h_loc_2000, combine_polynomial_atlases, h_le_4780] with t h1 h2 h3 h4 h5 abv_100
    rw [map_binary_curve_expression, h_loc_14065, hBt, h_loc_4551 1 hp1 h_ne_197, h_loc_4551 2 two_pos (by omega)] at h1
    have h2' : ∀ k ∈ Finset.Icc 2 (p - 2), weierstrass_analytic_expression (weierstrass_curve_of_j_parameter j₀ t).a₄ (weierstrass_curve_of_j_parameter j₀ t).a₆
        (f k t) (f 1 t) (f (k + 1) t) (f (k - 1) t) = 0 := fun k hk ↦ by
      obtain ⟨val_151, valuation_condition_of_analytic_hypotheses⟩ := Finset.mem_Icc.1 hk
      have := h2 k hk
      rwa [map_curve_coordinate_expression, h_loc_14065, hBt, h_loc_4551 k (by omega) (by omega), h_loc_4551 1 hp1 h_ne_197,
        h_loc_4551 (k + 1) (by omega) (by omega), h_loc_4551 (k - 1) (by omega) (by omega)] at this
    rw [map_sub, h_loc_4551 (p - 1) (by omega) (by omega), h_loc_4551 1 hp1 h_ne_197, sub_eq_zero] at h3
    have h_loc_2751 : ∀ k ∈ Finset.Icc 2 (p - 2), f k t ≠ f 1 t := fun k hk ↦ by
      obtain ⟨val_151, valuation_condition_of_analytic_hypotheses⟩ := Finset.mem_Icc.1 hk
      have := h4 k hk
      rwa [map_sub, h_loc_4551 k (by omega) (by omega), h_loc_4551 1 hp1 h_ne_197, sub_ne_zero] at this
    rw [map_add, map_add, map_mul, map_pow, h_loc_4551 1 hp1 h_ne_197, h_loc_14065, hBt] at h5
    rw [h_loc_9617] at abv_100
    have field_condition_of_dehomogenization_1 : y t ≠ 0 := by
      intro h0
      apply h5
      rw [hy t, h0, mul_zero]
    have hns : (weierstrass_curve_of_j_parameter j₀ t).toAffine.Nonsingular (f 1 t) (y t) := by
      refine ((weierstrass_curve_of_j_parameter j₀ t).toAffine.equation_iff_nonsingular_of_Δ_ne_zero abv_100).1 ?_
      rw [Affine.equation_iff]
      simp only [(hs t).1, (hs t).2.1, (hs t).2.2]
      linear_combination (-1 : ℂ) * hy t
    have hSt : S t = Affine.Point.some _ _ hns := by simp [S, hns]
    obtain ⟨h_loc_11950, hmul⟩ := short_curve_torsion_recurrence (hs t).1 (hs t).2.1 (hs t).2.2 hp five_le_prime_1
      (fun k ↦ f k t) hns field_condition_of_dehomogenization_1 h1 h2' h_loc_2751 h3
    rw [hSt]
    refine ⟨h_loc_11950, ?_, hmul⟩
    show complex_eval_hom t (weierstrass_series_term_1 A B X E p) = _
    rw [map_point_value_expression, point_value_eq_coordinate_expression (hs t).1 (hs t).2.1 (hs t).2.2 (by omega), h_loc_18443,
      complex_eval_inv, h_loc_9617, h_loc_14065, hBt]
    refine torsion_sum_congr _ _ _ fun k hk ↦ ?_
    obtain ⟨val_151, valuation_condition_of_analytic_hypotheses⟩ := Finset.mem_Ico.1 hk
    rw [h_loc_4551 k (by omega) valuation_condition_of_analytic_hypotheses, hmul k (by omega) valuation_condition_of_analytic_hypotheses]

end Corollaries_1
