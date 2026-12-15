import P.MembershipIffLocalBounds_M53915

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.Height

open Module uniform_ideal_estimate NonnegativeFinsupp
open scoped NNReal Classical

theorem relative_abc_fixed_degree_reduction_holds : relative_abc_fixed_degree_reduction := by
  intro hC hA hB h_loc_21030 hL L Ω F _ _ _ _ _ _ t ht hg C x h hh E hE
  obtain ⟨μ, hμ, h_loc_20622, rfl⟩ := hh
  have hM := hA.mean L Ω t ht
  have h_loc_2606 := hA.degree L Ω t ht F F F
  have hg2 : (2 : ℤ) ≤ prime_matrix_condition_of_siegel_geometry Ω F := by exact_mod_cast hg
  have h_loc_4299 : 0 ≤ E x := Finsupp.le_def.mp hE x
  obtain ⟨N, hN⟩ : ∃ N : ℤ, N = 2 + E.finrank_adjoin_le_card_of_galois_labels.natAbs + 2 * prime_matrix_condition_of_siegel_geometry Ω F := ⟨_, rfl⟩
  have exists_weighted_homogeneous_monic_relation : ∀ m ≥ N, 2 * (prime_matrix_condition_of_siegel_geometry Ω F : ℤ) ≤ (m • C.X.K + -E).finrank_adjoin_le_card_of_galois_labels := by
    intro m hm
    rw [CartierDivisor.support_partial_degree_add, CartierDivisor.integral_relation_over_fraction_field, CartierDivisor.neg_label_value, hC.algebraic_extension_condition_2 Ω F C.X]
    have : E.finrank_adjoin_le_card_of_galois_labels ≤ (E.finrank_adjoin_le_card_of_galois_labels.natAbs : ℤ) := Int.le_natAbs
    nlinarith
  choose u hu hl using fun r : ℕ => special_dimension_ne_zero hC h_loc_21030 C.X x (N + r) E (exists_weighted_homogeneous_monic_relation _ (by omega))
  refine ⟨∑ r ∈ Finset.range 3, |((N + r : ℤ) : ℝ) * mul_volume_ball_le_lintegral_of_circle_average (fun b => eta_100 (μ b)) - bivariate_polynomial_size (C.ν (N + r)) (u r)|,
    N, fun n hn => ?_⟩
  obtain ⟨r, j, hr, rfl⟩ : ∃ r j : ℕ, r < 3 ∧ n = N + r + 3 * j :=
    ⟨((n - N) % 3).toNat, ((n - N) / 3).toNat, by omega, by omega⟩
  have hc : ((N + r : ℤ) : ℝ) * mul_volume_ball_le_lintegral_of_circle_average (fun b => eta_100 (μ b)) - bivariate_polynomial_size (C.ν (N + r)) (u r) ≤
      ∑ r ∈ Finset.range 3, |((N + r : ℤ) : ℝ) * mul_volume_ball_le_lintegral_of_circle_average (fun b => eta_100 (μ b)) - bivariate_polynomial_size (C.ν (N + r)) (u r)| :=
    (le_abs_self _).trans (Finset.single_le_sum
      (f := fun r : ℕ => |((N + r : ℤ) : ℝ) * mul_volume_ball_le_lintegral_of_circle_average (fun b => eta_100 (μ b)) - bivariate_polynomial_size (C.ν (N + r)) (u r)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hr))
  have nonvanishing_on_closed_ball_of_preconnected := hu r
  have ball_subset_of_local_bounds := hl r
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = N + r := ⟨_, rfl⟩
  rw [← hm] at hc nonvanishing_on_closed_ball_of_preconnected ball_subset_of_local_bounds ⊢
  obtain ⟨a, ha⟩ : ∃ a, a = eval_two_relation_of_algebraic_coefficients C.X m x.exists_bounded_homogeneous_reduction x (E x) (u r) := ⟨_, rfl⟩
  rw [← ha] at ball_subset_of_local_bounds
  have par_101 : 2 ≤ m := by omega
  have hu0 : u r ∈ C.X.R m 0 := rank_neg_effective_le hC C.X m hE nonvanishing_on_closed_ball_of_preconnected
  obtain ⟨lm, hlm⟩ := special_dimension_comparison hC h_loc_21030 C.X x m (E x)
  have h_ne_zero_268 : u r ≠ 0 := fun h0 => ball_subset_of_local_bounds (by rw [ha, ← hlm, h0, map_zero])
  have hμ0 : ∀ b, μ b ≠ 0 := fun b hb => by
    obtain ⟨s, -, -, hs⟩ := (hμ b).unit
    rw [hb] at hs
    simp at hs
  have hba : ∀ b : AbsoluteValueExtensionPoint L t, b.1 a ≠ 0 := fun b => (map_ne_zero b.1).mpr ball_subset_of_local_bounds
  have h_loc_5653 : ∀ b, C.ν m b (u r) ≠ 0 := by
    intro b h0
    have height_linear_forms_le := (hμ b).upper m (by omega) (E x).toNat (u r) hu0 (by
      rw [Int.toNat_of_nonneg h_loc_4299]
      exact (local_contribution_congr (by simp; ring)).mp (((membership_iff_local_bounds hC C.X m (-E) (u r)).mp nonvanishing_on_closed_ball_of_preconnected) x))
    rw [Int.toNat_of_nonneg h_loc_4299, ← ha] at height_linear_forms_le
    change _ ≤ C.ν m b (u r) at height_linear_forms_le
    rw [h0, nonpos_iff_eq_zero, mul_eq_zero] at height_linear_forms_le
    rcases height_linear_forms_le with h1 | h1
    · exact hba b h1
    · exact zpow_ne_zero _ (hμ0 b) h1
  obtain ⟨φ, hφ⟩ : ∃ φ : AbsoluteValueExtensionPoint L t → ℝ≥0, φ = fun b => C.ν m b (u r) * (μ b ^ 3) ^ j * (b.1 a)⁻¹ :=
    ⟨_, rfl⟩
  have h_le_170 : ∀ b, φ b ≠ 0 := fun b => by
    rw [hφ]
    exact mul_ne_zero (mul_ne_zero (h_loc_5653 b) (pow_ne_zero _ (pow_ne_zero _ (hμ0 b)))) (inv_ne_zero (hba b))
  have h_loc_14737 : (fun b => eta_100 (φ b)) =
      fun b => eta_100 (C.ν m b (u r)) + (3 * j : ℝ) * eta_100 (μ b) + (-1) * eta_100 (b.1 a) := by
    funext b
    rw [hφ, val_131 (mul_ne_zero (h_loc_5653 b) (pow_ne_zero _ (pow_ne_zero _ (hμ0 b)))) (inv_ne_zero (hba b)),
      val_131 (h_loc_5653 b) (pow_ne_zero _ (pow_ne_zero _ (hμ0 b))), matrix_bounds_of_pow, matrix_bounds_of_pow, val_102]
    push_cast
    ring
  have coordinate_row_pairing : Isn_100 fun b => eta_100 (C.ν m b (u r)) :=
    (h_loc_2606.line (C.ν m) (C.X.R m 0) (u r) (hB L Ω F t ht hg C m par_101).1 hu0 h_ne_zero_268).1
  have bilinear_mem_shifted_stage := (hM.product a ball_subset_of_local_bounds).1
  have sM : Isn_100 ((3 * j : ℝ) • fun b : AbsoluteValueExtensionPoint L t => eta_100 (μ b)) :=
    hM.map₂ (fun p _ => (3 * j : ℝ) * p) _ _ (by simp) h_loc_20622 h_loc_20622
  have h_loc_9878 : Isn_100 ((-1 : ℝ) • fun b : AbsoluteValueExtensionPoint L t => eta_100 (b.1 a)) :=
    hM.map₂ (fun p _ => (-1) * p) _ _ (by simp) bilinear_mem_shifted_stage bilinear_mem_shifted_stage
  have h_loc_7602 : Isn_100 ((fun b => eta_100 (C.ν m b (u r))) + (3 * j : ℝ) • fun b : AbsoluteValueExtensionPoint L t => eta_100 (μ b)) :=
    hM.map₂ (· + ·) _ _ (by simp) coordinate_row_pairing sM
  have h_loc_15386 : (fun b => eta_100 (φ b)) = ((fun b => eta_100 (C.ν m b (u r))) + (3 * j : ℝ) • fun b : AbsoluteValueExtensionPoint L t => eta_100 (μ b)) +
      (-1 : ℝ) • fun b : AbsoluteValueExtensionPoint L t => eta_100 (b.1 a) := by
    rw [h_loc_14737]
    funext b
    simp [smul_eq_mul]
  have h_mem_2181 : Isn_100 fun b => eta_100 (φ b) := by
    rw [h_loc_15386]
    exact hM.map₂ (· + ·) _ _ (by simp) h_loc_7602 h_loc_9878
  have h_loc_21451 : mul_volume_ball_le_lintegral_of_circle_average (fun b => eta_100 (φ b)) = bivariate_polynomial_size (C.ν m) (u r) + (3 * j : ℝ) * mul_volume_ball_le_lintegral_of_circle_average (fun b => eta_100 (μ b)) := by
    rw [h_loc_15386, hM.valuation_extension_condition_77.add _ _ h_loc_7602 h_loc_9878, hM.valuation_extension_condition_77.add _ _ coordinate_row_pairing sM, hM.valuation_extension_condition_77.smul _ _ h_loc_20622,
      hM.valuation_extension_condition_77.smul _ _ bilinear_mem_shifted_stage, (hM.product a ball_subset_of_local_bounds).2]
    simp [bivariate_polynomial_size]
  obtain ⟨l, hlq⟩ := special_dimension_comparison hC h_loc_21030 C.X x (m + 3 * j) (E x)
  have h_loc_5884 : ∀ b : AbsoluteValueExtensionPoint L t, ∀ n ≥ (2 : ℤ), ∀ q ∈ C.X.R n 0, ∀ q' ∈ C.X.R 3 0,
      C.ν (n + 3) b (q * q') ≤ C.ν n b q * C.ν 3 b q' := fun b n hn q hq q' hq' =>
    ((hB L Ω F t ht hg C n hn).2.2.2.2 3 (by norm_num) b q hq q' hq').1
  have hwit : ∀ b : AbsoluteValueExtensionPoint L t, ∃ v ∈ C.X.R (m + 3 * j) (-E), l v ≠ 0 ∧
      C.ν (m + 3 * j) b v ≤ b.1 (l v) * φ b := by
    intro b
    obtain ⟨s, hs, hs1, hsμ⟩ := (hμ b).unit
    obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := cartier_divisor_interpolation_bound hC h_loc_21030 C.X x (fun n q => C.ν n b q) (h_loc_5884 b) par_101 hE nonvanishing_on_closed_ball_of_preconnected hs j
    rw [← ha] at mul_106
    have hcs : b.1 (eval_two_relation_of_algebraic_coefficients C.X 3 x.exists_bounded_homogeneous_reduction x 0 s) ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hsμ
      exact zero_ne_one hsμ
    refine ⟨u r * s ^ j, shifted_commutator_sandwich_eq_zero, ?_, ?_⟩
    · rw [hlq, mul_106]
      exact mul_ne_zero ball_subset_of_local_bounds (pow_ne_zero _ fun h0 => hcs (by rw [h0, map_zero]))
    · rw [hlq, mul_106]
      have e1 : b.1 a * (b.1 a)⁻¹ = 1 := mul_inv_cancel₀ (hba b)
      calc C.ν (m + 3 * j) b (u r * s ^ j) ≤ C.ν m b (u r) * C.ν 3 b s ^ j := ad_mul_vec_eq_inclusion_mul_ad_mul_projection
        _ ≤ C.ν m b (u r) := mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hs1)
        _ = C.ν m b (u r) * (b.1 (eval_two_relation_of_algebraic_coefficients C.X 3 x.exists_bounded_homogeneous_reduction x 0 s) * μ b ^ 3) ^ j * (b.1 a * (b.1 a)⁻¹) := by
          rw [hsμ, one_pow, mul_one, e1, mul_one]
        _ = b.1 (a * eval_two_relation_of_algebraic_coefficients C.X 3 x.exists_bounded_homogeneous_reduction x 0 s ^ j) * φ b := by
          rw [hφ, map_mul, map_pow]
          ring
  have h_loc_8670 := h_loc_2606.sub (C.ν (m + 3 * j)) _ _ (hB L Ω F t ht hg C (m + 3 * j) (by omega)).1 (rank_neg_effective_le hC C.X _ hE)
  have hex : ∃ v ∈ C.X.R (m + 3 * j) (-E), l v ≠ 0 := by
    obtain ⟨v, wed_100, hv'⟩ := special_dimension_ne_zero hC h_loc_21030 C.X x (m + 3 * j) E (exists_weighted_homogeneous_monic_relation _ (by omega))
    exact ⟨v, wed_100, by rw [hlq]; exact hv'⟩
  have key := ((hL L Ω t ht F (C.ν (m + 3 * j)) _ l φ h_loc_8670 hex h_le_170).2 h_mem_2181).2 hwit
  have exists_det_difference_representation : C.X.R (m + 3 * j) (-E) ⊓ LinearMap.ker l = C.X.R (m + 3 * j) (-(E + Finsupp.single x 1)) := by
    ext q
    rw [Submodule.mem_inf, LinearMap.mem_ker, hlq, special_dimension_vanishes hC h_loc_21030]
  rw [exists_det_difference_representation, h_loc_21451] at key
  unfold coefficient_bound_of_algebraic_independence
  push_cast at hc ⊢
  linarith

end w_arith.IntermediateFieldIndependence_2.Height
