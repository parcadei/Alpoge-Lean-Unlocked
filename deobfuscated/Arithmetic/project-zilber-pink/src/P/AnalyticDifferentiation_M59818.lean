import Mathlib
import P.RationalCoefficientBound_M17385
import P.TrdegOfIndependentCoordinatePolynomial_M92900
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace is_admissible_matrix.holds_for_admissible_forms
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.holds_for_admissible_forms

theorem analytic_differential_identity : real_part_growth_reduction := by
  rintro ad_mul_vec_eq_inclusion_mul_ad_mul_projection k hk ⟨C, hC⟩ ε hε
  let T : Set ℝ := (fun u : ℂ => ((k u).im + C) / u.im) '' matrix_point_compatibility
  have hT : BddBelow T := ⟨-C, by
    rintro _ ⟨u, hu, rfl⟩
    have := (abs_le.1 (hC u hu)).1
    rw [le_div_iff₀ hu]
    linarith⟩
  obtain ⟨_, ⟨u0, hu0, rfl⟩, h0⟩ := Real.lt_sInf_add_pos (s := T) ⟨_, I, by simp [matrix_point_compatibility], rfl⟩ (show 0 < ε / 11 by positivity)
  set c := sInf T with hc
  have frame_residual : 0 < u0.im := hu0
  have h1 : ∀ u ∈ matrix_point_compatibility, c * u.im ≤ (k u).im + C := fun u hu => (le_div_iff₀ hu).1 (csInf_le hT ⟨u, hu, rfl⟩)
  rw [div_lt_iff₀ frame_residual] at h0
  let f : ℂ → ℂ := fun u => k u - c * u + (C + ε / 11 * u0.im : ℝ) * I
  have twisted_real_part_cosine_bound : ∀ u, (f u).re = (k u).re - c * u.re := fun u => by simp [f]
  have has_fderiv_at_im_of_has_deriv_at : ∀ u, (f u).im = (k u).im - c * u.im + (C + ε / 11 * u0.im) := fun u => by simp [f]
  have hm : Set.MapsTo (fun z : ℂ => u0.re + u0.im * z) matrix_point_compatibility matrix_point_compatibility := fun z hz => by
    simpa [matrix_point_compatibility] using mul_pos frame_residual hz
  have h2 := ad_mul_vec_eq_inclusion_mul_ad_mul_projection (fun z => f (u0.re + u0.im * z))
    (DifferentiableOn.comp (g := f) ((hk.sub (by fun_prop)).add_const _) (by fun_prop) hm) fun z hz => by
      have := h1 _ (hm hz)
      have h3 : 0 < ε / 11 * u0.im := by positivity
      show 0 < (f _).im
      rw [has_fderiv_at_im_of_has_deriv_at]
      linarith
  refine ⟨max (1 + |u0.re| + u0.im) ((|(f u0).re| + |c|) / (ε / 11)), fun u hx hy => ?_⟩
  have a1 := (le_max_left _ _).trans hy
  have a2 := (div_le_iff₀ (by positivity)).1 ((le_max_right _ _).trans hy)
  have a0 := abs_nonneg u0.re
  have mixed_anticommutator_eq_scaled_delta : 0 < u.im := by linarith
  have hz : ((u - u0.re) / u0.im).im = u.im / u0.im := by simp [div_ofReal_im]
  have h3 := (h2 ((u - u0.re) / u0.im) (by
    show (0 : ℝ) < im _
    rw [hz]
    positivity)).2
  have y2 : (u0.im : ℂ) ≠ 0 := by exact_mod_cast frame_residual.ne'
  simp only [mul_div_cancel₀ _ y2, add_sub_cancel, re_add_im] at h3
  have h4 : exists_integral_lift_of_integer ((u - u0.re) / u0.im) ≤ 5 * u.im / u0.im := by
    have evr_100 : (u.re - u0.re) ^ 2 ≤ u.im ^ 2 := sq_le_sq' (by linarith [(abs_le.1 hx).1, le_abs_self u0.re])
      (by linarith [(abs_le.1 hx).2, neg_abs_le u0.re])
    rw [exists_integral_lift_of_integer, hz, Complex.sq_norm, normSq_apply]
    simp only [add_re, add_im, hz, div_ofReal_re, sub_re, ofReal_re, I_re, I_im, add_zero]
    field_simp
    nlinarith
  have h5 : 0 ≤ (f u0).im := by
    have := h1 u0 hu0
    have h3 : 0 < ε / 11 * u0.im := by positivity
    rw [has_fderiv_at_im_of_has_deriv_at]
    linarith
  have abv_100 : |(f u).re - (f u0).re| ≤ 10 * (ε / 11 * u.im) := by
    refine le_trans ?_ (h3.trans ((mul_le_mul h4 (show _ ≤ 2 * (ε / 11 * u0.im) by rw [has_fderiv_at_im_of_has_deriv_at]; linarith) h5
      (by positivity)).trans_eq (by field_simp; norm_num)))
    simpa using abs_re_le_norm (f u - (starRingEnd ℂ) (f u0))
  have h7 : |c * u.re| ≤ |c| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hx
  rw [twisted_real_part_cosine_bound u, abs_le] at abv_100
  rw [abs_le] at h7 ⊢
  constructor <;> linarith [le_abs_self (f u0).re, neg_abs_le (f u0).re]

theorem one_le_integral_lift_1 {u : ℂ} (hu : u ∈ matrix_point_compatibility) : 1 ≤ exists_integral_lift_of_integer u := by
  have h : 0 < u.im := hu
  rw [exists_integral_lift_of_integer, le_div_iff₀ h, Complex.sq_norm, normSq_apply]
  simp only [add_re, add_im, I_re, I_im]
  nlinarith [mul_self_nonneg (u.re + 0)]

variable {g : ℕ}

theorem imaginary_quadratic_form_le (ad_mul_vec_eq_inclusion_mul_ad_mul_projection : analytic_differential_hypothesis_6) {β : ℂ → invariant_forms_submodule g} (hβ : AnalyticOnNhd ℂ β matrix_point_compatibility) (hm : Set.MapsTo β matrix_point_compatibility (weight_submonoid g))
    (m : Fin g → ℝ) (h0 : m ≠ 0) {u : ℂ} (hu : u ∈ matrix_point_compatibility) :
    m ⬝ᵥ (sym (β I)).map im *ᵥ m ≤ exists_integral_lift_of_integer u * (m ⬝ᵥ (sym (β u)).map im *ᵥ m) ∧
      ‖∑ i, ∑ j, (m i : ℂ) * (sym (β u) i j * m j)‖ ≤ 2 * ‖∑ i, ∑ j, (m i : ℂ) * (sym (β I) i j * m j)‖ * exists_integral_lift_of_integer u := by
  have has_fderiv_at_im_of_has_deriv_at : ∀ τ : WittCoordinateLift g, (∑ i, ∑ j, (m i : ℂ) * (τ i j * m j)).im = m ⬝ᵥ τ.map im *ᵥ m := fun τ => by
    simp [dotProduct, mulVec, Finset.mul_sum]
  obtain ⟨h1, h2⟩ := ad_mul_vec_eq_inclusion_mul_ad_mul_projection (fun z => ∑ i, ∑ j, (m i : ℂ) * (sym (β z) i j * m j))
    (DifferentiableOn.fun_sum fun i _ => DifferentiableOn.fun_sum fun j _ z hz =>
      (((analytic_at_sym_entry (hβ z hz) i j).differentiableAt.mul_const _).const_mul _).differentiableWithinAt)
    (fun z hz => by
      show (0 : ℝ) < im _
      rw [has_fderiv_at_im_of_has_deriv_at]
      simpa using (hm hz).2.dotProduct_mulVec_pos h0) u hu
  have hk := one_le_integral_lift_1 hu
  refine ⟨by rwa [has_fderiv_at_im_of_has_deriv_at, has_fderiv_at_im_of_has_deriv_at, div_le_iff₀' (by linarith)] at h1, ?_⟩
  set a := ∑ i, ∑ j, (m i : ℂ) * (sym (β I) i j * m j)
  have h3 := norm_le_norm_sub_add _ ((starRingEnd ℂ) a) |>.trans (add_le_add h2 (Complex.norm_conj a).le)
  nlinarith [im_le_norm a, norm_nonneg a]

theorem inv_diag_le_of_quadratic_bound {Y pol_105 : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) (h_mem_1528 : pol_105.PosDef) {κ : ℝ} (hκ : 0 < κ)
    (h : ∀ m, m ≠ 0 → m ⬝ᵥ pol_105 *ᵥ m ≤ κ * (m ⬝ᵥ Y *ᵥ m)) (i : Fin g) : Y⁻¹ i i ≤ κ * pol_105⁻¹ i i := by
  have e : ∀ Z : Matrix (Fin g) (Fin g) ℝ, Z.PosDef → Z *ᵥ (fun j => Z⁻¹ j i) = Pi.single i 1 := fun Z int_109 => by
    funext j
    have := congrFun (congrFun (mul_nonsing_inv Z int_109.det_pos.ne'.isUnit) j) i
    rw [one_apply] at this
    rw [Pi.single_apply]
    exact this
  have h1 := h (fun j => Y⁻¹ j i) fun h0 => hY.inv.diag_pos.ne' (congrFun h0 i)
  have h2 := h_mem_1528.posSemidef.dotProduct_mulVec_nonneg ((fun j => Y⁻¹ j i) - κ • fun j => pol_105⁻¹ j i)
  have h3 : (fun j => pol_105⁻¹ j i) ⬝ᵥ pol_105 *ᵥ (fun j => Y⁻¹ j i) = Y⁻¹ i i := by
    rw [dotProduct_mulVec, ← mulVec_transpose, show pol_105ᵀ = pol_105 from h_mem_1528.1.eq, e pol_105 h_mem_1528, single_dotProduct, one_mul]
  rw [e Y hY, dotProduct_single, mul_one] at h1
  simp only [star_trivial, mulVec_sub, mulVec_smul, e pol_105 h_mem_1528, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, h3, dotProduct_single, smul_eq_mul, mul_one, Pi.sub_apply, Pi.smul_apply] at h2
  exact le_of_mul_le_mul_left (by linarith) hκ

theorem abs_entry_le_add_diag_of_pos_def {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℝ} (hH : H.PosDef) (i j : n) :
    |H i j| ≤ H i i + H j j := by
  have h1 := hH.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
  have h2 := hH.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  have h3 : H j i = H i j := hH.1.apply i j
  have h4 := hH.diag_pos (i := i)
  have h5 := hH.diag_pos (i := j)
  simp only [star_trivial, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, single_dotProduct, one_mul,
    mulVec_single_one, Pi.add_apply, Pi.sub_apply, col_apply] at h1 h2
  rw [abs_le]
  constructor <;> linarith

theorem analytic_differentiation_1 : analytic_translation_condition := by
  intro derivation_coordinate_eq_sum deriv_eq_sub_base_value tensor_valuation_bound ad_mul_vec_eq_inclusion_mul_ad_mul_projection g β hβ hm
  have hI : I ∈ matrix_point_compatibility := by simp [matrix_point_compatibility]
  have low : ∀ β : ℂ → invariant_forms_submodule g, AnalyticOnNhd ℂ β matrix_point_compatibility → Set.MapsTo β matrix_point_compatibility (weight_submonoid g) → ∀ u ∈ matrix_point_compatibility, ∀ i,
      lift_paired_indices (β u) (.inr i) (.inl i) ≤ exists_integral_lift_of_integer u * lift_paired_indices (β I) (.inr i) (.inl i) := fun β hβ hm u hu i =>
    inv_diag_le_of_quadratic_bound (hm hu).2 (hm hI).2 (by linarith [one_le_integral_lift_1 hu]) (fun m h0 => (imaginary_quadratic_form_le ad_mul_vec_eq_inclusion_mul_ad_mul_projection hβ hm m h0 hu).1) i
  let γ : GermExpressionBound g := SymplecticGroup.symJ (Fin g) ℤ
  have blo_104 : integral_matrix_over_ring ℝ γ = Matrix.J (Fin g) ℝ := by
    ext (i | i) (j | j) <;> simp [γ, integral_matrix_over_ring, Matrix.J, one_apply]
  have hJ' : integral_matrix_over_ring ℝ γ⁻¹ = -Matrix.J (Fin g) ℝ := by
    have h1 : integral_matrix_over_ring ℝ γ * integral_matrix_over_ring ℝ γ⁻¹ = 1 := by
      have := (Matrix.map_mul (f := Int.castRingHom ℝ) (L := γ.1) (M := (γ⁻¹).1)).symm
      rw [← Submonoid.coe_mul, mul_inv_cancel] at this
      exact this.trans (Matrix.map_one _ (map_zero _) (map_one _))
    rw [← Matrix.inv_eq_right_inv h1, blo_104, J_inv]
  let H : ℂ → upper_half_plane_relation g ℝ := fun u => -(Matrix.J (Fin g) ℝ * lift_paired_indices (β u))
  have e1 : ∀ u i b, H u (.inl i) b = lift_paired_indices (β u) (.inr i) b := fun u i b => by
    simp [H, Matrix.mul_apply, Matrix.J, one_apply]
  have e2 : ∀ u i b, H u (.inr i) b = -lift_paired_indices (β u) (.inl i) b := fun u i b => by
    simp [H, Matrix.mul_apply, Matrix.J, one_apply]
  have spe_100 : ∀ u ∈ matrix_point_compatibility, ∀ i, lift_paired_indices (act_on_analytic_coordinates γ (β u)) (.inr i) (.inl i) = H u (.inr i) (.inr i) := fun u hu i => by
    rw [((tensor_valuation_bound g).2.2 γ).2 _ (hm hu), period_relation_action, blo_104, hJ', e2]
    simp [Matrix.mul_apply, Matrix.J, one_apply]
  have hd : ∀ u ∈ matrix_point_compatibility, ∀ a, H u a a ≤ exists_integral_lift_of_integer u * H I a a := by
    rintro u hu (i | i)
    · rw [e1, e1]
      exact low β hβ hm u hu i
    · rw [← spe_100 u hu, ← spe_100 I hI]
      exact low _ (((tensor_valuation_bound g).2.2 γ).1.comp hβ hm) (fun z hz => ((deriv_eq_sub_base_value g).2.2.2 γ _ (hm hz)).2.1) u hu i
  have A : ∀ p, ∃ C : ℝ, ∀ u ∈ matrix_point_compatibility, ‖β u p‖ ≤ C * exists_integral_lift_of_integer u := fun p => by
    have cont_diff_and_polynomial_of_linear_generators : ∀ (τ : WittCoordinateLift g) (a b : Fin g), ∑ i, ∑ j, ((Pi.single a 1 + Pi.single b 1 : Fin g → ℝ) i : ℂ) *
        (τ i j * (Pi.single a 1 + Pi.single b 1 : Fin g → ℝ) j) = τ a a + τ a b + (τ b a + τ b b) := fun τ a b => by
      simp [Pi.single_apply, apply_ite ofReal, add_mul, mul_add, Finset.sum_add_distrib]
      ring
    have F : ∀ a b : Fin g, ∃ C : ℝ, ∀ u ∈ matrix_point_compatibility,
        ‖sym (β u) a a + sym (β u) a b + (sym (β u) b a + sym (β u) b b)‖ ≤ C * exists_integral_lift_of_integer u := fun a b =>
      ⟨_, fun u hu => cont_diff_and_polynomial_of_linear_generators _ a b ▸ (imaginary_quadratic_form_le ad_mul_vec_eq_inclusion_mul_ad_mul_projection hβ hm _ (fun h => by
        have := congrFun h a
        simp only [Pi.add_apply, Pi.single_apply, if_true, Pi.zero_apply] at this
        split_ifs at this <;> norm_num at this) hu).2⟩
    obtain ⟨C1, h1⟩ := F p.1.1 p.1.2
    obtain ⟨card_common_zeros_le_of_not_dvd, h2⟩ := F p.1.1 p.1.1
    obtain ⟨vanishing_of_many_curve_points_2, h3⟩ := F p.1.2 p.1.2
    refine ⟨(4 * C1 + card_common_zeros_le_of_not_dvd + vanishing_of_many_curve_points_2) / 8, fun u hu => ?_⟩
    have h4 : sym (β u) p.1.1 p.1.2 = β u p := congrFun (comparison_sym (β u)) p
    have h5 : sym (β u) p.1.2 p.1.1 = β u p := (congrFun (congrFun (symmetrization_symmetric (β u)) _) _).trans h4
    have abv_100 := h1 u hu
    have h7 := h2 u hu
    have h_loc_9582 := h3 u hu
    rw [h4, h5] at abv_100
    generalize sym (β u) p.1.1 p.1.1 = x, sym (β u) p.1.2 p.1.2 = y, β u p = z at *
    have h_loc_102 := (norm_sub_le (4 * (x + z + (z + y)) - (x + x + (x + x))) (y + y + (y + y))).trans
      (add_le_add (norm_sub_le _ _) le_rfl)
    rw [show 4 * (x + z + (z + y)) - (x + x + (x + x)) - (y + y + (y + y)) = 8 * z by ring, norm_mul, norm_mul,
      Complex.norm_ofNat, Complex.norm_ofNat] at h_loc_102
    linarith
  choose C hC using A
  obtain ⟨C1, h1⟩ := (Set.finite_range C).bddAbove
  obtain ⟨card_common_zeros_le_of_not_dvd, h2⟩ := (Set.finite_range fun a => H I a a).bddAbove
  refine ⟨max C1 (2 * card_common_zeros_le_of_not_dvd), fun u hu => ?_⟩
  have hk := zero_le_one.trans (one_le_integral_lift_1 hu)
  have hH : ∀ a b, |H u a b| ≤ max C1 (2 * card_common_zeros_le_of_not_dvd) * exists_integral_lift_of_integer u := fun a b => by
    have h3 := mul_le_mul_of_nonneg_left (h2 ⟨a, rfl⟩) hk
    have h4 := mul_le_mul_of_nonneg_left (h2 ⟨b, rfl⟩) hk
    have h5 := mul_le_mul_of_nonneg_right (le_max_right C1 (2 * card_common_zeros_le_of_not_dvd)) hk
    linarith [abs_entry_le_add_diag_of_pos_def (H := H u) (derivation_coordinate_eq_sum g _ (hm hu)).2.1.2.2 a b, hd u hu a, hd u hu b]
  refine ⟨fun p => (hC p u hu).trans (mul_le_mul_of_nonneg_right ((h1 ⟨p, rfl⟩).trans (le_max_left _ _)) hk), ?_⟩
  rintro (i | i) b
  · rw [← abs_neg, ← e2]
    exact hH _ _
  · rw [← e1]
    exact hH _ _

end is_admissible_matrix.holds_for_admissible_forms
