import Mathlib
import P.PrimeQuotientSubstitutionRelations_M83749
import P.ContainsSpecialLinear_M76433
import P.ReducedPeriodMatrixMonotone_M23513
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace is_admissible_matrix.holds_for_admissible_forms.ThetaOrbitSeparation
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.holds_for_admissible_forms
variable {G g r : ℕ}

theorem dot_self_le_mul_quadratic_form {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) {c t : ℝ} (h : ∀ i j, |Y⁻¹ i j| ≤ c) (ht : g * c < t)
    (h0 : 0 < t) (m : Fin g → ℝ) : m ⬝ᵥ m ≤ t * (m ⬝ᵥ Y *ᵥ m) := by
  have hs : Yᵀ = Y := hY.1
  have a1 := prime_quotient_substitution_relations (S := -Y⁻¹) (IsSymm.neg hY.inv.1) (fun i j => by rw [Matrix.neg_apply, abs_neg]; exact h i j) ht
  have a2 := ((hY.inv.posSemidef.conjTranspose_mul_mul_same (t • Y - 1)).add a1.posSemidef).dotProduct_mulVec_nonneg m
  rw [conjTranspose_eq_transpose_of_trivial, show (t • Y - 1)ᵀ * Y⁻¹ * (t • Y - 1) + (-Y⁻¹ + t • 1) = t • (t • Y - 1) by
    simp only [transpose_sub, transpose_smul, transpose_one, hs, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, mul_nonsing_inv _ hY.det_pos.ne'.isUnit,
      nonsing_inv_mul _ hY.det_pos.ne'.isUnit]
    module, star_trivial, smul_mulVec, dotProduct_smul, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul,
    one_mulVec] at a2
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_right a2 h0 |> fun h => h)

theorem matrix_differential_condition_9 : analytic_inverse_condition := by
  rintro ad_cube_apply_eq_ad_apply ad_mul_vec_eq_inclusion_mul_ad_mul_projection g r m _ U H β ⟨hβ, h_mem_2487, C₂, h2⟩
  obtain ⟨C₁, h1⟩ := H.scaled_span_pow_mul_mem
  have hm := fun u hu => H.mem _ (h_mem_2487 (x := u) hu)
  obtain ⟨C, analytic_geometry, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ matrix_point_compatibility, ∀ i j, |(is_semisimple_ad_of_commuting (sym (β u)) i j).im| ≤ C * (1 + u.im) := by
    have analytic_at_of_local_condition : 0 ≤ Real.log (2 + |C₂|) := Real.log_nonneg (by linarith [abs_nonneg C₂])
    refine ⟨|C₁| * (Real.log (2 + |C₂|) + |C₂|), by positivity, fun u hu i j => (h1 _ (h_mem_2487 hu) i j).trans ?_⟩
    have h0 : 0 < u.im := hu
    rw [mul_assoc]
    refine mul_le_mul (le_abs_self _) ?_ (Real.log_nonneg (by linarith [norm_nonneg (U.x (β u))])) (abs_nonneg _)
    have a1 : 1 ≤ Real.exp (|C₂| * u.im) := Real.one_le_exp (by positivity)
    have a2 := (h2 u hu).trans (mul_le_mul (le_abs_self _) (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right (le_abs_self C₂) h0.le)) (Real.exp_pos _).le (abs_nonneg _))
    have a3 := Real.log_le_log (x := 2 + ‖U.x (β u)‖) (y := (2 + |C₂|) * Real.exp (|C₂| * u.im)) (by positivity) (by linarith)
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at a3
    nlinarith [mul_nonneg analytic_at_of_local_condition h0.le, abs_nonneg C₂]
  obtain ⟨N, w, a1, a2⟩ := shift ad_cube_apply_eq_ad_apply hβ hm hC
  obtain ⟨C', hC'⟩ := ad_mul_vec_eq_inclusion_mul_ad_mul_projection _ _ a1 fun u hu => (a2 u hu).1
  have hs : ∀ u ∈ matrix_point_compatibility, scalar_tower_polynomial_comparison (local_component_lifting (sym (β u))) ∈ weight_submonoid g := fun u hu =>
    show sym _ ∈ exi_130 g from (sym_of_symmetric (local_lift_symmetric _)).symm ▸ (hm u hu).2
  obtain ⟨C'', hC''⟩ := ad_mul_vec_eq_inclusion_mul_ad_mul_projection g (fun u => scalar_tower_polynomial_comparison (local_component_lifting (sym (β u)))) (fun u hu => (analytic_at_symmetric_comparison _).comp (hβ u hu)) hs
  obtain ⟨K, shifted_commutator_sandwich_eq_zero, mul_106, scaled_product_le_scaled_sq, connected_invariant_open_comparison, card_orthogonal_set_le⟩ : ∃ K : ℝ, 1 ≤ K ∧ 2 * C ≤ K ∧ |C'| * 5 + |N| * 3 * ‖w‖ ≤ K ∧ |C''| * 5 ≤ K ∧
      g * (|C''| * 5) < K := by
    have evr_100 : 0 ≤ |C'| * 5 + |N| * 3 * ‖w‖ := by positivity
    have blm_100 : 0 ≤ |C''| * 5 := by positivity
    have def_100 : 0 ≤ g * (|C''| * 5) := by positivity
    refine ⟨1 + 2 * C + (|C'| * 5 + |N| * 3 * ‖w‖) + |C''| * 5 + g * (|C''| * 5), ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  refine ⟨K, shifted_commutator_sandwich_eq_zero, fun u hx hy => ?_⟩
  have h0 : 0 < u.im := by linarith
  have hu : u ∈ matrix_point_compatibility := h0
  have evr_100 : u.im ≤ Real.exp (K * u.im) := by nlinarith [Real.add_one_le_exp (K * u.im)]
  have exi_122 := Real.exp_pos (K * u.im)
  have blm_100 : exists_integral_lift_of_integer u ≤ 5 * Real.exp (K * u.im) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left evr_100 (by norm_num))
    rw [exists_integral_lift_of_integer, div_le_iff₀ h0, Complex.sq_norm, normSq_apply]
    simp only [add_re, I_re, add_zero, add_im, I_im]
    nlinarith [abs_le.1 hx]
  have def_100 : ‖u + I‖ ≤ 3 * Real.exp (K * u.im) := by
    have := norm_add_le u I
    have := norm_le_abs_re_add_abs_im u
    rw [norm_I, abs_of_pos h0] at *
    linarith
  have par_102 : ∀ c : ℝ, c * exists_integral_lift_of_integer u ≤ |c| * 5 * Real.exp (K * u.im) := fun c => by
    rw [mul_assoc]; exact mul_le_mul (le_abs_self c) blm_100 (integral_lift_nonneg hu) (abs_nonneg c)
  refine ⟨⟨fun p => ((hC'' u hu).1 p).trans ((par_102 _).trans (mul_le_mul_of_nonneg_right connected_invariant_open_comparison exi_122.le)),
    dot_self_le_mul_quadratic_form (hs u hu).2 (fun i j => ((hC'' u hu).2 (.inr i) (.inl j)).trans (par_102 _)) ?_ (by positivity)⟩,
    fun p => le_trans ?_ (mul_le_mul_of_nonneg_right scaled_product_le_scaled_sq exi_122.le), fun i j => ?_⟩
  · rw [← mul_assoc]; exact mul_lt_mul_of_pos_right card_orthogonal_set_le exi_122
  · have c1 := ((hC' u hu).1 p).trans (par_102 _)
    have c2 := norm_sub_le ((β u + (N * (u + I)) • w) p) (N * (u + I) * w p)
    have curve_point_vanishing_of_fiber_hypotheses := mul_le_mul (mul_le_mul_of_nonneg_left def_100 (abs_nonneg N)) (norm_le_pi_norm w p) (norm_nonneg _) (by positivity)
    rw [show (β u + (N * (u + I)) • w) p - N * (u + I) * w p = β u p from add_sub_cancel_right _ _, norm_mul, norm_mul,
      norm_real, Real.norm_eq_abs] at c2
    linarith
  · refine (Real.exp_le_exp.2 ((hC u hu i j).trans (?_ : _ ≤ K * u.im))).trans (le_mul_of_one_le_left exi_122.le shifted_commutator_sandwich_eq_zero)
    nlinarith [mul_nonneg analytic_geometry (sub_nonneg.2 hy), mul_nonneg (sub_nonneg.2 mul_106) h0.le]

theorem gram_form_eq_quadratic_of_sum (τ : WittCoordinateLift g) : (fromRows τ (1 : WittCoordinateLift g))ᴴ * (Matrix.J (Fin g) ℂ * fromRows τ (1 : WittCoordinateLift g)) = τ - τᴴ := by
  rw [Matrix.J, fromBlocks_mul_fromRows, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
  simp [sub_eq_neg_add]
theorem im_diagonal_quadratic_form (γ : GermExpressionBound g) {τ τ' D : WittCoordinateLift g} (hτ' : τ'.IsSymm)
    (h : integral_matrix_over_ring ℂ γ * fromRows τ (1 : WittCoordinateLift g) = fromRows τ' (1 : WittCoordinateLift g) * D) (j : Fin g) : (τ j j).im =
      (fun i => (D i j).re) ⬝ᵥ τ'.map im *ᵥ (fun i => (D i j).re) + (fun i => (D i j).im) ⬝ᵥ τ'.map im *ᵥ fun i => (D i j).im := by
  have e1 : (integral_matrix_over_ring ℂ γ)ᴴ * Matrix.J (Fin g) ℂ * integral_matrix_over_ring ℂ γ = Matrix.J (Fin g) ℂ := by
    have blo_104 : (Matrix.J (Fin g) ℤ).map (Int.castRingHom ℂ) = Matrix.J (Fin g) ℂ := by
      ext (i | i) (j | j) <;> simp [Matrix.J, Matrix.one_apply]
    have := congrArg (·.map (Int.castRingHom ℂ)) (SymplecticGroup.mem_iff'.1 γ.2)
    simp only [Matrix.map_mul, blo_104] at this
    rw [show (integral_matrix_over_ring ℂ γ)ᴴ = γ.1ᵀ.map (Int.castRingHom ℂ) by ext i j; simp [integral_matrix_over_ring]]
    exact this
  have e2 : τ - τᴴ = Dᴴ * ((τ' - τ'ᴴ) * D) := by
    rw [← gram_form_eq_quadratic_of_sum, ← gram_form_eq_quadratic_of_sum, ← e1, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ (integral_matrix_over_ring ℂ γ)ᴴ, ← conjTranspose_mul, h, e1,
      conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have spe_100 := congrArg (fun A : WittCoordinateLift g => (A j j).im) e2
  simp only [Matrix.mul_apply, Finset.mul_sum, im_sum, Matrix.sub_apply, conjTranspose_apply, sub_im, star_def, conj_im,
    sub_neg_eq_add] at spe_100
  refine mul_left_cancel₀ two_ne_zero ?_
  rw [two_mul (τ j j).im, spe_100]
  simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_add_distrib, map_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [hτ'.apply i k]
  simp only [mul_im, mul_re, sub_re, sub_im, conj_re, conj_im]
  ring

theorem matrix_differential_estimate_2 : analytic_composition_condition_4 := by
  intro a2 deriv_eq_sub_base_value analytic_criterion g M 𝒯 hL
  obtain ⟨-, -, -, eva_108, -, -, h_loc_11455, -⟩ := a2 g M 𝒯 hL
  obtain ⟨-, -, c', c, η, hc, hcc, -, h_loc_10644, -, hB⟩ := hL
  obtain ⟨C, δ, hδ, h_mem_1416⟩ := hB.decay
  refine ⟨1 + g.factorial * c⁻¹ ^ g / δ ^ 2, g, fun v wed_100 X hX hs => ?_⟩
  obtain ⟨γ, hγ⟩ := h_loc_10644 _ wed_100
  replace hγ := reduced_period_matrix_monotone hc hcc hγ
  obtain ⟨-, e1, e2, -⟩ := (analytic_criterion g v).2 γ ((deriv_eq_sub_base_value g).2.2.2 γ v wed_100).1
  rw [e1] at e2
  have evr_100 : ∀ (m : Fin g → ℝ) (i), c ^ 2 * m i ^ 2 ≤ m ⬝ᵥ (arithmeticAction_1 γ.1 (sym v)).map im *ᵥ m := fun m i => by
    refine le_trans ?_ (hγ.2.2.2.1 m)
    rw [sq c, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (hγ.2.1 i) (sq_nonneg _)).trans (Finset.single_le_sum
      (f := fun i => (arithmeticAction_1 γ.1 (sym v) i i).im * m i ^ 2) (fun k _ => mul_nonneg (hc.le.trans (hγ.2.1 k)) (sq_nonneg _))
      (Finset.mem_univ i))) hc.le
  have blm_100 : ∀ i j, ‖den γ.1 (sym v) i j‖ ≤ c⁻¹ * X := fun i j => by
    have a1 := (add_le_add (evr_100 _ i) (evr_100 _ i)).trans_eq (im_diagonal_quadratic_form γ hγ.1.1 e2 j).symm
    have a2 := (im_le_norm _).trans (hs.1 (reindex_sigma_of_admissible j j))
    rw [← sym_apply v j j] at a2
    rw [le_inv_mul_iff₀ hc]
    refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
    rw [mul_pow, Complex.sq_norm, normSq_apply]
    nlinarith
  have def_100 : ‖(den γ.1 (sym v)).det‖ ≤ g.factorial * (c⁻¹ * X) ^ g := by
    have := Matrix.det_le (abv := NormedField.toAbsoluteValue ℂ) blm_100
    rwa [Fintype.card_fin, nsmul_eq_mul] at this
  obtain ⟨⟨i, hi⟩, -⟩ := h_mem_1416 _ hγ
  have par_102 := pow_le_pow_left₀ hδ.le (hi.trans (norm_le_pi_norm _ i)) 2
  rw [h_loc_11455 γ _ wed_100] at par_102
  have auxiliary_height_bound := norm_pos_iff.2 (eva_108 _ wed_100)
  have polynomial_matrix_data_1 : ‖number_field_evaluation_estimate M (sym v)‖⁻¹ ^ 2 ≤ g.factorial * c⁻¹ ^ g / δ ^ 2 * X ^ g := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), inv_pow, inv_mul_le_iff₀' (by positivity), mul_assoc _ _ (X ^ g),
      ← mul_pow]
    exact par_102.trans (mul_le_mul_of_nonneg_right def_100 (by positivity))
  have ideal_polynomial_data := one_le_pow₀ hX (n := g)
  nlinarith [sq_nonneg (‖number_field_evaluation_estimate M (sym v)‖⁻¹ - 1), inv_pos.2 auxiliary_height_bound]

end is_admissible_matrix.holds_for_admissible_forms.ThetaOrbitSeparation
