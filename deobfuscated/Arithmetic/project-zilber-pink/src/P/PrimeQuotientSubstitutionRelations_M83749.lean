import Mathlib
import P.TrdegOfIndependentCoordinatePolynomial_M17387
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace is_admissible_matrix.holds_for_admissible_forms.ThetaOrbitSeparation
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.holds_for_admissible_forms
variable {G g r : ℕ}

theorem prime_quotient_substitution_relations {S : IteratedIdealBounds r ℝ} (hS : S.IsSymm) {c t : ℝ} (h : ∀ i j, |S i j| ≤ c) (ht : r * c < t) :
    (S + t • (1 : IteratedIdealBounds r ℝ)).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (hS.add (isSymm_one.smul t)) fun x hx => ?_
  have h1 : 0 < x ⬝ᵥ x := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
    fun e => hx (dotProduct_self_eq_zero.1 e.symm)
  have h2 : ∑ i, ∑ j, -(c / 2 * (x i * x i + x j * x j)) ≤ x ⬝ᵥ S *ᵥ x := Finset.sum_le_sum fun i _ => by
    rw [mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have a := abs_le.1 (h i j)
    nlinarith [mul_nonneg (sub_nonneg.2 a.1) (sq_nonneg (x i + x j)), mul_nonneg (sub_nonneg.2 a.2) (sq_nonneg (x i - x j))]
  simp only [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_left_comm _ (r : ℝ)] at h2
  rw [star_trivial, add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  have h3 := mul_lt_mul_of_pos_right ht h1
  change -(c / 2 * (r * (x ⬝ᵥ x) + r * (x ⬝ᵥ x))) ≤ _ at h2
  linarith

theorem scalar_identity_embedding (c : ℂ) : sym (scalar_tower_polynomial_comparison (idempotent_glue_mul g (1 : WittCoordinateLift r))) = idempotent_glue_mul g 1 ∧ c • idempotent_glue_mul g (1 : WittCoordinateLift r) = idempotent_glue_mul g (c • 1) := by
  constructor
  · exact sym_of_symmetric ((isSymm_zero.fromBlocks transpose_zero isSymm_one).submatrix _)
  · ext i j
    simp only [idempotent_glue_mul, reindex_apply, Matrix.smul_apply, submatrix_apply]
    rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j <;> simp

theorem shift (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) {β : ℂ → invariant_forms_submodule (g + r)} (hβ : AnalyticOnNhd ℂ β matrix_point_compatibility) (hm : ∀ u ∈ matrix_point_compatibility, sym (β u) ∈ theta_coordinate_value_pow_four_transform g r) {C : ℝ}
    (hC : ∀ u ∈ matrix_point_compatibility, ∀ i j, |(is_semisimple_ad_of_commuting (sym (β u)) i j).im| ≤ C * (1 + u.im)) : ∃ (N : ℝ) (w : invariant_forms_submodule (g + r)),
      AnalyticOnNhd ℂ (fun u => β u + (N * (u + I)) • w) matrix_point_compatibility ∧ ∀ u ∈ matrix_point_compatibility, β u + (N * (u + I)) • w ∈ weight_submonoid (g + r) ∧
        local_component_lifting (sym (β u + (N * (u + I)) • w)) = local_component_lifting (sym (β u)) ∧ elliptic_quotient_parameter (sym (β u + (N * (u + I)) • w)) = elliptic_quotient_parameter (sym (β u)) := by
  refine ⟨r * C + 1, scalar_tower_polynomial_comparison (idempotent_glue_mul g 1), fun u hu => (hβ u hu).add
    ((analyticAt_const.mul (analyticAt_id.add analyticAt_const)).smul analyticAt_const), fun u hu => ?_⟩
  obtain ⟨-, a1, -, a2⟩ := (ad_cube_apply_eq_ad_apply g r).1 _ (hm u hu)
  rw [weight_submonoid, Set.mem_setOf_eq, sym_add_smul_2, (scalar_identity_embedding 0).1, (scalar_identity_embedding _).2, a2]
  obtain ⟨evr_100, blm_100, def_100, par_102, -⟩ := (ad_cube_apply_eq_ad_apply g r).2.1 _ (hm u hu).2 (elliptic_quotient_parameter (sym (β u))) _
    (a1.add (isSymm_one.smul (((r * C + 1 : ℝ) : ℂ) * (u + I))))
  refine ⟨((ad_cube_apply_eq_ad_apply g r).1 _ evr_100).2.2.1.2 ?_, blm_100, def_100⟩
  have h0 : 0 < u.im := hu
  rw [par_102]
  convert prime_quotient_substitution_relations (a1.map im) (hC u hu) (t := (r * C + 1) * (1 + u.im)) (by linarith) using 1
  ext i j
  simp only [map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, add_im, smul_eq_mul]
  split_ifs
  · rw [mul_one, mul_one, im_ofReal_mul, add_im, I_im, add_comm u.im]
  · simp

theorem integral_lift_nonneg {u : ℂ} (hu : u ∈ matrix_point_compatibility) : 0 ≤ exists_integral_lift_of_integer u := div_nonneg (sq_nonneg _) (le_of_lt hu)
theorem parameter_triple_injective {a a' : upper_half_plane_relation g ℚ} {b b' : is_projective_tensor_power g r ℚ} {c c' : IteratedIdealBounds r ℚ} (h : rel_index_bound_and_finite_cover a b c = rel_index_bound_and_finite_cover a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  obtain ⟨h1, h2, -, h3⟩ := fromBlocks_inj.1 ((reindex (spe_100 g r) (spe_100 g r)).injective h)
  obtain rfl := (fromCols_inj h2).2
  exact ⟨h1, rfl, sub_left_injective (fromBlocks_inj.1 h3).2.1⟩
theorem transpose_bilinear_operation (p q : is_projective_tensor_power g r ℝ) : (bilinear_operation_bound p q).IsSymm := by
  unfold Matrix.IsSymm bilinear_operation_bound
  simp only [transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  abel

theorem analytic_matrix_continuity_1 : analytic_extension_condition_23 := by
  intro exists_square_decomposition_of_quartic dot_product_singleton_words ad_cube_apply_eq_ad_apply deriv_eq_sub_base_value ad_mul_vec_eq_inclusion_mul_ad_mul_projection pa pb g r d e _ _ h S Γ H
  have ex : ∀ γ : Γ, ∃ (γ₀ : GermExpressionBound g) (b : is_projective_tensor_power g r ℚ) (c : IteratedIdealBounds r ℚ), γ₀.1 = algebraic_descent_of_valuation_tests γ.1.1 ∧ c.IsSymm ∧
      exists_derivation_over_algebraic_extension γ.1.1 = rel_index_bound_and_finite_cover (integral_matrix_over_ring ℚ γ₀) b c := fun γ => by
    obtain ⟨h1, γ₀, b, c, h2, h3⟩ := (dot_product_singleton_words g r).2.2.1 γ.1 (H.admissible_on_group _ γ.2)
    obtain ⟨a, -, b', c', h4, h5⟩ := (((dot_product_singleton_words g r).1 ℚ).1 _).1 h1
    exact ⟨γ₀, b', c', h2, h4, h5.trans (by rw [(parameter_triple_injective (h5.symm.trans h3)).1]; rfl)⟩
  choose π b c e1 e2 spe_100 using ex
  have sp : ∀ γ : GermExpressionBound g, integral_matrix_over_ring ℚ γ ∈ symplecticGroup (Fin g) ℚ := fun γ => ((exists_square_decomposition_of_quartic g).2.1 γ).1
  have mu := fun γ δ : Γ => parameter_triple_injective ((spe_100 (γ * δ)).symm.trans ((Matrix.map_mul (f := Int.castRingHom ℚ)).trans
    ((congrArg₂ (· * ·) (spe_100 γ) (spe_100 δ)).trans ((((dot_product_singleton_words g r).1 ℚ).2.2 _ (sp _) _ _).2.1 _ _ _))))
  have hc : ∀ y : invariant_forms_submodule (g + r), sym (scalar_tower_polynomial_comparison (local_component_lifting (sym y))) = local_component_lifting (sym y) := fun y => sym_of_symmetric (local_lift_symmetric y)
  have law : ∀ γ : Γ, ∀ p ∈ S, local_component_lifting (sym (act_on_analytic_coordinates γ.1 p.2.1)) = arithmeticAction_1 (π γ).1 (local_component_lifting (sym p.2.1)) ∧
      elliptic_quotient_parameter (sym (act_on_analytic_coordinates γ.1 p.2.1)) = integral_matrix_over_ring ℝ (π γ) * elliptic_quotient_parameter (sym p.2.1) + exists_positive_trace_ratio (b γ) ∧ is_semisimple_ad_of_commuting (sym (act_on_analytic_coordinates γ.1 p.2.1)) = is_semisimple_ad_of_commuting (sym p.2.1) +
        exists_nonzero_twisted_power_sum (exists_positive_trace_ratio (c γ) + (2 : ℝ)⁻¹ • bilinear_operation_bound (exists_positive_trace_ratio (b γ)) (integral_matrix_over_ring ℝ (π γ) * elliptic_quotient_parameter (sym p.2.1))) := fun γ p hp => by
    have hm := H.mem p hp
    obtain ⟨a0, a1, -⟩ := (ad_cube_apply_eq_ad_apply g r).1 _ hm
    have a2 := ((ad_cube_apply_eq_ad_apply g r).2.1 (local_component_lifting _) hm.2 (elliptic_quotient_parameter (sym p.2.1)) _ a1).2.2.2.2 _ (sp (π γ)) (b γ) _ (e2 γ)
    rw [a0, ← spe_100, show toR (integral_matrix_over_ring ℚ (π γ)) = integral_matrix_over_ring ℝ (π γ) by ext i j; simp [toR, integral_matrix_over_ring]] at a2
    rw [((deriv_eq_sub_base_value _ _).2 _ ((H.local_orbit_comparison.mem p hp).2 _ γ.2)).2.1, (exists_square_decomposition_of_quartic _).1, a2, (exists_square_decomposition_of_quartic g).1]
    obtain ⟨-, blm_100, def_100, par_102, -⟩ := (ad_cube_apply_eq_ad_apply g r).2.1 _ (((exists_square_decomposition_of_quartic g).2.2.2 _ (sp (π γ))).2 (local_component_lifting _) hm.2).1
      (integral_matrix_over_ring ℝ (π γ) * elliptic_quotient_parameter (sym p.2.1) + exists_positive_trace_ratio (b γ)) _ (a1.add ((((e2 γ).map (Rat.cast : ℚ → ℝ)).add
        ((transpose_bilinear_operation (exists_positive_trace_ratio (b γ)) (integral_matrix_over_ring ℝ (π γ) * elliptic_quotient_parameter (sym p.2.1))).smul (2 : ℝ)⁻¹)).map ofReal))
    exact ⟨blm_100, def_100, par_102⟩
  refine ⟨{ pr := fun y => scalar_tower_polynomial_comparison (local_component_lifting (sym y))
            π := MonoidHom.mk' π fun γ δ => Subtype.ext (Matrix.map_injective (Int.cast_injective (α := ℚ))
              ((mu γ δ).1.trans (Matrix.map_mul (f := Int.castRingHom ℚ)).symm))
            ana_103 := fun p hp => ⟨analytic_at_symmetric_comparison _, show sym _ ∈ exi_130 g from (hc _).symm ▸ (H.mem p hp).2⟩
            modular_action_equivariance := fun γ p hp => congrArg scalar_tower_polynomial_comparison ((law γ p hp).1.trans (congrArg _ (hc _).symm))
            v := fun y => elliptic_quotient_parameter (sym y)
            s₁ := fun y => (is_semisimple_ad_of_commuting (sym y)).map re
            s₂ := fun y => (is_semisimple_ad_of_commuting (sym y)).map im
            b := b
            c := c
            automorphy_factor_action := ⟨e2, fun γ δ => (mu γ δ).2.1, fun γ δ => (mu γ δ).2.2⟩
            ran := fun p hp => ?_
            law := fun γ p hp => ⟨(law γ p hp).2.1, ?_, ?_⟩
            cr := fun p hp z => ?_
            scaled_span_pow_mul_mem := fun β hβ => ?_ }, fun x => ⟨rfl, rfl, rfl, rfl⟩, fun γ => ⟨e1 γ, spe_100 γ⟩⟩
  · obtain ⟨-, a1, a2, a3, -⟩ := pa g r _ (H.mem p hp)
    have le_one_sub_inv_mul := ((ad_cube_apply_eq_ad_apply g r).1 _ (H.mem p hp)).2.1
    exact ⟨a1, a2, a3, le_one_sub_inv_mul.map re, le_one_sub_inv_mul.map im⟩
  · rw [(law γ p hp).2.2]; ext i j
    simp only [map_apply, exists_nonzero_twisted_power_sum, Matrix.add_apply (is_semisimple_ad_of_commuting _), add_im, ofReal_im, add_zero]
  · rw [(law γ p hp).2.2, add_assoc]; ext i j; rfl
  · rw [lift_paired_indices, hc]; exact (pa g r _ (H.mem p hp)).2.2.2.2 z
  · obtain ⟨C, hC⟩ := H.scaled_span_pow_mul_mem β hβ
    obtain ⟨N, w, a1, a2⟩ := shift ad_cube_apply_eq_ad_apply (β := fun u => (β u).2.1)
      (fun u hu => analyticAt_fst.comp (analyticAt_snd.comp (hβ.ana_103 u hu))) (fun u hu => H.mem _ (hβ.mem u hu)) hC
    obtain ⟨C', hC'⟩ := ad_mul_vec_eq_inclusion_mul_ad_mul_projection _ _ a1 fun u hu => (a2 u hu).1
    refine ⟨max C ((g + r : ℕ) * C'), fun u hu => ⟨?_, fun i j => (hC u hu i j).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg zero_le_one (le_of_lt hu)))⟩⟩
    have a3 := pb g r _ (a2 u hu).1
    rw [(a2 u hu).2.1, (a2 u hu).2.2] at a3
    rw [invariant_form_coordinates, lift_paired_indices, hc]
    refine a3.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (integral_lift_nonneg hu)))
    rw [trace, ← Finset.sum_neg_distrib, mul_assoc]
    refine (Finset.sum_le_sum fun i _ => (neg_le_abs _).trans ((hC' u hu).2 (.inl i) (.inr i))).trans ?_
    simp

end is_admissible_matrix.holds_for_admissible_forms.ThetaOrbitSeparation
