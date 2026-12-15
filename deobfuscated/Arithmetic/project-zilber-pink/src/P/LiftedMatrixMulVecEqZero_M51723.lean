import P.MemOfIterateSmulRelation_M25776

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.IntegralPolynomial_2
open Matrix IsHypersurfacePresentation
open L (SurjectiveParabolicLieEndomorphism)
open multivariate_polynomial_analytic_hypothesis (Ari_100 pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition)
variable {D : IsHypersurfacePresentation} {p n : ℕ}
theorem lifted_matrix_mul_vec_eq_zero (hp : p.Prime) (h3 : 3 < p) {Φ : transform_compatible n ℚ} {z : complex_coordinate_condition n ℚ} {a : transform_compatible n (EventuallyRingHom p)}
    (h : ∀ M, Ari_100 p M → ∃ v, matrix_congruent_at_level M (skew_adjoint_of_hermitian_contraction p v) a ∧ (Φ * v) *ᵥ z = 0) : (skew_adjoint_of_hermitian_contraction p Φ * a) *ᵥ isa_101 p z = 0 := by
  let Z : transform_compatible n ℚ := .of fun i _ => z i
  obtain ⟨d, A, d0, -, e⟩ := exists_local_integral_of_valuation_mem (p := p) ∅ one_pos (α := Φ) nofun
  obtain ⟨d', A', h_loc_19278, -, e'⟩ := exists_local_integral_of_valuation_mem (p := p) ∅ one_pos (α := Z) nofun
  rw [Nat.cast_one, one_smul] at e e'
  have : ((d * d' : ℕ) : EventuallyRingHom p) • (skew_adjoint_of_hermitian_contraction p Φ * a * skew_adjoint_of_hermitian_contraction p Z) = 0 := eq_of_all_level_congruences hp h3 fun M l => valuation_condition_iff_cartier_1.2 fun q => by
    obtain ⟨v, c, k⟩ := h M l
    have := ((cartier_operator_of_scaled_matrix ⟨A, e.symm⟩).mul (valuation_condition_iff_cartier_1.1 c q).symm one_pos.le (norm_nonneg _)).mul (cartier_operator_of_scaled_matrix ⟨A', e'.symm⟩) (by positivity) one_pos.le
    rwa [one_mul, mul_one, smul_mul_assoc, smul_mul_smul_comm, ← Nat.cast_mul, mul_sub, sub_mul, ← local_matrix_map_mul, ← local_matrix_map_mul,
      show Φ * v * Z = 0 from Matrix.ext fun i j => congrFun k i, residue_matrix_eq_map_matrix 0, map_zero, smul_sub, smul_zero] at this
  exact funext fun i => funext fun q => norm_le_zero_iff.1 ((smod_iff_pow_dvd_sub (r := 0) (mul_pos d0 h_loc_19278)).1 (cartier_operator_congr this fun _ _ => by simp) i i)
theorem coordinate_transform_fixed_point {t θ N y} (h : EvenAutomorphicFunctionConditions D t θ N) (e : ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) = 0) : integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials θ y = y := by
  have f := fun a => (pow_one θ ▸ (h.2.2 1 one_pos).2 a).2
  by_cases z : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t = 0
  · exact fixes_residue_of_fixes_generators (mem_derivation_residue_set_top y) fun a _ => f a (by rw [z, L.ad_zero_2, zero_mulVec])
  have k : ∀ α ∈ Algebra.adjoin ℚ {ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)}, ∃ c : ℚ, integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials α y = c • y ∧ α *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t = c • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t := fun α m => by
    induction m using Algebra.adjoin_induction with
    | mem x m =>
      rw [L.ad_mul_vec_eq_neg_swap, neg_eq_zero, local_approximation_bound.ad_rat_cast_2] at e
      exact ⟨0, m ▸ e.trans (zero_smul _ _).symm, m ▸ (L.ad_mul_vec_self_1 _).trans (zero_smul _ _).symm⟩
    | algebraMap r => exact ⟨r, funext fun i => by simp [integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials, algebraMap_eq_diagonal, diagonal_map, mulVec_diagonal, Rat.smul_def],
        by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]⟩
    | add x y _ _ a b =>
      obtain ⟨c, a, a'⟩ := a; obtain ⟨d, b, b'⟩ := b
      exact ⟨c + d, by rw [add_smul, ← a, ← b, integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials, Matrix.map_add _ Rat.cast_add, add_mulVec]; rfl, by rw [add_mulVec, add_smul, a', b']⟩
    | mul x y _ _ a b =>
      obtain ⟨c, a, a'⟩ := a; obtain ⟨d, b, b'⟩ := b
      exact ⟨d * c, by rw [action_iff_mul_action, b, mul_smul, ← a]; exact mulVec_smul _ _ _, by rw [← mulVec_mulVec, b', mulVec_smul, a', mul_smul]⟩
  obtain ⟨c, a, b⟩ := k θ h.2.1
  rw [a, smul_left_injective ℚ z (b.symm.trans ((f _ (L.ad_mul_vec_self_1 _)).trans (one_smul _ _).symm)), one_smul]
theorem period_bound_of_arithmetic_variety (lie_102 : uniform_matrix_algebra_condition fun e c => PeriodGrowthBounds e c) (grp : even_theta_relations_condition_5) (red : valuation_reduction_principle) (split_frame_polynomial_bound : differential_integrality_property) (exists_ring_model_of_product_independence : polynomial_family_property_1) (arithmetic_variety_of_minpoly : arithmetic_variety_condition_1) : prime_polynomial_condition := fun D C g₀ complexity_select_option => by
  obtain ⟨c1, -, grp⟩ := grp D C g₀ complexity_select_option
  obtain ⟨c2, -, red⟩ := red D C g₀ complexity_select_option
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, matrix_criterion_of_valuation_reduction, split_frame_polynomial_bound⟩ := split_frame_polynomial_bound D C g₀ complexity_select_option
  obtain ⟨integer_ring_criterion_of_saturation, -, lie_102⟩ := lie_102 D C g₀ complexity_select_option
  refine ⟨c1 + c2 + curve_point_vanishing_of_fiber_hypotheses + integer_ring_criterion_of_saturation + 3, by omega, fun p hp e eg hc P b γ u t θ N W w 𝔱 V x bs mk root_system_element cN exists_rational_intertwiner_of_weight_vanishing matrix_condition_of_principal_part lw ⟨wK, ⟨x₀, homogeneous_relation_matrix⟩, tg⟩ hx tV hw => ?_⟩
  have h3 : 3 < p := by omega
  have ga := (grp p e eg (by omega)).2.1
  obtain ⟨r1, r2, -⟩ := red p e eg (by omega)
  replace split_frame_polynomial_bound := (split_frame_polynomial_bound p e eg (by omega)).2
  obtain ⟨w, rfl⟩ := isUnit_nonsing_inv_iff.1 (split_frame_polynomial_bound _ wK.1).1.1
  have h_loc_16146 := (split_frame_polynomial_bound _ bs.2.2.2.1.1).1
  obtain ⟨γ, rfl⟩ := h_loc_16146.1
  obtain ⟨θ, rfl⟩ := polynomial_ideal_point_set_condition.exists_adjoin_coeffs_of_valuation_cover (ideal_point_of_weighted_pullback exists_rational_intertwiner_of_weight_vanishing.1)
  simp only [root_coroot_compatibility_3, ← coe_units_inv, inv_inv] at wK tg
  have iterated_directional_deriv : IsTraceDualFrame 1 w := (trace_dual_frame_of_level wK).exi_104
  have localize_at_element : SurjectiveParabolicLieEndomorphism D.L w.1 := SurjectiveParabolicLieEndomorphism.exi_104 (split_frame_polynomial_bound _ wK.1).1.2 w.inv_mul
  have h_loc_7326 : Commute γ (le_pow_of_exponent_le p θ) := Units.ext (commute_of_mem_adjoin_1 exists_rational_intertwiner_of_weight_vanishing.2.1 h_loc_16146 (adic_completion_congr hp.out h3 root_system_element (exists_ring_model_of_product_independence D C _ _ _ mk t matrix_condition_of_principal_part)))
  have bounded_weighted_family_estimate : Commute w (le_pow_of_exponent_le p θ) := Units.ext (commute_of_mem_adjoin_1 exists_rational_intertwiner_of_weight_vanishing.2.1 ⟨w.isUnit, localize_at_element⟩ (by
    have := lifted_matrix_mul_vec_eq_zero hp.out h3 (Φ := 1) (z := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) (a := w.1 - 1) fun M l => ⟨pairing_condition_of_abs_det_le (W M).1 - 1, valuation_condition_iff_cartier_1.2 fun q => by
      rw [skew_adjoint_sub, endpoint_order_one, sub_sub_sub_cancel_right]; exact valuation_condition_iff_cartier_1.1 (lw M l.1 l.2.2) q, by
      rw [one_mul, sub_mulVec, one_mulVec, sub_eq_zero]; exact (local_approximation_bound.int_mul_vec_cast_rat _ _).symm.trans (congrArg prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (hw M l).1)⟩
    rwa [endpoint_order_one, one_mul, sub_mulVec, one_mulVec, sub_eq_zero] at this))
  have h_loc_15114 := K.skew_adjoint_mem_fiber (p := p) exists_rational_intertwiner_of_weight_vanishing.1
  have fx : ∀ η, integral_matrix_candidates e γ (le_pow_of_exponent_le p θ) η → ∀ z ∈ 𝔱, (w⁻¹ * η * w).1 *ᵥ isa_101 p z = isa_101 p z := fun η a z m =>
    (mulVec_mulVec _ _ _).symm.trans ((tg _ a.1).1.1 ⟨congrArg Units.val a.2.1, congrArg Units.val a.2.2⟩ z m)
  refine ⟨hx, fun z m => by_contra fun k => ?_, hw, fun N₁ g lv hg gt dg invariant_form_functional => (mem_of_iterate_smul_relation (θ := le_pow_of_exponent_le p θ) (lie_102 p e eg (by omega)) localize_at_element iterated_directional_deriv bs ⟨h_loc_15114, ?_, h_loc_7326⟩
    (trace_pairing_nondegenerate (ideal_point_of_weighted_pullback exists_rational_intertwiner_of_weight_vanishing.1)) root_system_element (fun M l => lw M l.1 l.2.2) _ (fun s a b η c => ?_) lv hg (commute_of_mem_adjoin_1 exists_rational_intertwiner_of_weight_vanishing.2.1
      ⟨(polynomial_ideal_point_set_condition.exists_adjoin_coeffs_of_valuation_cover dg).map (exists_ring_realization_of_stabilizer p).mapMatrix, map_ad_intertwining (exists_ring_realization_of_stabilizer p) hg.1⟩ (by rw [padic_cast_mul_vec, gt])) dg invariant_form_functional).trans
    (Nat.cast_le.2 (Nat.pow_le_pow_right (mul_pos exists_rational_intertwiner_of_weight_vanishing.1.1 hp.out.pos) (by omega)))⟩
  · obtain ⟨φ, a, b⟩ := V.exists_dual_map_eq_bot_of_notMem k inferInstance
    have := (Submodule.span_le (p := LinearMap.ker (skew_adjoint_of_hermitian_contraction p (LinearMap.toMatrix' (φ.smulRight z)) * w⁻¹.1).mulVecLin)).2 (by
      rintro _ ⟨v, mv, rfl⟩
      refine lifted_matrix_mul_vec_eq_zero hp.out h3 fun M l => ⟨pairing_condition_of_abs_det_le (W M)⁻¹.1, valuation_condition_iff_cartier_1.2 fun q => K.cartier_operator_sub_inverses (valuation_condition_iff_cartier_1.1 (lw M l.1 l.2.2) q) (norm_nonneg _)
        (le_pow_of_exponent_le p (exists_bounded_conjugate_cocharacter (Int.castRingHom ℚ) (W M))).inv_mul w.mul_inv (cartier_operator_of_integer_matrix _) (trace_dual_one_iff.1 iterated_directional_deriv q).2, ?_⟩
      have i : ∀ v, pairing_condition_of_abs_det_le (W M)⁻¹.1 *ᵥ pairing_condition_of_abs_det_le (W M).1 *ᵥ v = v := fun v => by
        rw [mulVec_mulVec, ← coordinate_map_mul_vec, Units.inv_mul, K.det_bound_one, one_mulVec]
      obtain ⟨v', e⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective ((pairing_condition_of_abs_det_le (W M).1).mulVecLin.restrict (hw M l).2) from
        fun _ _ e => Subtype.ext ((i _).symm.trans ((congrArg (_ *ᵥ ·.1) e).trans (i _)))) ⟨v, mv⟩
      rw [← mulVec_mulVec, ← show pairing_condition_of_abs_det_le (W M).1 *ᵥ v'.1 = v from congrArg Subtype.val e, i, LinearMap.toMatrix'_mulVec,
        LinearMap.smulRight_apply, show φ v' = 0 from b.le ⟨_, v'.2, rfl⟩, zero_smul]) (tV z m)
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, Units.inv_mul_cancel_right, padic_cast_mul_vec, LinearMap.toMatrix'_mulVec] at this
    exact smul_ne_zero a (fun e : z = 0 => k (e ▸ V.zero_mem)) (rational_coordinate_embedding_injective (this.trans (funext fun _ => funext fun _ => Rat.cast_zero.symm)))
  · obtain ⟨a1, ⟨_, -, -, -, -, _, _, ⟨-, ok, -⟩, -⟩, -⟩ := bs
    exact (((r2 _ _).2 (r1 P ok).1).2.1 ⟨P.y, P.a * skew_adjoint_of_hermitian_contraction p θ, P.E * integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses θ⁻¹.1⟩ (.inr ⟨N, cN, θ, exists_rational_intertwiner_of_weight_vanishing.1, (coordinate_transform_fixed_point exists_rational_intertwiner_of_weight_vanishing matrix_condition_of_principal_part).symm,
      by rw [a1, one_mul, mul_one], by rw [Matrix.mul_assoc, ← matrix_lift_mul_2, θ.inv_mul, transform_single_one, Matrix.mul_one]⟩)).valuation_comparison_of_linear_forms _
  obtain ⟨t₀, m, k⟩ := arithmetic_variety_of_minpoly D 𝔱 x₀ s homogeneous_relation_matrix ⟨a, ((isUnit_iff_isUnit_det _).1 s.isUnit).ne_zero, b⟩
  refine Units.ext (commute_of_mem_adjoin_1 k ⟨Units.isUnit _, ((localize_at_element.exi_104 w.mul_inv).mul (split_frame_polynomial_bound _ (c.elim (· ▸ h_loc_15114) (ga ·.1))).1.2).mul localize_at_element⟩
    (c.elim (fun c => ?_) (fx _ · _ m)))
  have := fx (le_pow_of_exponent_le p θ ^ curve_point_vanishing_of_fiber_hypotheses) ⟨(split_frame_polynomial_bound _ h_loc_15114).2, h_loc_7326.symm.pow_left _, .pow_self _ _⟩ _ m
  rw [(bounded_weighted_family_estimate.pow_right _).inv_mul_cancel, ← map_pow] at this
  rw [c, bounded_weighted_family_estimate.inv_mul_cancel]
  exact (padic_cast_mul_vec _ _).trans (congrArg _ ((pow_one θ.1 ▸ (exists_rational_intertwiner_of_weight_vanishing.2.2 1 one_pos).2 _).2 (((exists_rational_intertwiner_of_weight_vanishing.2.2 _ matrix_criterion_of_valuation_reduction).2 _).1 (rational_coordinate_embedding_injective ((padic_cast_mul_vec _ _).symm.trans this)))))

end finite_scale_index.RankedValueSpace.IntegralPolynomial_2
