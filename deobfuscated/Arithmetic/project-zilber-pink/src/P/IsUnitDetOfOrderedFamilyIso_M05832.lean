import P.ExistsSectionDerivativeMatrix_M71544
import P.AevalPreservesCongruence_M95820
import P.LieNormBound_M15518
import P.MemHomogeneousSystem_M78420

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.weight_submonoid.Q
open Matrix Complex finite_scale_index.analytic_on_complex_ball finite_scale_index.analytic_on_complex_ball.P finite_scale_index.fib_100.Ab finite_scale_index.H finite_scale_index.weight_submonoid.P
open finite_scale_index.L (lie_norm_bound lie_matrix_norm_bound canonical_heights)
open finite_scale_index.fib_100 (exists_auxiliary_polynomial_degree_bound centralizes_rational_vector)
open finite_scale_index.fib_100.ContinuousAnalyticMaps_1 (tendsto_diagonal_of_uniform)
open finite_scale_index.holds_after_finite_extension.AnalyticContinuation_1 (eval_sum_elim_eq_algebra_map_mul)
variable {D : IsHypersurfacePresentation} {α β : transform_compatible D.n ℚ}

theorem is_unit_det_of_ordered_family_iso (h : D.OrderedFamilyIso D α) : IsUnit α.det := Ne.isUnit fun z =>
  (bounded_relation_complexity_of_section_coordinate h).1.1.ne_zero (((Rat.castHom ℝ).map_det _).symm.trans (by rw [z, map_zero]))
theorem ordered_family_iso_of_lift (u : IsUnit α.det) (h : L.SurjectiveParabolicLieEndomorphism D.L α) (m : ∀ y ∈ D.X, aeval_preserves_congruence D α y ∈ D.X) : D.OrderedFamilyIso D α :=
  ⟨(rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 u)).trans (Fintype.card_fin _), rfl, h, m⟩
theorem exists_monomial_phase_transform (h : D.OrderedFamilyIso D α) (y : complex_coordinate_condition D.n ℝ) : aeval_preserves_congruence D α⁻¹ (aeval_preserves_congruence D α y) = y := by
  rw [← paired_matrix_action_mul, nonsing_inv_mul _ (is_unit_det_of_ordered_family_iso h)]
  exact (congrArg (· *ᵥ y) L.trace_ratio_one).trans (one_mulVec y)
theorem ordered_family_iso_mul_1 (h : D.OrderedFamilyIso D α) (h' : D.OrderedFamilyIso D β) : D.OrderedFamilyIso D (α * β) :=
  ordered_family_iso_of_lift (by rw [det_mul]; exact (is_unit_det_of_ordered_family_iso h).mul (is_unit_det_of_ordered_family_iso h')) (L.SurjectiveParabolicLieEndomorphism.mul h.2.2.1 h'.2.2.1) fun y m => by
    rw [paired_matrix_action_mul]; exact ordered_iso_apply_mem h (ordered_iso_apply_mem h' m)
theorem ordered_family_iso_inv (h : D.OrderedFamilyIso D α) : D.OrderedFamilyIso D α⁻¹ :=
  ordered_family_iso_of_lift (isUnit_nonsing_inv_det _ (is_unit_det_of_ordered_family_iso h)) (L.SurjectiveParabolicLieEndomorphism.exi_104 h.2.2.1 (mul_nonsing_inv _ (is_unit_det_of_ordered_family_iso h))) fun y m => by
    obtain ⟨z, a, rfl⟩ := (L.bijective_mul_vec_and_image_cover h).2 m
    exact Set.mem_of_eq_of_mem (exists_monomial_phase_transform h z) a
theorem fix_of_centralizes_domain (C : D.LevelIndexedCoordinateFamily) {δ : matrix_transformation_group D.n} (d : δ ∈ D.norm_kronecker_eq_mul 3) {a : complex_coordinate_condition D.n ℚ} (h : ∀ x ∈ D.X, centralizes_rational_vector D x a) : inv_height_bound_iff_mul_mem δ *ᵥ a = a := by
  obtain ⟨n, A, -, n0, e, -⟩ := fib_100.exists_common_denominator_pair a a
  have k : δ.1 *ᵥ A = A := funext fun i => sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    (((C.wf _ _ _ _ ((fib_100.graded_matrix_ring C).one' exists_bounded_polynomial_coefficients d)).2.2.2.2 (((δ.1 *ᵥ A - A) i).natAbs + 1) (Nat.succ_pos _) A).2 (fun x m => by
      rw [e, show cartier_operator_of_perfect_field ((n : ℚ) • a) = (n : ℝ) • cartier_operator_of_perfect_field a from funext fun i => by simp [cartier_operator_of_perfect_field], mulVec_smul, h x m, smul_zero]) i)
    (Nat.lt_succ_self _))
  have := fib_100.int_mul_vec_cast_rat δ.1 A
  rw [k, e, mulVec_smul] at this
  exact ((fib_100.analytic_growth_of_local_bounds n0).1 this).symm
theorem eq_of_det_update_row_eq {n : ℕ} {J : transform_compatible n ℂ} (h : J.det ≠ 0) {u v : Fin n → ℂ}
    (e : ∀ p, (J.updateRow p u).det = (J.updateRow p v).det) : u = v := by
  have k := mulVec_cramer Jᵀ u
  rw [show cramer Jᵀ u = cramer Jᵀ v from funext fun p => by rw [cramer_transpose_apply, cramer_transpose_apply, e],
    mulVec_cramer, det_transpose] at k
  exact (smul_right_injective _ h k).symm

theorem minpoly_separable_of_commute (cn : smooth_continuity_condition_2) (wn : fib_100.analytic_mv_polynomial_condition) (sp : fib_100.tagged_matrix_inverse_separation_condition) : integer_polynomial_root_and_separation_bounds := by
  intro D C c k w q α β ⟨⟨a, _⟩, _, a'⟩ ⟨⟨b, _⟩, _, b'⟩ x m e
  have B := (C.base 3 three_pos dvd_rfl).1
  have W := wn D 3 _ _ _ three_pos dvd_rfl B c
  have ho : ∀ i, D.DifferentiablePointGerm (exists_rational_intertwiner_of_weight_vanishing C i) := fun i => (B.integral_of_derivation_valuation_bounds i).1
  obtain ⟨I, hI⟩ := (W x m).2
  have up : ∀ p f, exists_auxiliary_polynomial_degree_bound c (Function.update (exists_rational_intertwiner_of_weight_vanishing C ∘ I) p f) x =
      ((of fun i => tendsto_diagonal_of_uniform c (exists_rational_intertwiner_of_weight_vanishing C (I i)) x).updateRow p (tendsto_diagonal_of_uniform c f x)).det := fun p f =>
    congrArg det (funext fun i => Function.apply_update (fun _ f => tendsto_diagonal_of_uniform c f x) (exists_rational_intertwiner_of_weight_vanishing C ∘ I) p f i)
  have derivation_coordinate_eq_sum : ∀ i, tendsto_diagonal_of_uniform c (weight_submonoid.sq_le_sum_norm_pow_sq α k (exists_rational_intertwiner_of_weight_vanishing C i)) x = tendsto_diagonal_of_uniform c (weight_submonoid.sq_le_sum_norm_pow_sq β k (exists_rational_intertwiner_of_weight_vanishing C i)) x := fun i => eq_of_det_update_row_eq hI fun p =>
    (up p _).symm.trans ((mul_right_cancel₀ (pow_ne_zero _ hI) (e (I, p, i))).trans (up p _))
  obtain ⟨δ, d, hδ⟩ := (B.sep _ (ordered_iso_apply_mem a m) _ (ordered_iso_apply_mem b m)).1 ⟨D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses β) x ^ k / D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses α) x ^ k,
    div_ne_zero (pow_ne_zero _ (automorphy_factor_ne_zero_of_iso cn b m)) (pow_ne_zero _ (automorphy_factor_ne_zero_of_iso cn a m)), funext fun i =>
      ((eq_div_iff (pow_ne_zero _ (automorphy_factor_ne_zero_of_iso cn b m))).1 (congrFun (derivation_coordinate_eq_sum i) 0)).symm.trans (by
        change C.θ 3 (aeval_preserves_congruence D α x) i / _ * _ = _ / _ * C.θ 3 (aeval_preserves_congruence D α x) i
        ring)⟩
  have h_loc_19556 : ∀ y, aeval_preserves_congruence D (inv_height_bound_iff_mul_mem δ) y = arithmeticAction_1 δ y := congrFun (local_approximation_bound.action_matrix_mul_vec δ)
  obtain ⟨s, S, hs, variable_degree_and_coeff_le⟩ : ∃ s, D.OrderedFamilyIso D s ∧ β * s = inv_height_bound_iff_mul_mem δ * α ∧ aeval_preserves_congruence D s x = x :=
    ⟨_, ordered_family_iso_mul_1 (ordered_family_iso_inv b) (ordered_family_iso_mul_1 ((canonical_heights D 3).2 δ (((canonical_heights D 3).1 δ).1 d).1) a),
      mul_nonsing_inv_cancel_left _ _ (is_unit_det_of_ordered_family_iso b), by rw [paired_matrix_action_mul, paired_matrix_action_mul, h_loc_19556, ← hδ, exists_monomial_phase_transform b]⟩
  refine ⟨δ, d, (mul_one β).symm.trans ((congrArg (β * ·) ?_).trans hs)⟩
  obtain ⟨T, -, t1, t2⟩ := exists_germ_transform_matrix c lie_norm_bound lie_matrix_norm_bound (bounded_relation_complexity_of_section_coordinate S) m
  obtain ⟨r, t2⟩ := t2 _ (reciprocal_automorphy_factor_formula cn S k)
  rw [show exists_positive_trace_ratio s *ᵥ x = x from variable_degree_and_coeff_le] at t1 t2
  have deriv_eq_sub_base_value : ∀ i, tendsto_diagonal_of_uniform c (weight_submonoid.sq_le_sum_norm_pow_sq β k (exists_rational_intertwiner_of_weight_vanishing C i)) x = tendsto_diagonal_of_uniform c (weight_submonoid.sq_le_sum_norm_pow_sq β k (exists_rational_intertwiner_of_weight_vanishing C i)) x ᵥ* eval_sum_elim_eq_algebra_map_mul _ r _ := fun i =>
    (derivation_coordinate_eq_sum i).symm.trans ((diagonal_limit_congr c (fun y n => by
      have e1 := family_action_mul cn (α := inv_height_bound_iff_mul_mem δ) (k := k) (f := exists_rational_intertwiner_of_weight_vanishing C i) a n
      rw [← hs, family_action_mul cn S n, quartic_height_invariant] at e1
      refine Eq.trans ?_ (e1.symm.trans ((div_eq_mul_one_div _ _).trans (mul_comm _ _)))
      exact congrArg (· / _) (automorphic_evaluation_eq cn (coordinate_decomposition w i) d (ordered_iso_apply_mem a n)).symm) m).trans (t2 _ (differentiable_germ_div_pow
        (affine_pullback_mem_mul_vec c lie_norm_bound lie_matrix_norm_bound (bounded_relation_complexity_of_section_coordinate b) (B.integral_of_derivation_valuation_bounds i)).1 (automorphy_factor_mem cn _).1 (fun y n => automorphy_factor_ne_zero_of_iso cn b n) k)))
  obtain ⟨J, blo_104⟩ := (W _ (ordered_iso_apply_mem b m)).2
  have n0 : (of fun i => tendsto_diagonal_of_uniform c (weight_submonoid.sq_le_sum_norm_pow_sq β k (exists_rational_intertwiner_of_weight_vanishing C (J i))) x).det ≠ 0 :=
    (auxiliary_polynomial_norm_bound c lie_norm_bound lie_matrix_norm_bound cn b m fun i => ho (J i)).trans_ne (div_ne_zero blo_104 (pow_ne_zero _ (automorphy_factor_ne_zero_of_iso cn b m)))
  have o := ((isUnit_iff_isUnit_det _).2 n0.isUnit).mul_left_cancel ((mul_one _).trans (funext fun i => deriv_eq_sub_base_value (J i) :
    (of fun i => tendsto_diagonal_of_uniform c (weight_submonoid.sq_le_sum_norm_pow_sq β k (exists_rational_intertwiner_of_weight_vanishing C (J i))) x) = (of fun i => tendsto_diagonal_of_uniform c (weight_submonoid.sq_le_sum_norm_pow_sq β k (exists_rational_intertwiner_of_weight_vanishing C (J i))) x) * eval_sum_elim_eq_algebra_map_mul _ r _))
  generalize 1 / D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses s) x ^ k = z at o
  obtain rfl : 1 = z := (one_apply_eq _).symm.trans (congrFun₂ o 0 0)
  obtain rfl : 1 = T := Matrix.ext fun i j => by simpa [eval_sum_elim_eq_algebra_map_mul, one_apply] using congrFun₂ o i.succ j.succ
  obtain ⟨G, -, g2⟩ := exists_fraction_of_adjoin_eq c lie_norm_bound lie_matrix_norm_bound m
  have p1 : D.pm x = (exists_positive_trace_ratio s).map ofReal * D.pm x := by
    rw [Matrix.mul_one] at t1
    exact g2.symm.trans ((congrArg (· * G) t1).trans (by rw [Matrix.mul_assoc, g2]))
  have p2 : exists_positive_trace_ratio s * ad D.L ℝ x = ad D.L ℝ x := Matrix.ext fun i j => by
    have com_124 : ∀ A B : transform_compatible D.n ℝ, A.map ofReal * B.map ofReal = (A * B).map ofReal := fun A B =>
      (Matrix.map_mul (f := ofRealHom)).symm
    rw [IsHypersurfacePresentation.pm, IsHypersurfacePresentation.complex_structure_intertwine, L.ad_complexification, pow_two, mul_smul_comm, mul_sub, mul_smul_comm, com_124, com_124, com_124] at p1
    have := congrArg im (congrFun₂ (smul_right_injective _ (inv_ne_zero two_ne_zero) p1) i j)
    generalize exists_positive_trace_ratio s * (ad D.L ℝ x * ad D.L ℝ x) = A₁, ad D.L ℝ x * ad D.L ℝ x = A₂, exists_positive_trace_ratio s * ad D.L ℝ x = A₃ at this
    simpa using this.symm
  obtain ⟨⟨U, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩, -⟩ := sp D
  have le : U ⊔ D.exists_common_valuation_denominator U ≤ LinearMap.eqLocus s.mulVecLin .id := sup_le ((triple_sub_one_mul_eq_zero x m).1.2 _
    (fun v (h : s *ᵥ v = v) v' (h' : s *ᵥ v' = v') => show s *ᵥ _ = _ from (L.SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion S.2.2.1 v v').trans (by rw [h, h']; rfl))
    fun y ⟨_, v, h⟩ => L.mem_real_span_of_rational_duals.2 fun φ => (L.linear_map_comp_rat_mul_vec φ s y).symm.trans (congrArg (φ ∘ ·) (by
      rw [← h]; exact (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ v) p2)))) fun v h =>
    mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (is_unit_det_of_ordered_family_iso b)) (show β *ᵥ s *ᵥ v = β *ᵥ v by
      rw [mulVec_mulVec, hs, ← mulVec_mulVec, a' v ((mem_subfield_of_algebraic_sequence v).1 h), b' v ((mem_subfield_of_algebraic_sequence v).1 h), fix_of_centralizes_domain C d ((mem_subfield_of_algebraic_sequence v).1 h)])
  rw [u1.sup_eq_top] at le
  exact ext_iff_mulVec.2 fun v => (one_mulVec v).trans (le Submodule.mem_top).symm

end finite_scale_index.weight_submonoid.Q
