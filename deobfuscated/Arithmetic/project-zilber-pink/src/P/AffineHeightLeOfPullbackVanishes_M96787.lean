import P.MapExpSubOfIntertwines_M53171

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.fib_100.MatrixNorm_1
open Matrix finite_scale_index.L
open NormedSpace (exp)
variable {n : ℕ} {Q T : transform_compatible n ℝ} {L : IntegralLieBracket n} {y b : complex_coordinate_condition n ℝ}
theorem exists_pos_mul_vec_norm_bound (A : transform_compatible n ℝ) : ∃ K, 0 < K ∧ ∀ x, ‖A *ᵥ x‖ ≤ K * ‖x‖ := A.mulVecLin.toContinuousLinearMap.bound
theorem norm_sq_le_pos_def_form (h : Q.PosDef) : ∃ R, 0 < R ∧ ∀ v, ‖v‖ ^ 2 ≤ R * (v ⬝ᵥ Q *ᵥ v) := by
  obtain ⟨R, local_pair_relation, hR⟩ := (exists_finite_valuation_cover_2 h 1 (S := {x | x ⬝ᵥ Q *ᵥ x ≤ 1}) (isClosed_le (by fun_prop) continuous_const)
    fun _ => id).isBounded.exists_pos_norm_le
  refine ⟨R ^ 2, by positivity, fun v => ?_⟩
  rcases eq_or_ne v 0 with rfl | d
  · simp
  have p : 0 < v ⬝ᵥ Q *ᵥ v := h.dotProduct_mulVec_pos d
  have s := Real.sqrt_pos.2 p
  have := hR ((√(v ⬝ᵥ Q *ᵥ v))⁻¹ • v) (by
    rw [Set.mem_setOf_eq, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, ← mul_inv, Real.mul_self_sqrt p.le,
      smul_eq_mul, inv_mul_cancel₀ p.ne'])
  rw [norm_smul, norm_inv, Real.norm_of_nonneg s.le, inv_mul_le_iff₀ s] at this
  have := pow_le_pow_left₀ (norm_nonneg v) this 2
  rwa [mul_pow, Real.sq_sqrt p.le, mul_comm] at this
theorem quadratic_form_apply_eq_square_action (c : AuxiliaryHypotheses Q T) (f : ℝ → ℝ) (y : complex_coordinate_condition n ℝ) : (c.F f *ᵥ y) ⬝ᵥ Q *ᵥ c.F f *ᵥ y = y ⬝ᵥ Q *ᵥ c.F (f * f) *ᵥ y := by
  rw [map_mul, mulVec_mulVec y Q (_ * _), ← mul_assoc, ← c.sym, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec y,
    vecMul_transpose]
theorem weighted_quadratic_form_le (c : AuxiliaryHypotheses Q T) {f g : ℝ → ℝ} {r s : ℝ} (h : ∀ a ∈ c.s, r * f a < s * g a) (y : complex_coordinate_condition n ℝ) :
    r * y ⬝ᵥ Q *ᵥ c.F f *ᵥ y ≤ s * y ⬝ᵥ Q *ᵥ c.F g *ᵥ y := by
  have : 0 ≤ y ⬝ᵥ _ := (c.pos (s • g - r • f) fun a m => sub_pos.2 (h a m)).posSemidef.dotProduct_mulVec_nonneg y
  rwa [← mulVec_mulVec, map_sub, map_smul, map_smul, sub_mulVec, smul_mulVec, smul_mulVec, mulVec_sub, mulVec_smul, mulVec_smul,
    dotProduct_sub, dotProduct_smul, dotProduct_smul, sub_nonneg] at this
theorem uniform_lower_bound_of_ad_fixed (L : IntegralLieBracket n) (y : complex_coordinate_condition n ℝ) : ∃ ε, 0 < ε ∧ ∀ e, e ≠ 0 → ad L ℝ (siegel_lattice_integrality L y e) *ᵥ e = e → ε ≤ ‖e‖ := by
  have c : Continuous fun e => (1 - ad L ℝ (siegel_lattice_integrality L y e)).det := by unfold siegel_lattice_integrality; fun_prop
  obtain ⟨ε, e0, k⟩ := Metric.eventually_nhds_iff.1 ((c.continuousAt (x := 0)).eventually_ne (y := 0) (by simp [siegel_lattice_integrality, ad_zero_2]))
  exact ⟨ε, e0, fun e d s => not_lt.1 fun l => d (eq_zero_of_mulVec_eq_zero (k (by rwa [dist_zero_right])) (by
    rw [sub_mulVec, s, one_mulVec, sub_self]))⟩
theorem exists_norm_bound_of_neg_pairing (h : y ∈ homogeneous_system_of_integral_extension L) : ∃ C, 0 < C ∧ ∀ x ∈ prime_quotient_substitution_relations L y, ‖x‖ ≤ C * -(y ⬝ᵥ scaled_mul_mem_filtration L ℝ *ᵥ x) := by
  obtain ⟨R, local_pair_relation, hR⟩ := norm_sq_le_pos_def_form (fiber_matrix_pos_def h)
  obtain ⟨ε, e0, he⟩ := uniform_lower_bound_of_ad_fixed L y
  obtain ⟨δ, d0, d1, d2⟩ : ∃ δ, 0 < δ ∧ δ ≤ ε ∧ (y ≠ 0 → δ ≤ ‖y‖) := by
    rcases eq_or_ne y 0 with d | d
    exacts [⟨ε, e0, le_rfl, fun k => (k d).elim⟩, ⟨_, lt_min e0 (norm_pos_iff.2 d), min_le_left _ _, fun _ => min_le_right _ _⟩]
  refine ⟨2 * R / δ, by positivity, fun x m => ?_⟩
  rw [(map_mem_valuation_subring_iff h).1] at m
  obtain ⟨b, m, rfl⟩ := m
  obtain ⟨Y, p, e, -⟩ := exists_normalized_orbit_representative h m
  rcases eq_or_ne y 0 with d | d
  · rw [e, d]; simp
  obtain ⟨c⟩ := auxiliary_hypotheses_of_self_adjoint (fiber_matrix_pos_def h) (p.sym h)
  obtain ⟨t, t1, o, k⟩ := spec h p c
  obtain ⟨μ, m0, m1, dot_product_singleton_words⟩ : ∃ μ, 0 ≤ μ ∧ (∀ a : t, |a.1| ≤ μ) ∧ δ ≤ ‖c.E μ *ᵥ y‖ := by
    rcases t.eq_empty_or_nonempty with rfl | q
    · refine ⟨0, le_rfl, by simp, (d2 d).trans_eq (congrArg _ (c.spectral_projection_fixes_eigenvector ?_).symm)⟩
      rw [k.trans (Finset.sum_of_isEmpty _), ad_zero_2, zero_mulVec, zero_smul]
    · have := t1 _ (t.max'_mem q)
      exact ⟨_, this.1.le, fun a => (abs_of_pos (t1 _ a.2).1).trans_le (t.le_max' _ a.2),
        d1.trans (he _ this.2 (o.box_divisibility_of_separation ⟨_, t.max'_mem q⟩))⟩
  have w := Real.exp_pos μ
  have h2 := weighted_quadratic_form_le c (f := Real.exp * Real.exp) (g := Real.exp) (r := 1) (s := 2 * Real.exp μ) (fun a q => by
    obtain ⟨v, d, s⟩ := c.isolate_weight_component a q
    have := Real.exp_le_exp.2 (o.le h Subtype.val m0 m1 ((congrArg (ad L ℝ · *ᵥ v) k).symm.trans s) d)
    have := Real.exp_pos a
    rw [Pi.mul_apply]
    nlinarith) y
  obtain ⟨g, g1, g2⟩ : ∃ g : ℝ → ℝ, c.E μ = c.F g ∧ ∀ a, Real.exp μ * (g * g) a < 2 * Real.exp a := ⟨_, rfl, fun a => by
    have := Real.exp_pos a
    by_cases q : a = μ <;> simp [q] <;> linarith⟩
  have h4 := weighted_quadratic_form_le c (fun a _ => g2 a) y
  rw [← quadratic_form_apply_eq_square_action] at h2 h4
  have h1 := hR (c.F Real.exp *ᵥ y)
  have h3 := (pow_le_pow_left₀ d0.le dot_product_singleton_words 2).trans (hR _)
  have : -(y ⬝ᵥ scaled_mul_mem_filtration L ℝ *ᵥ c.F Real.exp *ᵥ y) = y ⬝ᵥ finite_type_of_open_fiber_point L y *ᵥ c.F Real.exp *ᵥ y := by
    generalize c.F Real.exp *ᵥ y = x
    rw [finite_type_of_open_fiber_point, ← transpose_intertwining_identity h, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, dotProduct_mulVec y (_)ᵀ, vecMul_transpose, affine_matrix_mul_vec_self]
  rw [e, (exp_ad_and_neg_eq c).1, this, div_mul_eq_mul_div, le_div_iff₀ d0]
  rw [← g1] at h4
  generalize y ⬝ᵥ finite_type_of_open_fiber_point L y *ᵥ c.F Real.exp *ᵥ y = P at h2 h4 ⊢
  have h5 : Real.exp μ * δ ^ 2 ≤ 2 * R * P := by
    linarith [mul_le_mul_of_nonneg_left h3 w.le, mul_le_mul_of_nonneg_left h4 local_pair_relation.le]
  have abv_100 : 0 ≤ 2 * R * P := le_trans (by positivity) h5
  have h7 : ‖c.F Real.exp *ᵥ y‖ ^ 2 ≤ 2 * R * P * Real.exp μ := by linarith [mul_le_mul_of_nonneg_left h2 local_pair_relation.le]
  refine (sq_le_sq₀ (by positivity) abv_100).1 ?_
  linarith [mul_le_mul_of_nonneg_left h5 abv_100, mul_le_mul_of_nonneg_right h7 (sq_nonneg δ)]
theorem exists_algebraic_specialization_unit : graded_fraction_polynomial_condition := fun D => by
  obtain ⟨C, C0, h⟩ := exists_norm_bound_of_neg_pairing D.mem
  obtain ⟨K, K0, k⟩ := exists_pos_mul_vec_norm_bound (scaled_mul_mem_filtration D.L ℝ)
  obtain ⟨N, hN⟩ : ∃ N, N = (D.n * K + 1) * C := ⟨_, rfl⟩
  refine ⟨fun i => round (N * D.y₀ i), fun x m => ?_⟩
  have := Finset.sum_le_card_nsmul Finset.univ (fun i => (round (N * D.y₀ i) - N * D.y₀ i) *
      (scaled_mul_mem_filtration D.L ℝ *ᵥ x) i) (K * ‖x‖) fun i _ => (le_abs_self _).trans (by
    rw [abs_mul, abs_sub_comm]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((abs_sub_round _).trans (by norm_num))).trans
      ((norm_le_pi_norm (scaled_mul_mem_filtration D.L ℝ *ᵥ x) i).trans (k x)))
  have h' := mul_le_mul_of_nonneg_left (h x m) (show 0 ≤ D.n * K + 1 by positivity)
  rw [← mul_assoc, ← hN] at h'
  simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, Finset.card_fin, nsmul_eq_mul] at this
  simp only [killing_pairing_ne_zero, dotProduct, cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Rat.cast_intCast] at h' ⊢
  linarith
theorem analytic_bound_of_height_hypotheses (h : y ∈ homogeneous_system_of_integral_extension L) (p : subset_polynomial L y b) {B : ℝ} (k : ∀ r : ℝ, ‖exp (ad L ℝ (r • b)) *ᵥ y‖ ≤ B) : b = 0 := by
  obtain ⟨c⟩ := auxiliary_hypotheses_of_self_adjoint (fiber_matrix_pos_def h) (p.sym h)
  obtain ⟨t, t1, -, e⟩ := spec h p c
  refine e.trans (Finset.sum_eq_zero fun a _ => False.elim ?_)
  obtain ⟨a0, d⟩ := t1 _ a.2
  obtain ⟨K, K0, hK⟩ := exists_pos_mul_vec_norm_bound (c.E a)
  obtain ⟨u, hu⟩ : ∃ u, u = K * B / ‖c.E a *ᵥ y‖ := ⟨_, rfl⟩
  have := (hK _).trans (mul_le_mul_of_nonneg_left (k (u / a)) K0.le)
  rw [ad_smul_of_comm_ring, show (u / a) • ad L ℝ b = c.F ((u / a) • id) by rw [map_smul, c.id], c.exp, mulVec_mulVec,
    show c.E a * c.F _ = c.F _ * c.E a from ((Commute.all _ _).map c.F).eq, ← mulVec_mulVec, c.cont_diff_at_complex_linear_apply (c.mul_vec_projection_eq_smul a y), norm_smul,
    ← le_div_iff₀ (norm_pos_iff.2 d), ← hu] at this
  simp only [Function.comp, Pi.smul_apply, id, smul_eq_mul, div_mul_cancel₀ _ a0.ne', Real.norm_eq_abs, Real.abs_exp] at this
  linarith [Real.add_one_le_exp u]
theorem affine_height_le_of_pullback_vanishes : adjoint_mem_and_neg_eigenvalue := by
  intro D t U y N v ht h pj
  have valuation_bound_polynomial_eval := real_pairing_zero_of_rat_pairing_zero (pj.2 t).2
  rw [show cartier_operator_of_perfect_field ((N : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t - prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (v *ᵥ t)) = (N : ℝ) • cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) - cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (v *ᵥ t)) from funext fun i => by simp [cartier_operator_of_perfect_field]] at valuation_bound_polynomial_eval
  simp only [sub_dotProduct, smul_dotProduct, sub_eq_zero, smul_eq_mul] at valuation_bound_polynomial_eval
  generalize cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) = T at ht valuation_bound_polynomial_eval
  obtain ⟨f, hf⟩ : ∃ f : complex_coordinate_condition D.n ℝ →L[ℝ] ℝ, ∀ x, T ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ x = f x :=
    ⟨(toBilin' (scaled_mul_mem_filtration D.L ℝ) T).toContinuousLinearMap, fun _ => (toBilin'_apply' _ _ _).symm⟩
  simp only [killing_pairing_ne_zero, hf] at ht valuation_bound_polynomial_eval
  have cl : IsClosed (D.analytic_sequence_of_auxiliary_hypotheses U y) := (map_mem_valuation_subring_iff D.mem).2.inter
    ((derivation_residue_set U).closed_of_finiteDimensional.preimage (continuous_sub_right y))
  have analytic_jet_coordinates : y ∈ Metric.closedBall 0 (-f y) ∩ D.analytic_sequence_of_auxiliary_hypotheses U y := ⟨mem_closedBall_zero_iff.2 (ht y h.1), h.1, by simp⟩
  obtain ⟨z, ⟨-, hz⟩, exi_136⟩ := ((isCompact_closedBall 0 (-f y)).inter_right cl).exists_isMaxOn ⟨y, analytic_jet_coordinates⟩ f.continuous.continuousOn
  have nz := lie_subspace_compatibility_transfer h hz
  replace exi_136 : ∀ x ∈ D.analytic_sequence_of_auxiliary_hypotheses U z, f x ≤ f z := fun x m => by
    by_cases b : ‖x‖ ≤ -f y
    · exact exi_136 ⟨mem_closedBall_zero_iff.2 b, m.1, by simpa using add_mem m.2 hz.2⟩
    · exact (neg_le_neg_iff.1 ((not_le.1 b).le.trans (ht x m.1))).trans (exi_136 analytic_jet_coordinates)
  refine ⟨z, hz, (pj.2 t).1, fun a ha e => ?_⟩
  have sU := rational_cast_mem_real_span (pj.2 t).1
  replace e := (real_ad_rat (L := D.L) _ _).trans ((congrArg cartier_operator_of_perfect_field e).trans (funext fun _ => Rat.cast_zero : cartier_operator_of_perfect_field 0 = 0))
  generalize cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (v *ᵥ t)) = s at valuation_bound_polynomial_eval sU e
  have bounded_complexity_polynomial_locus : ad D.L ℝ z *ᵥ s = 0 := pairing_radical_eq_zero nz _ (ad_mem_of_mem_derivation_residue nz.2.2 s sU) fun Y m => by
    obtain ⟨F, constraint_indicator_product, joint_observable_filtration⟩ := exists_strict_deriv_exp_action (matrix_to_derivation_polynomial D.L ℝ) 0 z
    have d1 : HasDerivAt (fun r : ℝ => r • Y) Y 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const Y
    have d2 := (f.hasFDerivAt.comp _ joint_observable_filtration.hasFDerivAt).comp_hasDerivAt_of_eq 0 d1 (zero_smul ℝ Y).symm
    have := IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun r => by
      simpa only [Function.comp, ← ad_eq_structure_matrix, zero_smul, ad_zero_2, zero_mulVec, add_zero, NormedSpace.exp_zero, one_mulVec] using
        exi_136 _ (exp_ad_mul_vec_mem_orbit nz ((derivation_residue_set U).smul_mem r m))) d2
    rw [ContinuousLinearMap.comp_apply, constraint_indicator_product, zero_mulVec, zero_add, ← ad_eq_structure_matrix] at this
    rw [ad_skew_adjoint, ad_mul_vec_eq_neg_swap, mulVec_neg, dotProduct_neg, neg_neg, ← valuation_bound_polynomial_eval _ (ad_mem_residue_set nz m), this, mul_zero]
  have bs : ad D.L ℝ (ad D.L ℝ z *ᵥ cartier_operator_of_perfect_field a) *ᵥ s = 0 := by
    rw [ad_mul_vec_eq_commutator, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, e, bounded_complexity_polynomial_locus, mulVec_zero, mulVec_zero, sub_zero]
  refine analytic_bound_of_height_hypotheses (mem_homogeneous_system_1 hz.1) (adjoint_mul_vec_condition (mem_homogeneous_system_1 hz.1) _) (B := -f z) fun r => ?_
  have m := exp_ad_mul_vec_mem_orbit nz ((derivation_residue_set U).smul_mem r (nz.2.2 a ha))
  have k : ∀ w, ad D.L ℝ (r • ad D.L ℝ z *ᵥ cartier_operator_of_perfect_field a) *ᵥ w ∈ LinearMap.ker (toBilin' (scaled_mul_mem_filtration D.L ℝ) s) := fun w =>
    (toBilin'_apply' _ _ _).trans (by rw [← neg_eq_zero, ← ad_skew_adjoint, ad_smul_of_comm_ring, smul_mulVec, bs, smul_zero, zero_dotProduct])
  have := (valuation_bound_polynomial_eval _ m.2).trans ((toBilin'_apply' _ _ _).symm.trans (exp_div_mem_ball (fun w _ => k w) (k z)))
  rw [mul_eq_zero, map_sub, sub_eq_zero] at this
  exact (ht _ m.1).trans_eq (congrArg _ (this.resolve_left (Nat.cast_ne_zero.2 pj.1.ne')))

end finite_scale_index.fib_100.MatrixNorm_1
