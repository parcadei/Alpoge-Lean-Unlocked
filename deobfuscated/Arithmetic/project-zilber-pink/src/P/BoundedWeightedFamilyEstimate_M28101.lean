import P.ExistsBoundedCounterexampleCondition_M27722
import P.PrimeQuotientSubstitutionRelations_M82318
import P.ExistsAlgEquivOfFixedValues_M51786

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.valuation_matrix_subring.P
open Matrix Finset Complex Filter Topology finite_scale_index.L
open analytic_matrix_data (ScaledLaurentMonomialData analytic_at_point)
open analytic_matrix_data.Ab (analytic_iff_analytic_at_chart mem_eval_image_iff)
open holds_after_finite_extension.NaturalScalarFamilyCondition (pm_mul_vec_apply projection_mul_vec_formula mem_homogeneous_system_of_mem_domain)
open scoped ComplexOrder
variable {D : IsHypersurfacePresentation} {y : complex_coordinate_condition D.n ℝ} {x : complex_coordinate_condition D.n ℂ}

theorem star_ad_mul_vec_1 (Z a : complex_coordinate_condition D.n ℂ) : star (ad D.L ℂ Z *ᵥ a) = ad D.L ℂ (star Z) *ᵥ star a :=
  (map_matrix_mul_vec_1 (starRingEnd ℂ) _ a).trans (congrArg (· *ᵥ _) (map_matrix_ad _ Z))
theorem complex_structure_mul_vec_star (y : complex_coordinate_condition D.n ℝ) (a : complex_coordinate_condition D.n ℂ) : star (D.complex_structure_intertwine y *ᵥ a) = D.complex_structure_intertwine y *ᵥ star a := by rw [IsHypersurfacePresentation.complex_structure_intertwine, star_ad_mul_vec_1, analytic_on_complex_ball.P.star_real_lift]
theorem star_mul_vec_eq (y : complex_coordinate_condition D.n ℝ) (a : complex_coordinate_condition D.n ℂ) : star (D.exi_101 y *ᵥ a) = D.pm y *ᵥ star a := by
  simp only [projection_mul_vec_formula, pm_mul_vec_apply, star_neg, star_smul, star_add, complex_structure_mul_vec_star, star_inv₀, star_ofNat, RCLike.star_def, conj_I, map_inv₀, map_ofNat]
  module
theorem star_mul_vec_1 (Z a : complex_coordinate_condition D.n ℂ) : star (D.e2 Z *ᵥ a) = D.e2 (star Z) *ᵥ star a := by
  simp only [IsHypersurfacePresentation.e2, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, star_add, star_smul, star_ad_mul_vec_1, star_inv₀, star_ofNat]
theorem admissible_vector_star (h : is_admissible_complex_vector D x) : is_admissible_complex_vector D (star x) := fun y hy => by rw [← complex_structure_mul_vec_star, h y hy, star_zero]
theorem eq_zero_of_hermitian_self_eq_zero (h : is_admissible_complex_vector D x) (e : star x ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ x = 0) : x = 0 := by_contra fun z => by
  have := (constant_coeff_pos_of_quadratic D.mem.2).dotProduct_mulVec_pos z
  have q : ofRealHom.mapMatrix (D.exists_exponential_summability D.y₀) = -(scaled_mul_mem_filtration D.L ℂ * (1 + (D.complex_structure_intertwine D.y₀ ^ 2 + D.complex_structure_intertwine D.y₀ ^ 2))) := by
    rw [IsHypersurfacePresentation.exists_exponential_summability, two_smul, IsHypersurfacePresentation.complex_structure_intertwine, ad_complexification, complex_filtration_equals_real_image]
    simp only [map_neg, map_mul, map_add, map_one, map_pow]; rfl
  replace this := this.trans_eq (congrArg (star x ⬝ᵥ · *ᵥ x) q)
  simp [neg_mulVec, ← mulVec_mulVec, add_mulVec, sq, h _ analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients, e] at this

theorem frobenius_semilinear_generation : polynomial_relation_condition_16 := fun D x h => by
  obtain ⟨e, contract_wedge⟩ := analytic_matrix_data.MatrixNorms.ex D
  have k : ∀ x, (∀ y ∈ D.X, D.pm y *ᵥ x = 0) → is_admissible_complex_vector D x := fun x h y hy => by
    have := analytic_matrix_data.MatrixNorms.eval_eq_zero_of_mapped_theta_vanishing contract_wedge analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients (neg_ne_zero.2 I_ne_zero) analytic_matrix_data.MatrixNorms.ad_preserves_vector_locus (fun w m => m.self_of_nhdsWithin analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients) x
      (eventually_mem_nhdsWithin.mono fun z m => by
        have := h z m
        rw [pm_mul_vec_apply, smul_eq_zero_iff_right (by simp), sub_eq_zero] at this
        exact (congrArg (· + _) (neg_smul I _)).trans (neg_add_eq_zero.2 this))
    rw [IsHypersurfacePresentation.complex_structure_intertwine, ← analytic_matrix_data.MatrixNorms.map_mul_vec_fixed contract_wedge hy, ← ((analytic_matrix_data.MatrixNorms.real_matrix_estimate_1 D e contract_wedge).2.1 _).2, ← mulVec_mulVec, this, mulVec_zero]
  exact h.elim (k x) fun h => star_star x ▸ admissible_vector_star (k _ fun y hy => by rw [← star_mul_vec_eq, h y hy, star_zero])

theorem bounded_weighted_family_estimate (c : holds_after_finite_extension.HomogeneousConePresentation D) (h : y ∈ D.X) {f : analytic_matrix_data.differential_generation_condition D} (a : analytic_at_point D f y) : ContinuousWithinAt f D.X y :=
  (((analytic_iff_analytic_at_chart c h).1 a).continuousAt.comp_continuousWithinAt (c.ana_103.2 y h)).congr
    (fun x e => congrArg f (c.bij.2 x e).2.1.symm) (congrArg f (c.bij.2 y h).2.1.symm)
theorem vanishing_of_torsion_vanishing (polynomial_continuity_condition_holds_1 : F.polynomial_continuity_condition_4) {f : analytic_matrix_data.differential_generation_condition D} (h : ∀ᶠ x in 𝓝[D.X] y, ContinuousWithinAt f D.X x ∧ (D.complex_matrix_function_condition x → f x = 0)) :
    ∀ᶠ x in 𝓝[D.X] y, f x = 0 := ((eventually_eventually_nhdsWithin.2 h).and self_mem_nhdsWithin).mono fun x ⟨e, m⟩ => by
  have := mem_closure_iff_nhdsWithin_neBot.1 ((polynomial_continuity_condition_holds_1 D).2.2 ⊤ x ⟨m, fun _ _ _ _ => trivial, mem_derivation_residue_set_top⟩)
  have s : {x' ∈ D.analytic_sequence_of_auxiliary_hypotheses ⊤ x | D.complex_matrix_function_condition x'} ⊆ D.X := fun _ p => p.1.1
  exact tendsto_nhds_unique_of_eventuallyEq ((e.self_of_nhdsWithin m).1.mono s) tendsto_const_nhds
    (((e.filter_mono (nhdsWithin_mono _ s)).and self_mem_nhdsWithin).mono fun z p => p.1.2 p.2.2)

theorem weighted_projection_expansion (ch : N.analytic_matrix_condition_17) (weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13) (polynomial_continuity_condition_holds_1 : F.polynomial_continuity_condition_4) (chart_linear_comp_eq_transition : field_valuation_hypothesis) : eq_zero_of_eventually_vec_mul_eq_zero := fun D K μ r k y hy o h => by
  have e1 : ∀ᶠ x in 𝓝[D.X] y, x ∈ D.X ∧ ∀ k, r k ∈ μ.O x :=
    .and self_mem_nhdsWithin (eventually_all.2 fun k => ((μ.hom y hy).2.2.2 _ (o k)).2.2.1)
  have cp : Continuous D.pm := (((analytic_on_complex_ball.P.analytic_adjoint_family.comp analytic_on_complex_ball.P.block_coordinates_eq_real).const_smul I).sub ((analytic_on_complex_ball.P.analytic_adjoint_family.comp analytic_on_complex_ball.P.block_coordinates_eq_real).pow 2)).const_smul (2 : ℂ)⁻¹
  have e2 := eventually_all.2 fun j => vanishing_of_torsion_vanishing polynomial_continuity_condition_holds_1 (f := fun x => ((μ.val x ∘ r) ᵥ* D.pm x) j) ((e1.and h).mono fun x p =>
    ⟨tendsto_finset_sum univ fun k _ => (bounded_weighted_family_estimate K.toHomogeneousConePresentation p.1.1 ((μ.hom x p.1.1).2.2.2 _ (p.1.2 k)).2.2.2.1).mul
      (cp.matrix_elem k j).continuousWithinAt, fun m => congrFun (p.2 m) j⟩)
  refine funext fun j => ((μ.hom y hy).2.2.2 _ (o j)).2.2.2.2.1 ((e1.and (eventually_eventually_nhdsWithin.2 e2)).mono
    fun x ⟨⟨m, o⟩, e⟩ => congrFun (?_ : μ.val x ∘ r = 0) j)
  have q : ∀ z, ∀ x' ∈ D.X, D.e2 (K.B.map star *ᵥ star (K.cd x')) *ᵥ star z = star (analytic_on_complex_ball.P.E D x' *ᵥ z) := fun z x' p => by
    rw [star_mul_vec_1, ← (K.bij.2 x' p).2.2]
    exact congrArg (D.e2 · *ᵥ _) (map_matrix_mul_vec_1 (starRingEnd ℂ) _ _).symm
  have z := fun z => chart_linear_comp_eq_transition _ _ (fun v => μ.val (K.pt v) ∘ r) (fun u => D.e2 (K.B.map star *ᵥ u) *ᵥ star (D.exi_101 D.y₀ *ᵥ z)) (K.cd x)
    (AnalyticAt.pi fun k => (analytic_iff_analytic_at_chart K.toHomogeneousConePresentation m).1 ((μ.hom x m).2.2.2 _ (o k)).2.2.2.1)
    (fun u => have a : holds_after_finite_extension.AnalyticDifferentiation_5.matrix_regular_at ℂ (fun u => ad D.L ℂ (K.B.map star *ᵥ u)) u := .ad D.L (holds_after_finite_extension.AnalyticDifferentiation_5.polynomial_expression_bound_map_of_monomials (K.B.map star).mulVecLin u)
      ((((holds_after_finite_extension.AnalyticDifferentiation_5.matrix_regular_at.const 1).add a).add (a.sq_le_sum_norm_pow_sq.smul (2 : ℂ)⁻¹)).aeval_preserves_congruence analyticAt_const).differentiableAt)
    ((((mem_eval_image_iff K.toHomogeneousConePresentation m).1 e).and (K.op.1.eventually_mem (K.bij.2 x m).1)).mono fun v p => by
      have := q (D.exi_101 D.y₀ *ᵥ z) _ (K.bij.1 v p.2).1
      rw [(K.bij.1 v p.2).2] at this
      beta_reduce
      rw [this, mulVec_mulVec, ← (analytic_on_complex_ball.P.annihilator_estimate_of_mem ch weighted_projectors_mul_inverse (K.bij.1 v p.2).1).a, ← mulVec_mulVec, star_mul_vec_eq, dotProduct_mulVec,
        funext p.1]
      exact zero_dotProduct _)
  simp only [(K.bij.2 x m).2.1] at z
  have k' : ∀ W, is_admissible_complex_vector D W → (μ.val x ∘ r) ⬝ᵥ W = 0 := fun W p => (IntegralMatrixHypotheses.pol_100 m (fun i => IntegralMatrixHypotheses.mul m ⟨o i, rfl⟩ (IntegralMatrixHypotheses.const m (W i)))
    univ).2.symm.trans ((congrArg _ (k W p)).trans (IntegralMatrixHypotheses.exists_bounded_local_ideal_expansion m).2)
  obtain ⟨W, hW⟩ := vecMul_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (analytic_on_complex_ball.P.det_is_unit_1 (D := D))) (μ.val x ∘ r)
  simp only [← hW, ← dotProduct_mulVec] at z k' ⊢
  have w : is_admissible_complex_vector D W := frobenius_semilinear_generation D W (.inr fun x' p => eq_zero_of_vecMul_eq_zero (killing_det_ne_zero D.mem) (dotProduct_eq_zero _ fun u => by
    have i := analytic_on_complex_ball.P.annihilator_estimate_of_mem ch weighted_projectors_mul_inverse p
    have := z ((analytic_on_complex_ball.P.E D x')⁻¹ *ᵥ D.exi_101 x' *ᵥ star u) (star (K.cd x'))
    rw [q _ _ p, mulVec_mulVec (star u), mulVec_mulVec, mulVec_mulVec, mul_assoc, i.b, mul_nonsing_inv_cancel_left _ _ i.u,
      star_mul_vec_eq, star_star, ← toBilin'_apply'] at this
    rw [← dotProduct_mulVec, ← toBilin'_apply']
    exact (holds_after_finite_extension.AnalyticContinuation_1.pairing_projection_adjoint x' W u).symm.trans this))
  rw [eq_zero_of_hermitian_self_eq_zero w ((scaled_pairing_comm _ _).trans (k' _ (admissible_vector_star w))), zero_vecMul]

end finite_scale_index.valuation_matrix_subring.P
