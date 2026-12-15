import P.ExistsLocalAnalyticTest_M73067
import P.MemOfCoordinateExtension_M41291
import P.PrimeQuotientSubstitutionRelations_M82318
import P.ExistsUniformResidueBound_M58449
import P.FieldRangeLeOfRatiosGenerate_M72342
import P.AdditionFormulaDerivatives_M27141
import P.MemOfCoordinateExtension_M83225

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace finite_scale_index.indexed_polynomial_row.AlgebraicFunctions
open Matrix Complex Filter Topology finite_scale_index.L
variable {D : IsHypersurfacePresentation} {x y : complex_coordinate_condition D.n ℝ} {g : transform_compatible D.n ℝ}

theorem pm_mul_vec_apply (h : SurjectiveParabolicLieEndomorphism D.L g) (y : complex_coordinate_condition D.n ℝ) : D.pm (g *ᵥ y) * g.map ofReal = g.map ofReal * D.pm y := by
  refine N.AnalyticDerivatives.map_mod_intertwine ?_
  rw [N.AnalyticDerivatives.ad_of_real, N.AnalyticDerivatives.ad_of_real]
  exact (Matrix.map_mul (f := ofRealHom)).symm.trans ((congrArg (·.map ofReal) (h y).symm).trans (Matrix.map_mul (f := ofRealHom)))
theorem coordinates_equivariant_of_fixed_point (ch : N.analytic_matrix_condition_17) (h : analytic_on_complex_ball.differential_height_family_condition D g) (hx : x ∈ D.X) (e : g *ᵥ x = x) (hy : y ∈ D.X) :
    D.co x (g *ᵥ y) = g.map ofReal *ᵥ D.co x y := by
  have a := pm_mul_vec_apply h.1.2 x
  have b := pm_mul_vec_apply h.1.2 y
  have c := complexify_mul_vec_1 g x
  rw [e] at a c
  have d := (((ch D).1 x hx).2 y hy).2.2.1.isUnit
  have d' := (((ch D).1 x hx).2 _ (h.2 y hy)).2.2.1.isUnit
  have k : (D.pm (g *ᵥ y) * D.pm x + (1 - D.pm (g *ᵥ y)) * (1 - D.pm x)) * g.map ofReal =
      g.map ofReal * (D.pm y * D.pm x + (1 - D.pm y) * (1 - D.pm x)) := by
    linear_combination (norm := noncomm_ring) 2 * D.pm (g *ᵥ y) * a + 2 * b * D.pm x - a - b
  rw [IsHypersurfacePresentation.co, IsHypersurfacePresentation.co, mulVec_smul]
  conv_lhs => rw [c, mulVec_mulVec _ (D.pm _), b, ← mul_nonsing_inv_cancel_right _ (g.map ofReal) d, ← k]
  simp only [mulVec_mulVec, mul_assoc, nonsing_inv_mul_cancel_left _ _ d']
theorem exists_finite_valuation_neighborhood {e : ℕ} {κ : Type} [Fintype κ] {F : (Fin e → ℂ) → κ → ℂ} (a : AnalyticAt ℂ F 0)
    (i : Function.Injective (fderiv ℂ F 0)) (L : (Fin e → ℂ) →L[ℂ] Fin e → ℂ) (l : ∀ w, L w = w → w = 0) :
    ∃ I : Fin e → κ, 𝓝 0 ≤ (𝓝 0).map fun w j => F w (I j) - F (L w) (I j) := by
  classical
  have d := a.hasStrictFDerivAt.sub (HasStrictFDerivAt.comp (g' := fderiv ℂ F 0) (f := L) 0
    (by rw [map_zero]; exact a.hasStrictFDerivAt) L.hasStrictFDerivAt)
  obtain ⟨I, h⟩ := is_admissible_matrix.holds_for_admissible_forms.exists_separating_subfamily (fun k => ((ContinuousLinearMap.proj k).comp
    (fderiv ℂ F 0 - (fderiv ℂ F 0).comp L) : (Fin e → ℂ) →L[ℂ] ℂ).toLinearMap) fun z t =>
      l z (i (sub_eq_zero.1 (funext t))).symm
  have := (hasStrictFDerivAt_pi.2 fun j => hasStrictFDerivAt_pi'.1 d (I j)).map_nhds_eq_of_surj (LinearMap.range_eq_top.2
    (LinearMap.surjective_of_injective ((injective_iff_map_eq_zero _).2 fun z t => h z (congrFun t))))
  simp only [Pi.sub_apply, Function.comp_apply, map_zero, sub_self] at this
  exact ⟨I, this.ge⟩

theorem exists_polynomial_split_frame (ch : N.analytic_matrix_condition_17) (weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13) (permuted_coordinate_valuation_gap : N.theta_locus_cardinality_criterion) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (c2 : analytic_matrix_data.monic_division_continuity_condition) (dyadic_quadratic_valuation_bound : holds_after_finite_extension.uniform_valuative_condition) : polynomial_valuation_condition_13 := by
  intro D M κ _ θ 𝒯 _ _ B V x δ i₀ o iso fx mp hd n
  have hx := o.1
  have bounded_relation_complexity_of_section_coordinate := analytic_matrix_data.ProjectiveCoordinates.mapped_relation_iff_coeff_eq_zero.1 iso
  obtain ⟨K⟩ := c2 D
  obtain ⟨J⟩ := c2 (analytic_on_complex_ball.P.norm_leading_coeff_mul_le hx)
  obtain ⟨-, -, -, -, -, tez_100, twm_100, -⟩ := count_le_succ_height_mul_pi D V x o
  have derivation_coordinate_eq_sum : ∀ v ∈ J.Ω, J.pt v ∈ D.X ∧ D.co x (J.pt v) = J.B *ᵥ v := fun v m => ⟨analytic_on_complex_ball.P.rebase_carrier hx ▸ (J.bij.1 v m).1, J.toHomogeneousConePresentation.co m⟩
  have deriv_eq_sub_base_value : ∀ y ∈ D.X, J.A *ᵥ D.co x y ∈ J.Ω ∧ J.pt (J.A *ᵥ D.co x y) = y := fun y m => by
    obtain ⟨a, b, c⟩ := J.bij.2 y ((analytic_on_complex_ball.P.rebase_carrier hx).symm ▸ m)
    rw [show D.co x y = _ from c.symm, mulVec_mulVec, J.norm_bound_operator_action.1, one_mulVec]
    exact ⟨a, b⟩
  obtain ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := deriv_eq_sub_base_value x hx
  rw [show D.co x x = 0 by rw [IsHypersurfacePresentation.co, show D.pm x *ᵥ block_mem_lie_algebra_iff x = 0 from N.AnalyticDerivatives.transformed_matrix_kills_kernel (ad_mul_vec_self_1 _), mulVec_zero, smul_zero],
    mulVec_zero] at map_zeta_ratio_inv_action determinant_product_equations_of_fintype
  have sl : ∀ ξ ∈ D.slice V x, D.pm x *ᵥ ξ = ξ := by
    rintro _ ⟨-, ξ, rfl⟩
    rw [mulVecLin_apply, mulVec_mulVec, projection_idempotent_1 (mem_homogeneous_system_1 hx)]
  have normalized_coordinate_ratio : ∀ (α : transform_compatible D.n ℚ) (φ : ℂ →ₗ[ℚ] ℚ) ξ, φ ∘ ((exists_positive_trace_ratio α).map ofReal *ᵥ ξ) = α *ᵥ (φ ∘ ξ) := fun α φ ξ =>
    funext fun i => by simp [exists_positive_trace_ratio, mulVec, dotProduct, ← Rat.smul_def]
  have st : ∀ ξ ∈ D.slice V x, ((exists_positive_trace_ratio δ).map ofReal).mulVecLin ξ ∈ D.slice V x := fun ξ m =>
    ⟨mem_cell_iff_scaled_bounds.2 fun φ => (normalized_coordinate_ratio δ φ ξ).symm ▸ mp.le ⟨_, mem_cell_iff_scaled_bounds.1 m.1 φ, rfl⟩, ((exists_positive_trace_ratio δ).map ofReal).mulVecLin ξ, by
      have := pm_mul_vec_apply bounded_relation_complexity_of_section_coordinate.1.2 x
      rw [show exists_positive_trace_ratio δ *ᵥ x = x from fx] at this
      rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, this, ← mulVec_mulVec, sl ξ m]⟩
  let b := (Module.finBasisOfFinrankEq ℂ _ twm_100).equivFun
  obtain ⟨T, hT⟩ : ∃ T : (Fin (D.dyadic_quadratic_valuation_bound V x) → ℂ) →L[ℂ] complex_coordinate_condition D.n ℂ, ∀ w, T w = b.symm w :=
    ⟨LinearMap.toContinuousLinearMap ((D.slice V x).subtype ∘ₗ b.symm.toLinearMap), fun _ => rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : (Fin (D.dyadic_quadratic_valuation_bound V x) → ℂ) →L[ℂ] Fin (D.dyadic_quadratic_valuation_bound V x) → ℂ, ∀ w, T (L w) = (exists_positive_trace_ratio δ).map ofReal *ᵥ T w :=
    ⟨LinearMap.toContinuousLinearMap (b.toLinearMap ∘ₗ LinearMap.restrict _ st ∘ₗ b.symm.toLinearMap), fun w => by
      rw [hT, hT]; exact congrArg Subtype.val (b.symm_apply_apply _)⟩
  have t1 : ∀ w, T w ∈ D.slice V x := fun w => hT w ▸ (b.symm w).2
  have t2 : Function.Injective T := fun w w' e => b.symm.injective (Subtype.ext (by rwa [hT, hT] at e))
  let A := (LinearMap.toContinuousLinearMap J.A.mulVecLin).comp T
  have a0 : ∀ᶠ w in 𝓝 0, J.pt (A w) ∈ D.X ∧ D.co x (J.pt (A w)) = T w := (A.continuous.continuousAt.eventually
    (J.op.1.mem_nhds ((map_zero A).symm ▸ map_zeta_ratio_inv_action))).mono fun w m => (derivation_coordinate_eq_sum _ m).imp_right fun e => e.trans
      ((mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ T w) J.norm_bound_operator_action.2).trans (sl _ (t1 w))))
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := K.bij.2 x hx
  obtain ⟨τ, a1, a2, a3⟩ : ∃ τ : (Fin (D.dyadic_quadratic_valuation_bound V x) → ℂ) → Fin K.N → ℂ, AnalyticAt ℂ τ 0 ∧ τ 0 = K.cd x ∧
      ∀ᶠ w in 𝓝 0, K.pt (τ w) = J.pt (A w) := by
    have e : ∀ y ∈ D.X, K.A *ᵥ D.co D.y₀ y = K.cd y := fun y m => by
      rw [← (K.bij.2 y m).2.2, mulVec_mulVec, K.norm_bound_operator_action.1, one_mulVec]
    exact ⟨fun w => K.A *ᵥ D.co D.y₀ (J.pt (A w)), ((LinearMap.toContinuousLinearMap K.A.mulVecLin).analyticAt _).comp
      ((GroupActions.analytic_at_matrix_transform ch weighted_projectors_mul_inverse permuted_coordinate_valuation_gap J.toHomogeneousConePresentation ((analytic_on_complex_ball.P.rebase_carrier hx).symm ▸ analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients) map_zeta_ratio_inv_action).comp_of_eq (A.analyticAt 0) (map_zero A)),
      by simp only [map_zero, determinant_product_equations_of_fintype, e x hx], a0.mono fun w m => by simp only [e _ m.1, (K.bij.2 _ m.1).2.1]⟩
  have cp : ∀ {ι : Type} [Fintype ι] (R : (Fin K.N → ℂ) → ι → ℂ), AnalyticAt ℂ R (K.cd x) →
      fderiv ℂ (R ∘ τ) 0 = (fderiv ℂ R (K.cd x)).comp (fderiv ℂ τ 0) := fun R a =>
    a2 ▸ fderiv_comp 0 (a2.symm ▸ a.differentiableAt) a1.differentiableAt
  have ist_101 : Function.Injective (fderiv ℂ τ 0) := fun u v e => t2 (by
    rw [← T.fderiv (x := 0), ← EventuallyEq.fderiv_eq (f₁ := (fun v => D.co x (K.pt v)) ∘ τ) ((a0.and a3).mono fun w m =>
      (congrArg _ m.2).trans m.1.2), cp _ (GroupActions.analytic_at_matrix_transform ch weighted_projectors_mul_inverse permuted_coordinate_valuation_gap K.toHomogeneousConePresentation hx shifted_commutator_sandwich_eq_zero)]
    exact congrArg (fderiv ℂ _ (K.cd x)) e)
  obtain ⟨-, -, -, -, integral_of_derivation_valuation_bounds⟩ := dyadic_quadratic_valuation_bound D K.toHomogeneousConePresentation
  have ana_103 := fun k => (integral_of_derivation_valuation_bounds _).1 (B.integral_of_derivation_valuation_bounds k).1
  have ar : ∀ k, AnalyticAt ℂ (fun v => SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ i₀ (K.pt v) k) (K.cd x) := fun k =>
    (ana_103 k _ shifted_commutator_sandwich_eq_zero).div (ana_103 i₀ _ shifted_commutator_sandwich_eq_zero) (mul_106.symm ▸ n)
  obtain ⟨f, ite_101⟩ := holds_after_finite_extension.exists_chart_for_parameter_fiber B ana_103 shifted_commutator_sandwich_eq_zero (mul_106.symm ▸ n)
  have h_loc_9566 := analyticAt_pi_iff.2 fun p => ar (f p)
  obtain ⟨I, h⟩ := exists_finite_valuation_neighborhood (h_loc_9566.comp_of_eq a1 a2) (by rw [cp _ h_loc_9566]; exact ite_101.comp ist_101) L fun w e => t2 (by
    have s : T w ∈ exists_uniform_bound_of_small_sq_integral (V ⊓ LinearMap.ker (δ - 1).mulVecLin) := mem_cell_iff_scaled_bounds.2 fun φ => ⟨mem_cell_iff_scaled_bounds.1 (t1 w).1 φ, by
      rw [SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, ← normalized_coordinate_ratio, ← hL, e, one_mulVec, sub_self]⟩
    rw [map_zero, ← sl _ (t1 w)]
    refine N.AnalyticDerivatives.transformed_matrix_kills_kernel ((Submodule.span_le (p := LinearMap.ker (D.complex_structure_intertwine x).mulVecLin)).2 (Set.image_subset_iff.2 fun a m => ?_) s)
    exact (complex_structure_intertwines_adjoint x _).trans ((congrArg block_mem_lie_algebra_iff (hd a m.1 (sub_eq_zero.1 (by
      simpa only [mulVecLin_apply, sub_mulVec, one_mulVec] using LinearMap.mem_ker.1 m.2)))).trans (funext fun _ => rfl)))
  have exists_ring_maps_with_nilpotent_images : Tendsto (fun w => J.pt (A w)) (𝓝 0) (𝓝[D.analytic_sequence_of_auxiliary_hypotheses V x] x) := tendsto_nhdsWithin_iff.2 ⟨by
    simpa only [map_zero, determinant_product_equations_of_fintype, Function.comp_def] using (((J.ana_103.1 _ map_zeta_ratio_inv_action).continuousAt.comp_of_eq A.continuous.continuousAt
      (map_zero A))).tendsto, a0.mono fun w m => (tez_100 _ m.1).2 (m.2.symm ▸ t1 w)⟩
  refine ⟨f ∘ I, h.trans ((map_congr ?_).trans_le (map_mono exists_ring_maps_with_nilpotent_images))⟩
  filter_upwards [a0, a3, (L.continuous.tendsto' 0 0 (map_zero L)).eventually a3] with w m e e'
  have := (deriv_eq_sub_base_value _ (bounded_relation_complexity_of_section_coordinate.2 _ m.1)).2
  rw [coordinates_equivariant_of_fixed_point ch bounded_relation_complexity_of_section_coordinate hx fx m.1, m.2, ← hL] at this
  simp only [Function.comp_def, e, e'.trans this]
  rfl

end finite_scale_index.indexed_polynomial_row.AlgebraicFunctions
