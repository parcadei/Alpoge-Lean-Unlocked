import P.PrimeQuotientSubstitutionRelations_M82318

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_matrix_data.Ab
open Matrix Complex Filter Topology finite_scale_index.analytic_on_complex_ball.P
open analytic_on_complex_ball (local_parameter)
open holds_after_finite_extension.NaturalScalarFamilyCondition (admissible_of_mem_level)
variable {D : IsHypersurfacePresentation} (K : ScaledLaurentMonomialData D) (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13) (complex_of_rooted_direction_system : theta_relations_field_condition) (jacobian_matrix_identity : analytic_continuity_condition_9) {k : ℕ} {f g f' : differential_generation_condition D} {y : complex_coordinate_condition D.n ℝ}
  {β γ : matrix_transformation_group D.n}

theorem analytic_immersion_of_injective_fderiv {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {Φ : E → F} {a : E} (h : AnalyticAt ℂ Φ a) (i : Function.Injective (fderiv ℂ Φ a)) :
    ∃ Ψ : F → E, ∀ᶠ x in 𝓝 a, Ψ (Φ x) = x := by
  obtain ⟨L, hL⟩ := (fderiv ℂ Φ a).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 i)
  have : HasStrictFDerivAt (L ∘ Φ) (ContinuousLinearEquiv.refl ℂ E : E →L[ℂ] E) a :=
    ((LinearMap.toContinuousLinearMap L).hasStrictFDerivAt.comp a h.hasStrictFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun v => LinearMap.congr_fun hL v)
  exact ⟨fun z => this.localInverse _ _ _ (L z), this.eventually_left_inverse⟩
theorem ext_of_coordinates_and_lambda {c d : RationalAndLocalMatrixData D} (h1 : c.σ = d.σ) (h2 : c.y = d.y) (h3 : c.y' = d.y') (h4 : c.h = d.h) (z : K.lam d ≠ 0)
    (h5 : K.lam c = K.lam d) : c = d := by
  obtain ⟨σ, y, y', h, s, o⟩ := c
  obtain ⟨σ₁, y₁, h_loc_5272, h₁, s₁, o₁⟩ := d
  dsimp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  obtain rfl : s = s₁ := mul_right_cancel₀ (right_ne_zero_of_mul z) h5
  rfl
theorem inverse_action_action (γ : matrix_transformation_group D.n) (y : complex_coordinate_condition D.n ℝ) : arithmeticAction_1 γ⁻¹ (arithmeticAction_1 γ y) = y := by rw [← matrix_mul_action_eq_comp_apply, inv_mul_cancel, one_matrix_action]

section
include cn
theorem translate_arithmetic_action (h : γ ∈ D.norm_kronecker_eq_mul 3) (hy : y ∈ D.X) : analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ k (analytic_on_complex_ball.height_estimate_of_quartic_duplication D β k f) y = analytic_on_complex_ball.height_estimate_of_quartic_duplication D (β * γ) k f y := by
  rw [analytic_on_complex_ball.height_estimate_of_quartic_duplication, analytic_on_complex_ball.height_estimate_of_quartic_duplication, analytic_on_complex_ball.height_estimate_of_quartic_duplication, matrix_mul_action_eq_comp_apply, local_parameter_mul, (valuation_subring_coordinate_criterion cn (admissible_of_mem_level h) hy).2.1, mul_pow, div_div]
theorem duplication_height_independent (h : γ ∈ D.norm_kronecker_eq_mul 3) (hy : y ∈ D.X) : analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ⁻¹ k (analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ k f) y = f y := by
  rw [translate_arithmetic_action cn (inv_mem h) hy, mul_inv_cancel, analytic_on_complex_ball.height_estimate_of_quartic_duplication, one_matrix_action, show local_parameter D 1 = 1 from Sym_100.B.matrix_lift_one, automorphy_factor_one cn hy, one_pow, div_one]
theorem automorphic_evaluation_eq (m : D.OrthogonalTripotentDecomposition 3 k f) (h : γ ∈ D.norm_kronecker_eq_mul 3) (hy : y ∈ D.X) : analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ k f y = f y :=
  (congrArg (· / _) (m.2 γ h y hy)).trans (mul_div_cancel_left₀ _ (pow_ne_zero k (valuation_subring_coordinate_criterion cn (admissible_of_mem_level h) hy).1))
end
include K complex_of_rooted_direction_system in
theorem local_parameter_action (h : γ ∈ D.norm_kronecker_eq_mul 3) (hy : y ∈ D.X) : aeval_preserves_congruence D (local_parameter D γ) y = arithmeticAction_1 γ y :=
  (complex_of_rooted_direction_system D K _ (local_parameter_action_1 (admissible_of_mem_level h)).1 y hy _ ((local_parameter_action_1 (admissible_of_mem_level h)).2.2 y hy)).1

include jacobian_matrix_identity
theorem germ_relation_iff_eventually_equal {c : RationalAndLocalMatrixData D} (h : K.J c k f f') : K.J c k g f' ↔ f =ᶠ[𝓝[D.X] c.y] g := by
  obtain ⟨d, -, -, e, -, -, i⟩ := (jacobian_matrix_identity D K c).2.2.2.2.2.2.1
  rw [i, ← e]
  exact ((jacobian_matrix_identity D K d).2.2.2.1 _ _ _ ((i _ _ _).1 h)).2.2.2.1 g
include cn complex_of_rooted_direction_system
theorem exists_ring_maps_with_nilpotent_images (d : RationalAndLocalMatrixData D) (h : γ ∈ D.norm_kronecker_eq_mul 3) : ∃ d' : RationalAndLocalMatrixData D, d'.σ = d.σ ∧ d'.y' = d.y' ∧
    ∀ k f g, K.J d k (analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ k f) g → K.J d' k f g := by
  have m := matrix_action_mem_of_maps_le (admissible_of_mem_level h) d.ok.1
  have a := local_parameter_action_1 (admissible_of_mem_level (inv_mem h))
  obtain ⟨t, t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level, valuation_of_lie_reduction_1⟩ := (jacobian_matrix_identity D K d).2.2.2.2.2.2.2.2.2 _ a.1 _ m _ (a.2.2 _ m)
  rw [inverse_action_action] at matrix_submodule_bound_combined
  obtain ⟨-, -, -, -, -, -, -, cm, cusp_norm_bounds, -⟩ := jacobian_matrix_identity D K t
  obtain ⟨u, u1, -, triple_sub_one_mul_eq_zero, -, -, -, h_le_7867⟩ := cm d matrix_submodule_bound_combined.symm
  refine ⟨u, by rw [u1, t1]; rfl, triple_sub_one_mul_eq_zero, fun k f g j => h_le_7867 _ _ _ _ (((cusp_norm_bounds t1).2 _ _ _).2 ⟨matrix_submodule_bound_combined ▸ ((jacobian_matrix_identity D K d).2.2.2.1 _ _ _ j).1,
    eventually_mem_nhdsWithin.mono fun x hx => ?_⟩) j⟩
  rw [valuation_of_lie_reduction_1, one_pow, one_smul, integral_base_of_positive_level, exists_homogeneous_block_restriction, local_parameter_action K complex_of_rooted_direction_system (inv_mem h) hx]
  exact (duplication_height_independent cn h hx).symm

include weighted_projectors_mul_inverse
theorem theta_pair_transport (f670928 : analytic_continuity_condition_6) (exists_unique_adic_variable_lift : differential_measure_bound_by_function) {r : ℕ} {θ θ' : complex_coordinate_condition D.n ℝ → Fin r → ℂ} (B : AnalyticParametrization 3 k θ) {e : transform_compatible D.n ℝ} (contract_wedge : admissible_transform D e) {c d : RationalAndLocalMatrixData D}
    (eval_complexity_bound : K.theta_pair_condition c k θ θ') (hσ : d.σ = c.σ) (hy : d.y' = c.y') (differentiable_at_jacobian_det : K.theta_pair_condition d k θ θ') : (∃ β ∈ D.norm_kronecker_eq_mul 3, d.y = arithmeticAction_1 β c.y) ∧
    ∀ β ∈ D.norm_kronecker_eq_mul 3, d.y = arithmeticAction_1 β c.y → K.lam d ^ k = K.lam c ^ k ∧
      c.h * (e.map ofReal).map c.σ = d.h * local_parameter D β * (e.map ofReal).map c.σ ∧
        ∀ j f f', K.J d (k * j) f f' → K.J c (k * j) (analytic_on_complex_ball.height_estimate_of_quartic_duplication D β (k * j) f) f' := by
  obtain ⟨I, inj, -⟩ := exists_unique_adic_variable_lift D K k r θ B d.y d.ok.1
  obtain ⟨⟨𝒯, b, -⟩, -, exists_valuation_comparison_family, -⟩ := B
  obtain ⟨i, ist_101, ite_101, ite_102, fou_104, iterate_five_apply, iterate_six_apply⟩ := (jacobian_matrix_identity D K d).2.2.2.2.2.2.1
  obtain ⟨t, t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level, -, polynomial_criterion_of_valuation_reduction, prime_condition_of_torsion_uniformization⟩ := (jacobian_matrix_identity D K c).2.2.2.2.2.2.2.1 i (ite_101.trans hy)
  have h_loc_18586 : t.σ = .refl ℂ := by rw [t1, ist_101, hσ]; exact c.σ.self_trans_symm
  obtain ⟨-, -, -, -, -, -, -, cm, cusp_norm_bounds, -⟩ := jacobian_matrix_identity D K t
  obtain ⟨tr, affine_row_derivative⟩ := cusp_norm_bounds h_loc_18586
  rw [t2, matrix_submodule_bound_combined, ite_102] at tr affine_row_derivative
  have ta := t.ok.2.2.1
  have hθ : ∀ᶠ x in 𝓝[D.X] c.y, θ x = (K.lam t ^ k / D.automorphy_factor_pow_ne_zero_and_continuous t.h x ^ k) • θ (aeval_preserves_congruence D t.h x) :=
    (eventually_all.2 fun a => ((affine_row_derivative _ _ _).1 (prime_condition_of_torsion_uniformization _ _ _ _ (eval_complexity_bound a) ((iterate_six_apply _ _ _).1 (differentiable_at_jacobian_det a)))).2).mono fun x h => funext fun a =>
      (h a).trans (by simp only [exists_homogeneous_block_restriction, Pi.smul_apply, smul_eq_mul]; ring)
  obtain ⟨m0, m1, dot_product_singleton_words, -⟩ := complex_of_rooted_direction_system D K t.h ta c.y c.ok.1 d.y tr
  have pr : Tendsto (fun x => (t.h, x)) (𝓝[D.X] c.y) (𝓝 t.h ×ˢ 𝓝[D.X] c.y) := tendsto_const_nhds.prodMk tendsto_id
  have mt : Tendsto (aeval_preserves_congruence D t.h) (𝓝[D.X] c.y) (𝓝[D.X] d.y) := fun O hO => (pr.eventually (m1 O hO)).mono fun x h => (h ta).2
  have h0 := hθ.self_of_nhdsWithin c.ok.1
  rw [m0] at h0
  have s0 := left_ne_zero_of_smul (h0.symm.trans_ne (b.model.ne _ c.ok.1))
  refine ⟨(b.sep _ c.ok.1 _ d.ok.1).1 ⟨_, inv_ne_zero s0, by rw [h0, inv_smul_smul₀ s0]⟩, fun β hβ eβ => ?_⟩
  have a := admissible_of_mem_level hβ
  have law : ∀ x ∈ D.X, θ (arithmeticAction_1 β x) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D β) x ^ k • θ x := fun x hx => funext fun l => (exists_valuation_comparison_family l).2 β hβ x hx
  have μ1 : D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D β) c.y ^ k * (K.lam t ^ k / D.automorphy_factor_pow_ne_zero_and_continuous t.h c.y ^ k) = 1 := smul_left_injective ℂ (b.model.ne _ d.ok.1) (by
    beta_reduce
    rw [one_smul, mul_smul, ← h0, ← law _ c.ok.1, eβ])
  obtain ⟨Ψ, hΨ⟩ := analytic_immersion_of_injective_fderiv (AnalyticAt.pi fun l => (analyticAt_fst.pow 1).mul (((analytic_iff_analytic_at_chart K.toHomogeneousConePresentation d.ok.1).1
    ((jacobian_matrix_identity D K d).2.2.2.1 _ _ _ (differentiable_at_jacobian_det (I l))).1).comp_of_eq analyticAt_snd rfl)) inj
  have cd := (K.ana_103.2 _ d.ok.1).tendsto
  have T1 := (tendsto_const_nhds (x := (1 : ℂ))).prodMk_nhds (cd.comp (show Tendsto (arithmeticAction_1 β) (𝓝[D.X] c.y) (𝓝[D.X] d.y) from eβ ▸
    (continuous_const.matrix_mulVec continuous_id).continuousWithinAt.tendsto_nhdsWithin fun x => matrix_action_mem_of_maps_le a))
  have adjoint_translation_formula := (((continuous_on_directional_derivative K.toHomogeneousConePresentation (automorphy_factor_mem cn (local_parameter D β)).1 _ c.ok.1).tendsto.pow k).mul ((tendsto_const_nhds (x := K.lam t ^ k)).div
    ((dot_product_singleton_words.comp pr).pow k) (pow_ne_zero k ((cn D).1 _ ta _ c.ok.1 _ tr).1))).prodMk_nhds (cd.comp mt)
  rw [μ1] at adjoint_translation_formula
  have a' := local_parameter_action_1 (admissible_of_mem_level (inv_mem hβ))
  have fx := ((f670928 D e contract_wedge).2.2.2 _ c.ok.1).2 (local_parameter D β⁻¹ * t.h) ⟨by rw [det_mul]; exact a'.1.1.mul ta.1, L.SurjectiveParabolicLieEndomorphism.mul a'.1.2 ta.2⟩ (by
    filter_upwards [T1.eventually hΨ, adjoint_translation_formula.eventually hΨ, hθ, pr.eventually (m1 _ univ_mem), self_mem_nhdsWithin]
      with x e1 e2 spe_100 finite_prime_condition_of_max_valuation_diff hx
    have finite_prime_condition_of_max_valuation_diff : N.real_pair_transform_condition D t.h x (aeval_preserves_congruence D t.h x) := (finite_prime_condition_of_max_valuation_diff ta).1
    have p1 := (K.bij.2 _ (matrix_action_mem_of_maps_le a hx)).2.1
    have p2 := (K.bij.2 _ finite_prime_condition_of_max_valuation_diff.1).2.1
    have integral_polynomial_hypothesis_of_aux_conditions : K.cd (aeval_preserves_congruence D t.h x) = K.cd (arithmeticAction_1 β x) := congrArg Prod.snd (e2.symm.trans ((congrArg Ψ (funext fun l => by
      change _ ^ 1 * θ (K.pt (K.cd (aeval_preserves_congruence D t.h x))) (I l) = 1 ^ 1 * θ (K.pt (K.cd (arithmeticAction_1 β x))) (I l)
      rw [p1, p2, law x hx, spe_100, pow_one, pow_one, one_mul]
      exact mul_assoc _ _ _)).trans e1))
    rw [p2.symm.trans ((congrArg K.pt integral_polynomial_hypothesis_of_aux_conditions).trans p1)] at finite_prime_condition_of_max_valuation_diff
    have := ((((weighted_projectors_mul_inverse D).2.2 x hx).2.2.2 _ _ ta finite_prime_condition_of_max_valuation_diff).2.1 _ _ a'.1).1 (a'.2.2 _ finite_prime_condition_of_max_valuation_diff.1)
    rwa [inverse_action_action] at this)
  have he : t.h * e.map ofReal = local_parameter D β * e.map ofReal := by
    conv_rhs => rw [← fx, ← mul_assoc, ← mul_assoc, show local_parameter D β * local_parameter D β⁻¹ = 1 from (Sym_100.B.lift_mul_inv_and_inv_mul β).1, one_mul]
  have hm := fun x hx => ((f670928 D e contract_wedge).2.2.2 x hx).1 _ _ he
  rw [(hm _ c.ok.1).2, mul_div_cancel₀ _ (pow_ne_zero k (valuation_subring_coordinate_criterion cn a c.ok.1).1)] at μ1
  have Λ : d.σ (K.lam t) * K.lam d = K.lam c := by rw [polynomial_criterion_of_valuation_reduction, map_mul, ist_101, RingEquiv.apply_symm_apply, mul_assoc, iterate_five_apply, mul_one]
  have bilinear_operation_bound : ∀ A : transform_compatible D.n ℂ, (A.map d.σ.symm).map d.σ = A := fun A => Matrix.ext fun _ _ => d.σ.apply_symm_apply _
  have H : d.h * t.h.map d.σ = c.h := by rw [integral_base_of_positive_level, fou_104, ist_101, Matrix.map_mul, bilinear_operation_bound, bilinear_operation_bound, mul_nonsing_inv_cancel_left _ _ d.ok.2.2.1.1]
  refine ⟨by rw [← Λ, mul_pow, ← map_pow, μ1, map_one, one_mul], ?_, fun j f f' h => ?_⟩
  · rw [← H, ← hσ, mul_assoc, ← Matrix.map_mul, he, Matrix.map_mul, mul_assoc,
      show (local_parameter D β).map d.σ = local_parameter D β from Matrix.ext fun _ _ => map_intCast d.σ _]
  · obtain ⟨u, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4, -, h_loc_7277, h_le_7867⟩ := cm d (matrix_submodule_bound_combined.trans ite_102).symm
    rw [← ext_of_coordinates_and_lambda K (c := u) (d := c) (by rw [u1, h_loc_18586, hσ]; rfl) (mem_subfield_of_algebraic_sequence.trans t2) (triple_sub_one_mul_eq_zero.trans hy) (u4.trans H) (jacobian_matrix_identity D K c).1 (h_loc_7277.trans Λ)]
    refine h_le_7867 _ _ _ _ ((affine_row_derivative _ _ _).2 ⟨((jacobian_matrix_identity D K d).2.2.2.1 _ _ _ h).1, eventually_mem_nhdsWithin.mono fun x hx => ?_⟩) h
    rw [pow_mul, μ1, one_pow, one_smul, exists_homogeneous_block_restriction, (hm x hx).1, (hm x hx).2, local_parameter_action K complex_of_rooted_direction_system hβ hx, analytic_on_complex_ball.height_estimate_of_quartic_duplication]

theorem finite_matrix_of_differential_bound (f670928 : analytic_continuity_condition_6) (exists_unique_adic_variable_lift : differential_measure_bound_by_function) : siegel_family_polynomial_condition := fun D K k r θ B e c d θ' contract_wedge eval_complexity_bound hσ hy differentiable_at_jacobian_det => by
  obtain ⟨⟨β, h, b⟩, a⟩ := theta_pair_transport K cn weighted_projectors_mul_inverse complex_of_rooted_direction_system jacobian_matrix_identity f670928 exists_unique_adic_variable_lift B contract_wedge eval_complexity_bound hσ hy differentiable_at_jacobian_det
  obtain ⟨a1, a2, a3⟩ := a β h b
  exact ⟨a1, β, h, b, a2, fun j f f' => ⟨a3 j f f', fun i => (germ_relation_iff_eventually_equal K jacobian_matrix_identity (((theta_pair_transport K cn weighted_projectors_mul_inverse complex_of_rooted_direction_system jacobian_matrix_identity f670928 exists_unique_adic_variable_lift B contract_wedge differentiable_at_jacobian_det hσ.symm hy.symm eval_complexity_bound).2
    β⁻¹ (inv_mem h) (by rw [b, inverse_action_action])).2.2 j _ _ i)).2 (eventually_mem_nhdsWithin.mono fun x hx => duplication_height_independent cn h hx)⟩⟩

end finite_scale_index.analytic_matrix_data.Ab
