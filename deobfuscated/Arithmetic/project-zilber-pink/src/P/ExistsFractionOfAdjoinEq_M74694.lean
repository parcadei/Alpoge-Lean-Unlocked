import P.ContDiffAtSmulFderivApply_M33808
import P.ValuationCriterionOfAuxiliaryHypothese_M40387
import P.TrdegOfIndependentCoordinatePolynomial_M60038
import P.OneMatrixAction_M12715

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differential_condition_15.ContinuousIndependentFamilies
open Matrix Complex Filter Topology finite_scale_index.L W polynomial_differentiation_condition_1.A
open holds_after_finite_extension (HomogeneousConePresentation differential_continuity_condition_36)
open analytic_on_complex_ball (differential_height_family_condition sum_100 exists_bounded_integer_kernel_generators smooth_continuity_condition_2)
open analytic_on_complex_ball.P (exists_bounded_polynomial_coefficients pull_differentiable_germ_iff intertwining_condition mem_of_eq_on_domain)
open polynomial_differentiation_condition_1 (ad_intertwine_mul_vec)
open Z.PolynomialDifferentials_2 (lift_satisfies_family_condition)

section
variable {D : IsHypersurfacePresentation} (c : HomogeneousConePresentation D) {e : ℕ}
theorem exists_fraction_of_adjoin_eq (h : e = differential_anticommutes_with_action D) {b : Fin e → complex_coordinate_condition D.n ℂ} (i : LinearIndependent ℂ b) (p : ∀ k, D.pm D.y₀ *ᵥ b k = b k) :
    ∃ T : (Fin e → ℂ) ≃L[ℂ] Fin c.N → ℂ, ∀ v, c.B *ᵥ T v = ∑ k, v k • b k := by
  choose w hw using fun k => holds_after_finite_extension.AnalyticContinuation_1.is_unit_of_specialized_block_matrix c lie_norm_bound lie_matrix_norm_bound (b k)
  have h_mem_113 : ∀ v, c.B *ᵥ Fintype.linearCombination ℂ w v = ∑ k, v k • b k := fun v => by
    simp only [Fintype.linearCombination_apply, mulVec_sum, mulVec_smul, hw, p]
  exact ⟨(LinearMap.linearEquivOfInjective (Fintype.linearCombination ℂ w) (fun v v' q =>
    i.fintypeLinearCombination_injective (((h_mem_113 v).symm.trans (congrArg _ q)).trans (h_mem_113 v'))) (by
      rw [Module.finrank_fin_fun, Module.finrank_fin_fun, h, ContinuousMatrix_1.dimension_eq_cone_rank lie_norm_bound lie_matrix_norm_bound c])).toContinuousLinearEquiv, h_mem_113⟩
theorem derivative_in_chart {f : complex_coordinate_condition D.n ℝ → ℂ} {y : complex_coordinate_condition D.n ℝ} (m : y ∈ D.X) {F : (Fin c.N → ℂ) →L[ℂ] ℂ}
    (d : HasFDerivAt (fun v => f (c.pt v)) F (c.cd y)) (w : Fin c.N → ℂ) : deriv_eval_eq_sum_linear_coeff_mul_deriv D (c.B *ᵥ w) f y = F w := by
  have inj : Set.InjOn (D.co D.y₀) D.X := fun x hx y hy e => by
    rw [← (c.bij.2 x hx).2.1, ← (c.bij.2 y hy).2.1,
      c.op.2.2.2.1 ((c.bij.2 x hx).2.2.trans (e.trans (c.bij.2 y hy).2.2.symm))]
  have l : HasDerivAt (fun s : ℂ => c.cd y + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add (c.cd y)
  refine ((d.comp_hasDerivAt_of_eq 0 l (by simp)).congr_of_eventuallyEq ?_).deriv
  filter_upwards [l.continuousAt.eventually (c.op.1.eventually_mem (by simpa using (c.bij.2 y m).1))] with s hs
  refine congrArg f ?_
  rw [← (c.bij.2 y m).2.2, ← mulVec_smul, ← mulVec_add, ← holds_after_finite_extension.AnalyticMap_3.lower_right_block c hs]
  exact inj.leftInvOn_invFunOn (c.bij.1 _ hs).1
theorem addition_formula_derivatives {O : Set (Fin e → ℂ)} (o : IsOpen O) (S T : (Fin e → ℂ) ≃L[ℂ] Fin c.N → ℂ) {p : (Fin e → ℂ) → complex_coordinate_condition D.n ℝ}
    (h : ∀ v ∈ O, p v ∈ D.X ∧ c.cd (p v) = T v) : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ t, differential_height_family_condition D t → ∀ v ∈ O, ∃ A : (Fin e → ℂ) →L[ℂ] Fin e → ℂ,
      HasFDerivAt (fun v => S.symm (c.cd (t *ᵥ p v))) A v ∧ ad_intertwine_mul_vec D t (p v) * A.det = κ := by
  have q : ∀ v ∈ O, T v ∈ c.Ω ∧ c.pt (T v) = p v := fun v m =>
    (h v m).2 ▸ ⟨(c.bij.2 _ (h v m).1).1, (c.bij.2 _ (h v m).1).2.1⟩
  refine ⟨_, (T.trans S.symm).toLinearEquiv.isUnit_det'.ne_zero, fun t g v m => ?_⟩
  have j := Z.PolynomialDifferentials_2.factor_mul_jacobian_det_eq_one c g (q v m).1
  have d := (Z.PolynomialDifferentials_2.analytic_at_transformed_coordinate c g (q v m).1).differentiableAt.hasFDerivAt
  generalize fderiv ℂ (fun v => c.cd (t *ᵥ c.pt v)) (T v) = F at j d
  refine ⟨_, (S.symm.hasFDerivAt.comp v (d.comp v T.hasFDerivAt)).congr_of_eventuallyEq
    ((o.eventually_mem m).mono fun x hx => by simp only [Function.comp, (q x hx).2]), ?_⟩
  rw [LinearMap.det_toMatrix', (q v m).2, ← LinearMap.det_conj _ T.symm.toLinearEquiv] at j
  rw [← mul_one (LinearMap.det _), ← j, mul_left_comm, ← LinearMap.det_comp]
  exact congrArg (_ * LinearMap.det ·) (LinearMap.ext fun x => by simp)
theorem transformation_condition_of_mem {γ : matrix_transformation_group D.n} (r : differential_height_family_condition D (exists_congruent_lift_of_small_coordinates ℝ γ)) (r' : differential_height_family_condition D (exists_congruent_lift_of_small_coordinates ℝ γ⁻¹)) : real_matrix_condition D.L D.y₀ γ := by
  have mp : ∀ y : complex_coordinate_condition D.n ℤ, (Int.castRingHom ℝ).mapMatrix (ad D.L ℤ y) = ad D.L ℝ fun i => y i := fun y => by
    ext p q
    simp only [RingHom.mapMatrix_apply, eq_intCast, ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Int.cast_sum,
      Int.cast_mul, Int.cast_id]
  refine ⟨fun x => Matrix.map_injective (f := Int.castRingHom ℝ) Int.cast_injective ?_,
    Set.Subset.antisymm (Set.image_subset_iff.2 r.2) fun y m => ⟨_, r'.2 y m, ?_⟩⟩
  · change (Int.castRingHom ℝ).mapMatrix _ = (Int.castRingHom ℝ).mapMatrix _
    rw [map_mul, map_mul, mp, mp]
    exact (r.1.2 _).trans (congrArg (ad D.L ℝ · * _) (funext fun i => ((Int.castRingHom ℝ).map_mulVec γ.1 x i).symm))
  · rw [arithmeticAction_1, mulVec_mulVec, (lift_mul_inv_and_inv_mul γ).1, one_mulVec]
end

theorem metric_estimate_of_continuity (cn : smooth_continuity_condition_2) (matrix_reduction_of_auxiliary_bounds : differential_continuity_condition_36) : unit_ball_jacobian_sq_bound := fun D β hβ => by
  obtain ⟨cd, k⟩ := K.ex (ContinuousMatrix_1.valuation_criterion_of_auxiliary_hypotheses lie_norm_bound lie_matrix_norm_bound matrix_reduction_of_auxiliary_bounds) hβ
  obtain ⟨c, -⟩ := matrix_reduction_of_auxiliary_bounds D
  obtain ⟨T, hT⟩ := exists_fraction_of_adjoin_eq c rfl hβ.1 hβ.2
  obtain ⟨κ, h_ne_zero_319, hk⟩ := addition_formula_derivatives c k.op T T (p := field_range_le_of_ratios_generate D β) fun v m => ⟨(k.mem v m).1, c.op.2.2.2.1 (by
    rw [hT, (c.bij.2 _ (k.mem v m).1).2.2, ← k.co _ (k.mem v m).1, (k.mem v m).2])⟩
  obtain ⟨R, hR⟩ := Metric.isBounded_iff.1 (T.symm.toContinuousLinearMap.lipschitz.isBounded_image c.op.2.2.1)
  have := FiniteDimensional.proper ℂ ((Fin (differential_anticommutes_with_action D) → ℂ) →L[ℂ] Fin (differential_anticommutes_with_action D) → ℂ)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : (Fin (differential_anticommutes_with_action D) → ℂ) →L[ℂ] Fin (differential_anticommutes_with_action D) → ℂ) (R / 1)).exists_bound_of_continuousOn
    ContinuousLinearMap.continuous_det.continuousOn
  refine ⟨(C / ‖κ‖) ^ 2, fun φ d m => ?_⟩
  have z : (0 : Fin (differential_anticommutes_with_action D) → ℂ) ∈ Metric.ball 0 1 := Metric.mem_ball_self one_pos
  obtain ⟨g, g', -, r, e, y⟩ := Z.PolynomialDifferentials_2.exists_matrix_transport (k.mem _ (m z)).1
  have w := fun u hu => Set.mem_image_of_mem T.symm (c.bij.2 _ (r.2 _ (k.mem _ (@m u hu)).1)).1
  have s := Complex.norm_fderiv_le_div_of_mapsTo_ball (f := (fun v => T.symm (c.cd (g' *ᵥ field_range_le_of_ratios_generate D β v))) ∘ φ) (R₂ := R)
    (fun u hu => let ⟨_, a, _⟩ := hk g' r _ (m hu); a.differentiableAt.comp_differentiableWithinAt u (d u hu))
    (fun u hu => hR (w u hu) (w 0 z)) one_pos
  obtain ⟨A, a, j⟩ := hk g' r _ (m z)
  rw [(a.comp 0 (d.differentiableAt (Metric.ball_mem_nhds 0 one_pos)).hasFDerivAt).fderiv] at s
  have q := parabolic_automorphism_fixed_vector r (k.mem _ (m z)).1
  rw [show g' *ᵥ field_range_le_of_ratios_generate D β (φ 0) = D.y₀ by rw [← y, mulVec_mulVec, mul_eq_one_comm.1 e, one_mulVec], analytic_on_complex_ball.sum_100, automorphy_factor_base_eq_one cn exists_bounded_polynomial_coefficients, norm_one,
    mul_one] at q
  rw [← q, ← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [div_mul_eq_mul_div, le_div_iff₀ (norm_pos_iff.2 h_ne_zero_319), ← j, norm_mul, mul_left_comm, mul_comm, ← norm_mul, mul_comm _ A.det]
  exact mul_le_mul_of_nonneg_right ((congrArg norm (LinearMap.det_comp _ _).symm).trans_le (hC _ (mem_closedBall_zero_iff.2 s)))
    (norm_nonneg _)

theorem exists_alg_equiv_of_fixed_values {n N M : ℕ} {L L' : IntegralLieBracket n} {g g' : transform_compatible n ℝ} (i : Is L' L g g') {A γ : transform_compatible n ℤ} (a : A.map (↑) = (N : ℤ) • g)
    (h : ConjugatePeriodLattice (M * N ^ 2 * (scaled_mul_mem_filtration L' ℤ).det.natAbs) γ 1) : ∃ Z : transform_compatible n ℤ, ConjugatePeriodLattice M Z 1 ∧ Z.map (↑) * g = g * γ.map (↑) := by
  choose E hE using fun p q => show (M * N ^ 2 * (scaled_mul_mem_filtration L' ℤ).det : ℤ) ∣ (γ - 1) p q from
    Dvd.dvd.trans (by push_cast; exact mul_dvd_mul_left _ (self_dvd_abs _)) (h p q)
  let φ : transform_compatible n ℤ →+* transform_compatible n ℝ := (Int.castRingHom ℝ).mapMatrix
  have k : ∀ L : IntegralLieBracket n, φ (scaled_mul_mem_filtration L ℤ) = scaled_mul_mem_filtration L ℝ := fun _ => rfl
  have a1 : φ A = (N : ℤ) • g := a
  have a2 : φ Aᵀ = (N : ℤ) • gᵀ := congrArg transpose a
  have t : φ (adjugate (scaled_mul_mem_filtration L' ℤ) * (Aᵀ * scaled_mul_mem_filtration L ℤ)) * g = ((N : ℤ) * (scaled_mul_mem_filtration L' ℤ).det) • 1 := by
    rw [map_mul, map_mul, a2, k, mul_assoc, smul_mul_assoc, smul_mul_assoc, i.scaled_mul_mem_filtration, ← k, mul_smul_comm, ← map_mul, adjugate_mul,
      map_zsmul, map_one, smul_smul]
  refine ⟨1 + (M : ℤ) • (A * of E * (adjugate (scaled_mul_mem_filtration L' ℤ) * (Aᵀ * scaled_mul_mem_filtration L ℤ))), fun p q => ⟨_, by rw [add_sub_cancel_left]; rfl⟩, ?_⟩
  change φ _ * g = g * φ γ
  rw [eq_add_of_sub_eq' (Matrix.ext hE : γ - 1 = (_ : ℤ) • of E), map_add, map_add, map_zsmul, map_zsmul, map_mul, map_mul, map_one, add_mul,
    mul_add, smul_mul_assoc, mul_assoc, t, a1]
  simp only [smul_mul_assoc, mul_smul_comm, mul_one, one_mul, smul_smul]
  congr 2
  ring

theorem hypersurface_bound_of_jacobian {u j s j' s' d κ : ℂ} (a : u * j * s = 1) (b : u * j' * s' = 1) (c : j' * d = κ) : d * j * s = κ * s' := by
  linear_combination d * j' * s' * a - d * j * s * b + s' * c

theorem exists_section_derivative_matrix (cn : smooth_continuity_condition_2) (matrix_reduction_of_auxiliary_bounds : differential_continuity_condition_36) : polynomial_boundedness := by
  intro D D' α N β β' hα den _ hβ hβ'
  have h2 := hom_intertwines_ad hα.2.2
  have u := (bijective_mul_vec_and_image_cover hα).1.2
  have b : ∀ y ∈ D'.X, exists_positive_trace_ratio α *ᵥ y ∈ D.X := hα.2.2.2
  obtain ⟨A₀, a0⟩ : ∃ A : Matrix _ _ ℤ, A.map Int.cast = (N : ℤ) • exists_positive_trace_ratio α := by
    choose q hq using den
    refine ⟨of fun i k => q i k * (α i k).num, Matrix.ext fun i k => ?_⟩
    change (((q i k : ℤ) * (α i k).num : ℤ) : ℝ) = (N : ℤ) • (α i k : ℝ)
    rw [hq i k, zsmul_eq_mul]
    exact_mod_cast (by rw [← Rat.mul_den_eq_num]; ring : (q i k * (α i k).num : ℚ) = (α i k).den * q i k * α i k)
  rw [show aeval_eq_zero_iff_of_prime_relation α = fun x => exists_positive_trace_ratio α *ᵥ x from rfl]
  generalize exists_positive_trace_ratio α = g at h2 u b a0
  obtain ⟨cd, k⟩ := K.ex (ContinuousMatrix_1.valuation_criterion_of_auxiliary_hypotheses lie_norm_bound lie_matrix_norm_bound matrix_reduction_of_auxiliary_bounds) hβ'
  obtain ⟨c, -⟩ := matrix_reduction_of_auxiliary_bounds D
  have T := trdeg_of_independent_coordinate_polynomials cn matrix_reduction_of_auxiliary_bounds D' D g
  have m0 : D'.y₀ ∈ D'.X := exists_bounded_polynomial_coefficients
  obtain ⟨⟨n, L, a, m⟩, n', L', a', m'⟩ := D, D'
  obtain ⟨-, rfl : n' = n, -⟩ := hα
  replace u := mulVec_surjective_iff_isUnit.1 u
  have i : Is L' L g g⁻¹ := ⟨mul_nonsing_inv g ((isUnit_iff_isUnit_det g).1 u), h2⟩
  obtain ⟨exists_uniform_bound_of_bounded_displacement, -, -, hl, j, -, wei_130, jacobian_matrix_identity, eval_complexity_bound⟩ := T ⟨(rank_of_isUnit g u).trans (Fintype.card_fin _), rfl, h2, b _ m0⟩
  obtain ⟨h₀, G, G', r, s, e, eg⟩ := i.weighted_monomial_mem (m' := m) (b _ m0)
  have h : differential_anticommutes_with_action ⟨n', L', a', m'⟩ = differential_anticommutes_with_action ⟨n', L, a, m⟩ := show (ad L' ℝ a').rank / 2 = (ad L ℝ a).rank / 2 by
    rw [e, s.ad, rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_of_left_inverse s.e),
      rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_of_right_inverse s.e)]
  have mG : ∀ x ∈ prime_quotient_substitution_relations L' a', G *ᵥ x ∈ prime_quotient_substitution_relations L a := fun x => s.prime_quotient_substitution_relations (by rw [← e]; exact mem_connectedComponentIn m) m'
  have exists_uniform_factorial_threshold : ∀ x, g *ᵥ x = h₀ *ᵥ G *ᵥ x := fun x => by rw [mulVec_mulVec, ← eg]
  obtain ⟨S, hS⟩ := exists_fraction_of_adjoin_eq c h (hβ.1.comp _ (Fin.cast_injective h)) fun _ => hβ.2 _
  obtain ⟨T, hT⟩ := exists_fraction_of_adjoin_eq c h (b := fun k => G.map ofReal *ᵥ β' k) (hβ'.1.map' (G.map ofReal).mulVecLin (LinearMap.ker_eq_bot.2
    (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse s.aeval_tower_eq_eval_map))))) fun k =>
      (congrArg (IsHypersurfacePresentation.pm ⟨n', L, a, m⟩ · *ᵥ _) e).trans (by rw [s.pm (m := m'), s.commute_complexification_mul_vec, hβ'.2])
  obtain ⟨κ, h_ne_zero_319, hk⟩ := addition_formula_derivatives c k.op S T (p := fun v => G *ᵥ field_range_le_of_ratios_generate _ β' v) fun v o => ⟨mG _ (k.mem v o).1, c.op.2.2.2.1 (by
    rw [hT, (c.bij.2 _ (mG _ (k.mem v o).1)).2.2]
    have := s.co (m := m') (m' := m) a' (field_range_le_of_ratios_generate _ β' v)
    rw [← e] at this
    refine this.trans ?_
    rw [← k.co _ (k.mem v o).1, (k.mem v o).2, mulVec_sum]
    simp only [mulVec_smul])⟩
  choose! A hA eval_to_adjoin using hk h₀ r
  obtain ⟨κ', h_mem_1338, lift_residue_coordinates_2⟩ : ∃ κ' : ℂ, κ' ≠ 0 ∧ ∀ y ∈ prime_quotient_substitution_relations L' a', (LinearMap.toMatrix' (A (cd y)).toLinearMap)ᵀ.det * j y = κ' := by
    have p1 := fun y hy => ((jacobian_matrix_identity y hy).2 _ m0).trans (automorphy_factor_base_eq_one cn hy)
    have p2 := fun y hy => (automorphy_factor_transform_1 r (mG y hy) exists_bounded_polynomial_coefficients).trans (automorphy_factor_base_eq_one cn (mG y hy))
    have s1 := right_ne_zero_of_mul_eq_one (p1 _ m0)
    refine ⟨_, div_ne_zero (mul_ne_zero h_ne_zero_319 (right_ne_zero_of_mul_eq_one (p2 _ m0))) s1, fun y hy => eq_div_of_mul_eq s1 ?_⟩
    have bracket_quadratic_form_le := p1 y hy
    have definable_formula_exists_arrays := p2 y hy
    have eva_104 := eval_to_adjoin _ (k.inv y hy).1
    rw [exists_uniform_factorial_threshold, exists_uniform_factorial_threshold y, ← e] at bracket_quadratic_form_le
    rw [(k.inv y hy).2, ContinuousLinearMap.det] at eva_104
    rw [det_transpose, LinearMap.det_toMatrix']
    exact hypersurface_bound_of_jacobian bracket_quadratic_form_le definable_formula_exists_arrays eva_104
  have eventually_eq_of_equal_invariants := fun y hy => right_ne_zero_of_mul (lift_residue_coordinates_2 y hy ▸ h_mem_1338 :)
  have dyadic_quadratic_valuation_bound := mem_of_eq_on_domain ((intertwining_condition _).smul_mem wei_130 κ') fun y hy => (eq_mul_inv_iff_mul_eq₀ (eventually_eq_of_equal_invariants y hy)).2 (lift_residue_coordinates_2 y hy)
  refine ⟨exists_uniform_bound_of_bounded_displacement.surjOn, h, fun y => (LinearMap.toMatrix' (A (cd y)).toLinearMap)ᵀ, fun y hy => left_ne_zero_of_mul (lift_residue_coordinates_2 y hy ▸ h_mem_1338 :),
    dyadic_quadratic_valuation_bound.1, fun f hf => ⟨(hl f).1 hf, fun y hy p => ?_⟩, fun M w f hf => ⟨(intertwining_condition _).mul_mem ((intertwining_condition _).pow_mem dyadic_quadratic_valuation_bound w) ?_, fun γ hγ y hy => ?_⟩⟩
  · have d := (((pull_differentiable_germ_iff c).1 hf).differentiableAt (c.op.1.mem_nhds (c.bij.2 _ (b y hy)).1)).hasFDerivAt
    generalize fderiv ℂ (fun v => f (c.pt v)) (c.cd (g *ᵥ y)) = F at d
    have q := (HasFDerivAt.comp (cd y) (g := fun v => f (c.pt v)) (by
      rw [Function.comp, S.apply_symm_apply, (k.inv y hy).2, ← exists_uniform_factorial_threshold]; exact d)
        (S.hasFDerivAt.comp _ (hA _ (k.inv y hy).1))).congr_of_eventuallyEq (f₁ := fun v => f (g *ᵥ field_range_le_of_ratios_generate _ β' v))
          ((k.op.eventually_mem (k.inv y hy).1).mono fun v o => by
            simp only [Function.comp, S.apply_symm_apply, ← exists_uniform_factorial_threshold, (c.bij.2 _ (b _ (k.mem v o).1)).2.1])
    rw [k.fderiv_block_component ((hl f).1 hf) hy, q.fderiv]
    change F (S (A (cd y) (Pi.single p 1))) = _
    rw [pi_eq_sum_univ' (A (cd y) _), map_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, map_smul, ← derivative_in_chart c (b y hy) d, hS]
    simp [Pi.single_apply, ite_smul]
  · obtain ⟨o, C, l, t⟩ := hf.1
    obtain ⟨B, p, v⟩ := g.mulVecLin.toContinuousLinearMap.bound
    refine ⟨(hl f).1 o, |C| * (1 + B) ^ l, l, fun y hy => (t _ (b y hy)).trans ?_⟩
    have : ‖g *ᵥ y‖ ≤ B * ‖y‖ := v y
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y]) l) (by positivity) (abs_nonneg C)
  obtain ⟨a1, c1⟩ := ((canonical_heights _ _).1 γ).1 hγ
  obtain ⟨a2, c2⟩ := ((canonical_heights _ _).1 _).1 (inv_mem hγ)
  obtain ⟨Z, z0, map_zeta_ratio_inv_action⟩ := exists_alg_equiv_of_fixed_values i a0 c1
  obtain ⟨Z', -, determinant_product_equations_of_fintype⟩ := exists_alg_equiv_of_fixed_values i a0 c2
  have adjoint_conjugate_bracket_coordinates : Z * Z' = 1 := Matrix.map_injective (f := Int.castRingHom ℝ) Int.cast_injective (u.mul_right_cancel (by
    change (Int.castRingHom ℝ).mapMatrix _ * g = (Int.castRingHom ℝ).mapMatrix _ * g
    rw [map_mul, map_one, mul_assoc]
    exact (congrArg _ determinant_product_equations_of_fintype).trans ((mul_assoc _ _ _).symm.trans ((congrArg (· * _) map_zeta_ratio_inv_action).trans (by
      rw [mul_assoc, (lift_mul_inv_and_inv_mul γ).1, mul_one, one_mul])))))
  have r1 := (eval_complexity_bound _ _ map_zeta_ratio_inv_action).1.2 (lift_satisfies_family_condition a1)
  have t := hf.2 ⟨Z, Z', adjoint_conjugate_bracket_coordinates, mul_eq_one_comm.1 adjoint_conjugate_bracket_coordinates⟩ (((canonical_heights _ _).1 _).2 ⟨transformation_condition_of_mem r1 ((eval_complexity_bound _ _ determinant_product_equations_of_fintype).1.2 (lift_satisfies_family_condition a2)), z0⟩) _ (b y hy)
  have v := (eval_complexity_bound _ _ map_zeta_ratio_inv_action).2.2 r1 y hy
  have o : ∀ Y : transform_compatible n' ℤ, (Y.map ((↑) : ℤ → ℝ)).map ofReal = Y.map (↑) := fun Y => Matrix.ext fun _ _ => ofReal_intCast _
  rw [ad_intertwine_mul_vec, ad_intertwine_mul_vec, o, o] at v
  rw [arithmeticAction_1, mulVec_mulVec, map_zeta_ratio_inv_action, ← mulVec_mulVec] at t
  have d1 := lift_residue_coordinates_2 _ (analytic_on_complex_ball.P.matrix_action_mem_of_maps_le a1 hy)
  refine (congrArg _ t).trans ?_
  rw [← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow]
  refine congrArg (· ^ w * _) (mul_right_cancel₀ (eventually_eq_of_equal_invariants y hy) ?_)
  rw [mul_assoc, v, mul_assoc, lift_residue_coordinates_2 y hy, ← mul_assoc, mul_comm]
  exact congrArg _ d1

end finite_scale_index.polynomial_differential_condition_15.ContinuousIndependentFamilies
