import P.MapPowAndAevalOfMapMulRight_M29272

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_on_complex_ball.Y
open Matrix Complex Filter Topology Metric
open finite_scale_index.N (ProductFieldAutomorphism real_pair_transform_condition zilber_pink_height_bound_13 analytic_matrix_condition_17)
open finite_scale_index.N.AnalyticDerivatives (theta_conjugation_relation local_section_family_1 analytic_at_subalgebra matrix_condition_mul_1 product_automorphism_inv analytic_germ_iff_analytic_at)
open finite_scale_index.analytic_on_complex_ball.P (exists_bounded_polynomial_coefficients local_parameter_action_1)

theorem matrix_lattice_of_coprime_level (ch : analytic_matrix_condition_17) (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) (permuted_coordinate_valuation_gap : N.theta_locus_cardinality_criterion) (cn : smooth_continuity_condition_2) : finite_family_type := by
  intro D M a K M0 hK extend_matrix_subspace
  obtain ⟨c1, c2⟩ := (ch D).1 _ exists_bounded_polynomial_coefficients
  have pp : ∀ ξ, D.pm D.y₀ *ᵥ D.pm D.y₀ *ᵥ ξ = D.pm D.y₀ *ᵥ ξ := fun ξ => by
    rw [mulVec_mulVec]; exact congrArg (· *ᵥ ξ) (N.AnalyticDerivatives.principal_map_idempotent (N.AnalyticDerivatives.mem_of_coordinate_extension exists_bounded_polynomial_coefficients))
  have a0 : ∀ ξ, ProductFieldAutomorphism D (D.e2 (D.pm D.y₀ *ᵥ ξ)) := fun ξ => (weighted_projectors_mul_inverse D).1 _ (((weighted_projectors_mul_inverse D).2.2 _ exists_bounded_polynomial_coefficients).2.1 _ (pp ξ))
  obtain ⟨G, hG⟩ : ∃ G : (Fin a.m → ℂ) × complex_coordinate_condition D.n ℂ → transform_compatible D.n ℂ, G = fun p => D.e2 (a.complex_linear_combination_1 p.1) * D.e2 (D.pm D.y₀ *ᵥ p.2) :=
    ⟨_, rfl⟩
  have ga : ∀ p, ProductFieldAutomorphism D (G p) := fun p => hG ▸ matrix_condition_mul_1 (product_automorphism_of_coordinates weighted_projectors_mul_inverse a _) (a0 _)
  have ana_103 : ∀ p, theta_conjugation_relation (analytic_at_subalgebra p) G := fun p => hG ▸ (local_section_family_1.e2 (D := D) (local_section_family_1.exists_equivariant_coordinate_algebra (analytic_germ_iff_analytic_at.2 analyticAt_fst) _)).mul
    (local_section_family_1.e2 ((theta_conjugation_relation.const _).aeval_preserves_congruence (analytic_germ_iff_analytic_at.2 analyticAt_snd)))
  have ad : ∀ z z' ξ, G (z + z', ξ) = D.e2 (a.complex_linear_combination_1 z) * G (z', ξ) := fun z z' ξ => by
    simp only [hG, (weighted_projectors_mul_inverse D).2.1, mul_assoc]
  have transcendence_basis_specialization_step : ∀ x ∈ D.X, ∀ ξ, D.co D.y₀ x = D.pm D.y₀ *ᵥ ξ → ∀ z y, D.PeriodUniformization (a.complex_linear_combination_1 z) x y ↔ real_pair_transform_condition D (G (z, ξ)) D.y₀ y :=
    fun x hx ξ e z y => hG ▸ action_iff_mul_action weighted_projectors_mul_inverse exists_bounded_polynomial_coefficients (a0 ξ) (e ▸ (c2 x hx).2.1) (product_automorphism_of_coordinates weighted_projectors_mul_inverse a z)
  have sp : ∀ z' ξ, (∃ y, real_pair_transform_condition D (G (z', ξ)) D.y₀ y) → ∀ z y,
      D.PeriodUniformization (a.complex_linear_combination_1 z) (transform_point D.y₀ (G (z', ξ))) y ↔ real_pair_transform_condition D (G (z + z', ξ)) D.y₀ y := fun z' ξ h z y =>
    ad z z' ξ ▸ action_iff_mul_action weighted_projectors_mul_inverse exists_bounded_polynomial_coefficients (ga _) (chosen_value_spec h) (product_automorphism_of_coordinates weighted_projectors_mul_inverse a z)
  have le_valuation_subring_of_mem : IsOpen {p | ∃ y, real_pair_transform_condition D (G p) D.y₀ y} := isOpen_iff_mem_nhds.2 fun p ⟨y, t⟩ =>
    (eventually_analytic_orbit_relation weighted_projectors_mul_inverse permuted_coordinate_valuation_gap exists_bounded_polynomial_coefficients (ana_103 p) ga t).1.mono fun q h => ⟨_, h⟩
  obtain ⟨η, h1, eta_pos⟩ := ((((Continuous.tendsto' (f := fun (η : ℝ) (_ : Fin a.m) => -(I * η)) (by fun_prop) 0 0
    (by ext; simp)).eventually ((hK.image_of_continuousOn (c1.mono extend_matrix_subspace)).eventually_forall_of_forall_eventually
      (P := fun z ξ => ∃ y, real_pair_transform_condition D (G (z, ξ)) D.y₀ y) (by
        rintro _ ⟨x, hx, rfl⟩
        exact le_valuation_subring_of_mem.mem_nhds ((a.pos 0 (fun _ => le_rfl) x (extend_matrix_subspace hx)).imp fun y =>
          (transcendence_basis_specialization_step x (extend_matrix_subspace hx) _ (c2 x (extend_matrix_subspace hx)).1.symm 0 y).1)))).filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_nhdsWithin (s := Set.Ioi 0))).exists
  obtain ⟨c, hc⟩ : ∃ c : Fin a.m → ℂ, c = fun _ => -(I * η) := ⟨_, rfl⟩
  rw [← hc] at h1
  have ci : ∀ z : Fin a.m → ℂ, (∀ j, -η < (z j).im) → ∀ j, 0 ≤ ((z - c) j).im := fun z h j => by
    simp only [hc, Pi.sub_apply, sub_neg_eq_add, add_im, I_mul_im, ofReal_re]; linarith [h j]
  have h_loc_24446 : IsOpen {ξ | ∃ y, real_pair_transform_condition D (G (c, ξ)) D.y₀ y} := le_valuation_subring_of_mem.preimage (f := fun ξ => (c, ξ)) (by fun_prop)
  have ex : ∀ z : Fin a.m → ℂ, (∀ j, -η < (z j).im) → ∀ ξ, (∃ y, real_pair_transform_condition D (G (c, ξ)) D.y₀ y) →
      ∃ y, real_pair_transform_condition D (G (z, ξ)) D.y₀ y := fun z h ξ m => (a.pos _ (ci z h) _ (chosen_value_spec m).1).imp fun y t => by
    simpa only [sub_add_cancel] using (sp c ξ m _ y).1 t
  have exists_residue_unit_generator := fun p (h : ∃ y, real_pair_transform_condition D (G p) D.y₀ y) => (cn D).1 _ (ga p) _ exists_bounded_polynomial_coefficients _ (chosen_value_spec h)
  refine ⟨η, eta_pos, _, h_loc_24446, h1, fun x hx m z hz => (ex z hz _ m).imp fun y => (transcendence_basis_specialization_step x hx _ (c2 x hx).1.symm z y).2,
    fun k f hf => ?_⟩
  obtain ⟨Θ, evr_100, blm_100, def_100⟩ := ext M0 eta_pos h_loc_24446 (F := fun p => f (transform_point D.y₀ (G p)) / D.automorphy_factor_pow_ne_zero_and_continuous (G p) D.y₀ ^ k) (fun z hz ξ m => by
      obtain ⟨m1, -, dot_product_singleton_words⟩ := eventually_analytic_orbit_relation weighted_projectors_mul_inverse permuted_coordinate_valuation_gap exists_bounded_polynomial_coefficients (ana_103 (z, ξ)) ga (chosen_value_spec (ex z hz ξ m))
      exact (analytic_chart_pullback hf.1.1 (m1.mono fun q h => h.1) dot_product_singleton_words).div (AnalyticAt.pow (automorphy_factor_mem_ring (ana_103 (z, ξ)) D.y₀) k)
        (pow_ne_zero _ (exists_residue_unit_generator _ (ex z hz ξ m)).1)) (fun z hz ξ m n => by
      obtain ⟨γ, g1, g2, lift_compatibility_of_intertwining⟩ := recursive_weight_bound weighted_projectors_mul_inverse a M n
      have t := chosen_value_spec (ex z hz ξ m)
      have t' := (local_parameter_action_1 g2).2.2 _ t.1
      have n0 := ((cn D).1 _ (local_parameter_action_1 g2).1 _ t.1 _ t').1
      beta_reduce
      rw [ad, ← lift_compatibility_of_intertwining, symplectic_transform_formula weighted_projectors_mul_inverse exists_bounded_polynomial_coefficients (matrix_condition_mul_1 (local_parameter_action_1 g2).1 (ga _)) ((action_iff_mul_action weighted_projectors_mul_inverse exists_bounded_polynomial_coefficients (ga _) t (local_parameter_action_1 g2).1).1 t'),
        hf.2 γ g1 _ t.1, (exists_residue_unit_generator _ (ex z hz ξ m)).2.1, mul_pow]
      exact mul_div_mul_left _ _ (pow_ne_zero _ n0)) fun ξ m => by
    have t1 : Tendsto (fun w => (c, w)) (𝓝 ξ) (𝓝 (c, ξ)) := Continuous.tendsto (by fun_prop) _
    obtain ⟨C, e, C0, hC⟩ := scaled_span_pow_mul_mem weighted_projectors_mul_inverse a cn hf.1 k (‖transform_point D.y₀ (G (c, ξ))‖ + 1)
    have eventually_eq_of_equal_invariants := norm_pos_iff.2 (exists_residue_unit_generator _ m).1
    refine ⟨C * (1 + ‖c‖) ^ e / (‖D.automorphy_factor_pow_ne_zero_and_continuous (G (c, ξ)) D.y₀‖ / 2) ^ k, e, ?_⟩
    filter_upwards [h_loc_24446.mem_nhds m, (((eventually_analytic_orbit_relation weighted_projectors_mul_inverse permuted_coordinate_valuation_gap exists_bounded_polynomial_coefficients (ana_103 (c, ξ)) ga (chosen_value_spec m)).2.1.mono_right nhdsWithin_le_nhds).comp
      t1).norm.eventually_le_const (lt_add_one _), ((AnalyticAt.continuousAt (automorphy_factor_mem_ring (ana_103 (c, ξ)) D.y₀)).tendsto.comp
        t1).norm.eventually_const_le (half_lt_self eventually_eq_of_equal_invariants)] with w m1 dot_product_singleton_words ad_cube_apply_eq_ad_apply z hz
    obtain ⟨z', rfl⟩ : ∃ z', z = z' + c := ⟨_, (sub_add_cancel z c).symm⟩
    have := hC _ (chosen_value_spec m1).1 dot_product_singleton_words z' _ (by simpa only [add_sub_cancel_right] using ci _ hz)
      ((sp c w m1 z' _).2 (chosen_value_spec (ex _ hz w m1)))
    have n1 : 1 + ‖z'‖ ≤ (1 + ‖c‖) * (1 + ‖z' + c‖) := by
      nlinarith [norm_le_add_norm_add z' c, mul_nonneg (norm_nonneg c) (norm_nonneg (z' + c))]
    rw [show D.automorphy_factor_pow_ne_zero_and_continuous (G (z' + c, w)) D.y₀ = _ by rw [ad, (exists_residue_unit_generator _ m1).2.1], mul_pow, ← div_div, norm_div, norm_pow,
      div_mul_eq_mul_div, mul_assoc, ← mul_pow]
    exact div_le_div₀ (by positivity) (this.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) n1 e) C0))
      (by positivity) (pow_le_pow_left₀ (by positivity) ad_cube_apply_eq_ad_apply k)
  refine ⟨Θ, evr_100, fun x hx m z y hz t => ?_, fun eventually_one_le_weighted_norm_sq => def_100 fun z hz ξ m j => ?_⟩
  · have t' := (transcendence_basis_specialization_step x hx _ (c2 x hx).1.symm z y).1 t
    rw [blm_100 z hz _ m, symplectic_transform_formula weighted_projectors_mul_inverse exists_bounded_polynomial_coefficients (ga _) t', automorphy_factor_eq_det _ x, show D.e2 (a.complex_linear_combination_1 z) * D.e2 (D.co D.y₀ x) =
      G (z, D.co D.y₀ x) by simp only [hG, (c2 x hx).1], div_mul_cancel₀ _ (pow_ne_zero _ (exists_residue_unit_generator _ ⟨y, t'⟩).1)]
  · have m1 := ex z hz ξ m
    have := (eventually_one_le_weighted_norm_sq a _ (chosen_value_spec m1).1 j (fun t => transform_point D.y₀ (G ((Pi.single j (I * t) : Fin a.m → ℂ) + z, ξ))) fun t ht => by
      obtain ⟨y, t'⟩ := a.pos (Pi.single j (I * t)) (fun i => by by_cases e : i = j <;> simp [e, ht]) _ (chosen_value_spec m1).1
      exact (sp z ξ m1 (Pi.single j (I * t)) _).2 (chosen_value_spec ⟨y, (sp z ξ m1 (Pi.single j (I * t)) y).1 t'⟩)).div_const
          (D.automorphy_factor_pow_ne_zero_and_continuous (G (z, ξ)) D.y₀ ^ k)
    rw [zero_div] at this
    exact this.congr fun t => by rw [div_div, ← mul_pow, ← (exists_residue_unit_generator _ m1).2.1, ← ad]

theorem uniform_points_of_prime_estimate (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) (cn : smooth_continuity_condition_2) : algebraic_specialization_condition_1 := by
  intro D k f com_109 ⟨C, hC⟩ a x hx j y hy
  obtain ⟨c1, -, -, c2, B, b, curve_point_vanishing_of_fiber_hypotheses, -⟩ := cn D
  obtain ⟨p, hp⟩ := map_pow_and_aeval_of_map_mul_right a (exists_bounded_integer_kernel_generators D x) (Pi.single j 1) x
  have z0 : a.complex_linear_combination_1 0 = 0 := by simp [IsHypersurfacePresentation.CompactDomainData.complex_linear_combination_1]
  have d : 0 < p.degree := not_le.1 fun h => by
    obtain ⟨v, wed_100⟩ : ∃ v : complex_coordinate_condition D.n ℝ, v = fun i => (a.N j i : ℝ) := ⟨_, rfl⟩
    have fix : ∀ s : ℝ, x = (1 + s • ad D.L ℝ v + (2⁻¹ * s ^ 2) • ad D.L ℝ v ^ 2) *ᵥ x := fun s => by
      obtain ⟨y, t⟩ := a.pos ((s : ℂ) • Pi.single j 1) (fun i => by by_cases e : i = j <;> simp [e]) x hx
      have e1 := exponential_coordinate_norm_bound weighted_projectors_mul_inverse a cn hx t
      have e2 : ‖p.eval (s : ℂ)‖ = ‖p.eval 0‖ := by rw [Polynomial.eq_C_of_degree_le_zero h]; simp
      rw [show -star ((s : ℂ) • Pi.single j 1 : Fin a.m → ℂ) + (s : ℂ) • Pi.single j 1 = 0 by
        ext i; by_cases e : i = j <;> simp [e], z0, e_two_zero, mul_one, ← sum_100] at e1
      rw [hp, hp, zero_smul, z0, e_two_zero, mul_one, ← sum_100, (c1 _ (product_automorphism_of_coordinates weighted_projectors_mul_inverse a _) x hx y t).2.1, norm_mul] at e2
      obtain rfl : x = y := by_contra fun c => (c2 x hx y t.1 c).ne (mul_left_cancel₀ (curve_point_vanishing_of_fiber_hypotheses x hx).1.ne' (by
        linear_combination (‖D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D x) y‖ ^ 2) * e1 - sum_100 D y * (sum_100 D x + ‖D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D x) y‖ *
          ‖D.automorphy_factor_pow_ne_zero_and_continuous (D.e2 (a.complex_linear_combination_1 ((s : ℂ) • Pi.single j 1))) x‖) * e2))
      refine eq_mul_vec_of_real_pair (show real_pair_transform_condition D (ofRealHom.mapMatrix _) x x from ?_)
      convert (show real_pair_transform_condition D (D.e2 (a.complex_linear_combination_1 ((s : ℂ) • Pi.single j 1))) x x from t) using 1
      rw [show a.complex_linear_combination_1 ((s : ℂ) • Pi.single j 1) = (s : ℂ) • block_mem_lie_algebra_iff v by
        rw [IsHypersurfacePresentation.CompactDomainData.complex_linear_combination_1, Finset.sum_eq_single j (fun i _ e => by simp [e]) (by simp), wed_100]; ext i; simp [block_mem_lie_algebra_iff], IsHypersurfacePresentation.e2, L.ad_smul_of_comm_ring, smul_pow,
        show ad D.L ℂ (block_mem_lie_algebra_iff v) = ofRealHom.mapMatrix (ad D.L ℝ v) from N.AnalyticDerivatives.ad_of_real v, ← map_pow, map_add, map_add, map_one]
      congr 1
      · congr 1; ext; simp
      · ext; simp [mul_assoc]
    have h1 := fix 1
    have h2 := fix (-1)
    simp only [add_mulVec, smul_mulVec, one_mulVec] at h1 h2
    have h3 : ad D.L ℝ x *ᵥ v = 0 := by
      rw [L.ad_mul_vec_eq_neg_swap, neg_eq_zero]; linear_combination (norm := module) (2⁻¹ : ℝ) • h2 - (2⁻¹ : ℝ) • h1
    have h4 := (P.field_range_le_of_ratios_generate hx).2.dotProduct_mulVec_pos (x := v) fun e => a.ind.ne_zero j (funext fun i =>
      Int.cast_eq_zero.1 (congrFun (wed_100.symm.trans e) i))
    rw [star_trivial, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, h3,
      mulVec_zero, smul_zero, add_zero, dotProduct_neg, L.dot_killing_mul_vec_eq_trace_2, (isNilpotent_trace_of_isNilpotent ⟨2, by
        rw [sq, ← mul_assoc, wed_100, ad_int_cast_2, ← map_mul, ← map_mul, (a.adjoint_commutator_estimate j j j).2, map_zero, zero_mul]⟩).eq_zero,
      neg_zero] at h4
    exact lt_irrefl _ h4
  have t1 : Tendsto (fun t : ℝ => ‖p.eval (2 * I * t)‖ ^ k) atTop atTop := (tendsto_pow_atTop com_109.ne').comp
    (p.tendsto_norm_atTop d (by
      simp only [norm_mul, norm_I, norm_real, mul_one]
      exact tendsto_norm_atTop_atTop.const_mul_atTop (by simp)))
  refine squeeze_zero_norm' (a := fun t : ℝ => √(C / ‖p.eval (2 * I * t)‖ ^ k)) ?_ (by
    simpa only [Real.sqrt_zero] using ((tendsto_const_nhds (x := C)).div_atTop t1).sqrt)
  filter_upwards [eventually_ge_atTop 0] with t ht
  have e := exponential_coordinate_norm_bound weighted_projectors_mul_inverse a cn hx (hy t ht)
  have symmetric_shear_conjugation := (curve_point_vanishing_of_fiber_hypotheses _ (hy t ht).1).1
  rw [show -star (Pi.single j (I * t) : Fin a.m → ℂ) + Pi.single j (I * t) = (2 * I * t) • Pi.single j 1 by
    ext i; by_cases e : i = j <;> simp [e]; ring, ← hp] at e
  refine Real.le_sqrt_of_sq_le ?_
  rw [← e, norm_div, norm_pow, div_pow, mul_pow, pow_right_comm, ← div_div]
  exact div_le_div_of_nonneg_right ((le_div_iff₀ (pow_pos symmetric_shear_conjugation k)).2 (hC _ (hy t ht).1)) (pow_nonneg (sq_nonneg _) _)

end finite_scale_index.analytic_on_complex_ball.Y
