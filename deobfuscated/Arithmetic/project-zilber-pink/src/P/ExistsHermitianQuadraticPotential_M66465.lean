import P.ExistsIntegralAdjointSeparator_M62955

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.holds_after_finite_extension.SymplecticAnalysis
open Matrix Complex Filter Topology Metric Sym_100.B finite_scale_index.holds_after_finite_extension.NaturalScalarFamilyCondition finite_scale_index.holds_after_finite_extension.completion_submodule finite_scale_index.holds_after_finite_extension.AnalyticDifferentiation_5 finite_scale_index.holds_after_finite_extension.AnalyticMap_3 SiegelGeometry.holds_for_admissible_forms is_admissible_matrix.holds_for_admissible_forms

variable {n : ℕ} {L : IntegralLieBracket n}

lemma adjoint_reflection_mul_eq_neg {y : complex_coordinate_condition n ℝ} (h : y ∈ homogeneous_system_of_integral_extension L) : (1 + (2 : ℝ) • ad L ℝ y ^ 2) * ad L ℝ y = -ad L ℝ y := by
  rw [add_mul, one_mul, Matrix.smul_mul, ← pow_succ, h.1]
  module
lemma adjoint_quadratic_is_involution {y : complex_coordinate_condition n ℝ} (h : y ∈ homogeneous_system_of_integral_extension L) : (1 + (2 : ℝ) • ad L ℝ y ^ 2) * (1 + (2 : ℝ) • ad L ℝ y ^ 2) = 1 := by
  have e : (1 + (2 : ℝ) • ad L ℝ y ^ 2) * ad L ℝ y ^ 2 = -ad L ℝ y ^ 2 :=
    (congrArg _ (pow_two _)).trans (by rw [← mul_assoc, adjoint_reflection_mul_eq_neg h, neg_mul, pow_two])
  rw [mul_add, mul_one, Matrix.mul_smul, e, smul_neg, add_neg_cancel_right]

lemma exists_hermitian_quadratic_potential (L : IntegralLieBracket n) (P Q : transform_compatible n ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ (y : complex_coordinate_condition n ℝ) (i j : Fin n),
    |(P * (1 + (2 : ℝ) • ad L ℝ y ^ 2) * Q : transform_compatible n ℝ) i j| ≤ C * (1 + ‖y‖ ^ 2) := by
  obtain ⟨C, C0, h⟩ := smooth_bilinear_compact_bound (W := Fin n → Fin n → ℝ) (((LinearMap.mul ℝ (transform_compatible n ℝ)).compl₁₂
    (LinearMap.mulLeft ℝ P ∘ₗ matrix_to_derivation_polynomial L ℝ) (LinearMap.mulRight ℝ Q ∘ₗ matrix_to_derivation_polynomial L ℝ)).compr₂ (ofLinearEquiv ℝ).symm.toLinearMap)
  have en : ∀ (M : transform_compatible n ℝ) i j, |M i j| ≤ ‖of.symm M‖ := fun M i j =>
    (norm_le_pi_norm (of.symm M i) j).trans (norm_le_pi_norm (of.symm M) i)
  refine ⟨‖of.symm (P * Q)‖ + 2 * C, by positivity, fun y i j => ?_⟩
  have a := (en (P * ad L ℝ y * (ad L ℝ y * Q)) i j).trans (h y y)
  have b := en (P * Q) i j
  rw [mul_add, add_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul, pow_two, ← mul_assoc, mul_assoc _ _ Q,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_two]
  nlinarith [mul_nonneg (norm_nonneg (of.symm (P * Q))) (sq_nonneg ‖y‖)]

theorem finite_criterion_of_specialization (u1 : dedekind_valuation_condition_1) : continuity_of_analytic_extension := by
  intro exists_scalar_matrix D c M a ρ LocalConjugateCompatibility IsTerm h₁ h₂ exists_iterate_stable_prime_subset
  have adjoint_intertwining_eq : ∀ v ∈ c.Ω, matrix_regular_at ℝ (fun v => ad D.L ℝ (c.pt v)) v := fun v h => .ad D.L (c.ana_103.1 v h)
  have dl : ∀ (Λ : complex_coordinate_condition D.n ℝ →ₗ[ℝ] transform_compatible D.n ℝ), ∀ v ∈ c.Ω, ∀ w,
      matrix_directional_derivative ℝ (fun v => Λ (c.pt v)) v w = Λ (fderiv ℝ c.pt v w) := fun Λ v h w => Matrix.ext fun i j =>
    congrArg (· w) ((LinearMap.toContinuousLinearMap (entryLinearMap ℝ ℝ i j ∘ₗ Λ)).hasFDerivAt.comp v
      (c.ana_103.1 v h).differentiableAt.hasFDerivAt).fderiv
  refine ⟨⟨ρ, fun v => (2 : ℝ) • ad D.L ℝ (c.pt v), fun v => D.exists_exponential_summability (c.pt v), ⟨fun i j v h => (adjoint_intertwining_eq v h).smul 2 i j,
    fun i j v h => ((matrix_regular_at.const _).mul ((matrix_regular_at.const 1).add ((adjoint_intertwining_eq v h).sq_le_sum_norm_pow_sq.smul 2))).exi_106 i j⟩,
    fun v h => ⟨(mem_homogeneous_system_of_mem_domain (c.bij.1 v h).1).2, fun w => ?_⟩, fun γ v h => ?_, fun β hβ m => ?_⟩,
    fun γ => (exists_iterate_stable_prime_subset.1 γ 0).2, fun _ => rfl⟩
  · have y := mem_homogeneous_system_of_mem_domain (c.bij.1 v h).1
    have p : fderiv ℝ c.pt v w ∈ Lie.pp D.L (c.pt v) := mem_pp_iff.2 (by
      have := c.cr v h (I • w)
      rwa [c.cr v h w, mulVec_neg, neg_neg, smul_smul, I_mul_I, neg_one_smul, map_neg, eq_comm] at this)
    have e1 := ((u1 ℝ _ c.Ω).1 _ _ _ (fun v => ((-2 : ℝ) • scaled_mul_mem_filtration D.L ℝ) * ad D.L ℝ (c.pt v)) (fun v => ad D.L ℝ (c.pt v))
      (fun i j v h => (matrix_regular_at.const _).mul (adjoint_intertwining_eq v h) i j) fun i j v h => adjoint_intertwining_eq v h i j).2 v h w
    rw [show matrix_directional_derivative ℝ (fun v => ad D.L ℝ (c.pt v)) v w = ad D.L ℝ _ from dl (matrix_to_derivation_polynomial D.L ℝ) v h w,
      show matrix_directional_derivative ℝ (fun v => ((-2 : ℝ) • scaled_mul_mem_filtration D.L ℝ) * ad D.L ℝ (c.pt v)) v w = ((-2 : ℝ) • scaled_mul_mem_filtration D.L ℝ) * ad D.L ℝ _ from
        dl (LinearMap.mulLeft ℝ _ ∘ₗ matrix_to_derivation_polynomial D.L ℝ) v h w] at e1
    have e2 : matrix_directional_derivative ℝ (fun v => D.exists_exponential_summability (c.pt v)) v w =
        matrix_directional_derivative ℝ (fun v => ((-2 : ℝ) • scaled_mul_mem_filtration D.L ℝ) * ad D.L ℝ (c.pt v) * ad D.L ℝ (c.pt v)) v w := by
      rw [show (fun v => D.exists_exponential_summability (c.pt v)) = fun v => -scaled_mul_mem_filtration D.L ℝ + ((-2 : ℝ) • scaled_mul_mem_filtration D.L ℝ) * ad D.L ℝ (c.pt v) *
        ad D.L ℝ (c.pt v) from funext fun v => by
          rw [IsHypersurfacePresentation.exists_exponential_summability, mul_add, mul_one, Matrix.mul_smul, pow_two, mul_assoc, Matrix.smul_mul, neg_add, neg_smul]]
      exact Matrix.ext fun i j => DFunLike.congr_fun (fderiv_const_add (𝕜 := ℝ) (x := v) (f := fun v =>
        ((-2 : ℝ) • scaled_mul_mem_filtration D.L ℝ * ad D.L ℝ (c.pt v) * ad D.L ℝ (c.pt v) : transform_compatible D.n ℝ) i j) ((-scaled_mul_mem_filtration D.L ℝ) i j)) w
    have spe_100 : matrix_directional_derivative ℝ (fun v => (2 : ℝ) • ad D.L ℝ (c.pt v)) v (I • w) = (2 : ℝ) • matrix_to_derivation_polynomial D.L ℝ _ :=
      dl ((2 : ℝ) • matrix_to_derivation_polynomial D.L ℝ) v h (I • w)
    refine (e2.trans e1).trans (Eq.trans ?_ (congrArg (D.exists_exponential_summability (c.pt v) * ·) spe_100).symm)
    rw [c.cr v h, map_neg, ← ad_eq_structure_matrix, ad_mul_vec_eq_commutator, IsHypersurfacePresentation.exists_exponential_summability, Matrix.mul_smul, neg_mul_neg, mul_assoc (scaled_mul_mem_filtration D.L ℝ), mul_sub,
      ← mul_assoc _ (ad D.L ℝ (c.pt v)), adjoint_reflection_mul_eq_neg y, ← mul_assoc _ (ad D.L ℝ (fderiv ℝ c.pt v w)), involution_anticommutes_ad y p, neg_mul (_ * _),
      mul_assoc (ad D.L ℝ (fderiv ℝ c.pt v w)), adjoint_reflection_mul_eq_neg y]
    simp only [mul_sub, mul_neg, neg_mul, Matrix.smul_mul, mul_assoc]
    module
  · have g := admissible_of_mem_level γ.2
    rw [act_on_analytic_coordinates_eq γ h]
    change (projective_line_zero_count (ρ γ))ᵀ * D.exists_exponential_summability (c.pt (a γ v)) * projective_line_zero_count (ρ γ) = D.exists_exponential_summability (c.pt v)
    rw [(exists_iterate_stable_prime_subset.1 γ v).1, (exists_iterate_stable_prime_subset.1 γ v).2, (c.bij.2 _ (matrix_action_mem_of_maps_le g (c.bij.1 v h).1)).2.1]
    change (exists_congruent_lift_of_small_coordinates ℝ γ.1)ᵀ * -(scaled_mul_mem_filtration D.L ℝ * (1 + (2 : ℝ) • ad D.L ℝ (exists_congruent_lift_of_small_coordinates ℝ γ.1 *ᵥ c.pt v) ^ 2)) * exists_congruent_lift_of_small_coordinates ℝ γ.1 = _
    rw [mul_neg, neg_mul, ← mul_assoc, mul_assoc _ _ (exists_congruent_lift_of_small_coordinates ℝ γ.1), add_mul, Matrix.smul_mul,
      ← (SemiconjBy.pow_right (mul_ad_eq_ad_mul g (c.pt v)) 2).eq, one_mul, mul_add, Matrix.mul_smul, ← mul_assoc, transpose_mul_form_mul_eq_1 g, IsHypersurfacePresentation.exists_exponential_summability,
      mul_add, mul_one, Matrix.mul_smul]
  · obtain ⟨C, k, h⟩ := exists_scalar_matrix D (fun u => c.pt (β u)) (fun u hu => (c.bij.1 _ (m hu)).1)
      (AnalyticOnNhd.congr exists_finite_valuation_neighborhood (fun u hu => (polynomial_expression_bound_map_of_monomials c.B.mulVecLin _).comp (hβ u hu)) fun u hu => (lower_right_block c (m hu)).symm)
    obtain ⟨A, exists_preimage_of_mem_degree_zero, hA⟩ := exists_hermitian_quadratic_potential D.L (-scaled_mul_mem_filtration D.L ℝ) 1
    obtain ⟨B, constantZero_1, hB⟩ := exists_hermitian_quadratic_potential D.L (-1) (scaled_mul_mem_filtration D.L ℝ)⁻¹
    refine ⟨(A + B) * (1 + C ^ 2), k * 2, fun u hu i j => ?_⟩
    have y := mem_homogeneous_system_of_mem_domain (c.bij.1 _ (m hu)).1
    have b : 1 + ‖c.pt (β u)‖ ^ 2 ≤ (1 + C ^ 2) * exists_integral_lift_of_integer u ^ (k * 2) := by
      rw [add_mul, one_mul, pow_mul, ← mul_pow]
      exact add_le_add (one_le_pow₀ (one_le_pow₀ (one_le_log_norm_discr_sum hu))) (pow_le_pow_left₀ (norm_nonneg _) (h u hu) 2)
    change |D.exists_exponential_summability (c.pt (β u)) i j| ≤ _ ∧ |(D.exists_exponential_summability (c.pt (β u)))⁻¹ i j| ≤ _
    rw [inv_eq_left_inv (B := -1 * (1 + (2 : ℝ) • ad D.L ℝ (c.pt (β u)) ^ 2) * (scaled_mul_mem_filtration D.L ℝ)⁻¹) (by
      rw [IsHypersurfacePresentation.exists_exponential_summability, neg_one_mul, neg_mul, neg_mul_neg, mul_assoc, nonsing_inv_mul_cancel_left _ _ (killing_det_ne_zero D.mem).isUnit,
        adjoint_quadratic_is_involution y]), IsHypersurfacePresentation.exists_exponential_summability, ← neg_mul, ← mul_one (-scaled_mul_mem_filtration D.L ℝ * _), mul_assoc (A + B)]
    exact ⟨(hA _ i j).trans (mul_le_mul (by linarith) b (by positivity) (by positivity)),
      (hB _ i j).trans (mul_le_mul (by linarith) b (by positivity) (by positivity))⟩

variable {D : IsHypersurfacePresentation} {U : RootCorootAxioms D.n} {x y : complex_coordinate_condition D.n ℝ}

lemma ad_stable_of_generators (h : ∀ u ∈ U, ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field u ∈ derivation_residue_set U) : ∀ u ∈ derivation_residue_set U, ad D.L ℝ y *ᵥ u ∈ derivation_residue_set U := fun _ hu =>
  (Submodule.span_le (p := (derivation_residue_set U).comap (ad D.L ℝ y).mulVecLin)).2 (by rintro _ ⟨u, hu, rfl⟩; exact h u hu) hu

lemma lie_subspace_compatible_of_mem (h : D.lie_subspace_compatible U y) (hx : x ∈ D.analytic_sequence_of_auxiliary_hypotheses U y) : D.lie_subspace_compatible U x := ⟨hx.1, h.2.1, fun u hu => by
  have : ad D.L ℝ (cartier_operator_of_perfect_field u) *ᵥ (x - y) ∈ derivation_residue_set U := ad_stable_of_generators (fun w hw => Submodule.subset_span ⟨_, h.2.1 u hu w hw, funext fun i => by
    simp [cartier_operator_of_perfect_field, ad, mulVec, dotProduct, Matrix.sum_apply]⟩) _ hx.2
  rw [mulVec_sub, ad_mul_vec_eq_neg_swap _ x, ad_mul_vec_eq_neg_swap _ y] at this
  simpa using sub_mem (h.2.2 u hu) this⟩

lemma sandwiched_adjoint_mem (hy : y ∈ D.X) (h : D.lie_subspace_compatible U x) : D.dyadic_quadratic_valuation_bound U y ≤ D.dyadic_quadratic_valuation_bound U x := by
  refine Nat.div_le_div_right (LinearMap.finrank_le_finrank_of_injective (f := (ad D.L ℝ x).mulVecLin.restrict
    (p := derivation_residue_set U ⊓ D.pp y) (q := derivation_residue_set U ⊓ D.pp x) fun u hu => ⟨ad_stable_of_generators h.2.2 u hu.1, u, rfl⟩)
    ((injective_iff_map_eq_zero _).2 fun ⟨u, _, w, e⟩ z => Subtype.ext (by_contra fun (u0 : u ≠ 0) => ?_)))
  have z : ad D.L ℝ x *ᵥ u = 0 := congrArg Subtype.val z
  have a : 0 < u ⬝ᵥ _ *ᵥ u := (mem_homogeneous_system_of_mem_domain h.1).2.dotProduct_mulVec_pos u0
  have b : 0 < u ⬝ᵥ _ *ᵥ u := (mem_homogeneous_system_of_mem_domain hy).2.dotProduct_mulVec_pos u0
  have t : (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) *ᵥ u = -u := by
    rw [← e, mulVecLin_apply, mulVec_mulVec, adjoint_reflection_mul_eq_neg (mem_homogeneous_system_of_mem_domain hy), neg_mulVec]
  rw [neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, z, mulVec_zero, smul_zero,
    add_zero, dotProduct_neg] at a
  rw [neg_mulVec, ← mulVec_mulVec, t, mulVec_neg, neg_neg] at b
  linarith

theorem bounded_algebraic_integer_of_matrix_bounds (analytic_condition_of_graded_generators : differential_continuity_condition_36) : adjoint_span_continuation_condition := by
  intro D U y t₀ analytic_at_orbit_coordinates h₀ exists_spanning_field_generators ev
  obtain ⟨c, -⟩ := analytic_condition_of_graded_generators D
  obtain ⟨F, -, hF⟩ := left c
  have a1 := (differentiableOn_pi.2 analytic_at_orbit_coordinates.1).analyticOnNhd isOpen_ball
  have a2 : AnalyticOnNhd ℝ y (ball 0 1) := AnalyticOnNhd.congr isOpen_ball
    (fun t ht => (c.ana_103.1 _ (c.bij.2 _ (analytic_at_orbit_coordinates.2.1 t ht)).1).comp_of_eq ((polynomial_expression_bound_map_of_monomials F _).comp (a1 t ht)).restrictScalars
      (hF _ (analytic_at_orbit_coordinates.2.1 t ht))) fun t ht => (congrArg c.pt (hF _ (analytic_at_orbit_coordinates.2.1 t ht))).trans (c.bij.2 _ (analytic_at_orbit_coordinates.2.1 t ht)).2.1
  have w : ∀ t ∈ ball (0 : ℂ) 1, y t - y t₀ ∈ derivation_residue_set U := fun t ht =>
    (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun φ hφ =>
      AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (𝕜 := ℝ) (f := fun t => φ (y t - y t₀))
        (fun t ht => (polynomial_expression_bound_map_of_monomials φ _).comp ((a2 t ht).sub analyticAt_const)) (convex_ball _ _).isPreconnected h₀
        (ev.mono fun t ht => (Submodule.mem_dualAnnihilator _).1 hφ _ ht.2) ht
  have z := mem_ball_self (x := (0 : ℂ)) one_pos
  have n0 := lie_subspace_compatible_of_mem exists_spanning_field_generators ⟨analytic_at_orbit_coordinates.2.1 0 z, w 0 z⟩
  exact ⟨n0, (sandwiched_adjoint_mem n0.1 exists_spanning_field_generators).antisymm (sandwiched_adjoint_mem exists_spanning_field_generators.1 n0), fun t ht => ⟨analytic_at_orbit_coordinates.2.1 t ht, by
    simpa using sub_mem (w t ht) (w 0 z)⟩⟩

end finite_scale_index.holds_after_finite_extension.SymplecticAnalysis
