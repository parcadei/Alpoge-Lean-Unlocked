import P.ContDiffClmApplyOfContDiff_M71532
import P.ExistsNsmulMemLatticeSpan_M11612

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.block_matrix_data
open Matrix RankedValueSpace RankedValueSpace.K RankedValueSpace.A RankedValueSpace.BoundedLieFiltration IsHypersurfacePresentation
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses permutation_support_condition FiniteComparisonData PolynomialListBounds)

theorem matrix_compatibility_of_equivariant_maps {n : ℕ} {R R' A : Type} [CommRing R] [CommRing R'] [CommRing A] {x : R →+* A} {x' : R' →+* A} {φ φ' σ} {G G'} {Γ : transform_compatible n A}
    (h : x.comp φ = RingHom.comp σ x) (h' : x'.comp φ' = σ.comp x') (c : com_120 σ (G.map x) (G'.map x') Γ) (j : ℕ) :
    (twisted_matrix_product φ' G' j).map x' * Γ = Γ.map (σ ^ j : A →+* A) * (twisted_matrix_product φ G j).map x := by
  induction j with
  | zero => simp [twisted_matrix_product, supported_monomial_degree_bound]
  | succ j ih =>
    have u : ∀ g : transform_compatible n R, (g.map φ).map x = (g.map x).map σ := fun g => Matrix.ext fun i j => RingHom.congr_fun h _
    have u' : ∀ g : transform_compatible n R', (g.map φ').map x' = (g.map x').map σ := fun g => Matrix.ext fun i j => RingHom.congr_fun h' _
    rw [twisted_matrix_product, twisted_matrix_product, Matrix.map_mul, Matrix.map_mul, u, u', mul_assoc, c, ← mul_assoc, ← Matrix.map_mul, ih, Matrix.map_mul, mul_assoc, pow_succ']
    rfl
variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D 𝒞 p} {L N d k : ℕ} {α β : transform_compatible D.n ℚ} {y y' : complex_coordinate_condition D.n ℝ} {E E' : OrthogonalTripotentDecomposition e}
  {κ κ' : transform_compatible D.n (EventuallyRingHom p)}
theorem exists_coprime_multiplier (h : WeightedPullbackData D D (d * p ^ k) α) (c : d.Coprime p) (u : ∀ q, CartierOperator q 1 (skew_adjoint_of_hermitian_contraction p α)) (u' : ∀ q, CartierOperator q 1 (skew_adjoint_of_hermitian_contraction p α⁻¹)) : WeightedPullbackData D D (p ^ k) α := by
  have t : ∀ α : transform_compatible D.n ℚ, (∃ A, multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le A = ((d * p ^ k : ℕ) : ℚ) • α) → (∀ q, CartierOperator q 1 (skew_adjoint_of_hermitian_contraction p α)) → ∃ A, multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le A = ((p ^ k : ℕ) : ℚ) • α :=
    fun α ⟨A, e⟩ i => is_integral_adjoin_iff_monic_eval_eq_zero.1 fun a b => Nat.eq_one_iff_not_exists_prime_dvd.2 fun l pl ld => by
    by_cases z : l = p
    · have e' : (p ^ k : ℕ) * α a b = Rat.divInt (A a b) d := by
        rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast (Nat.pos_of_mul_pos_left (height_constant_parameter_rank_nonneg c)).ne'), mul_comm, ← mul_assoc]
        exact_mod_cast (congrFun₂ e a b).symm
      exact pl.ne_one (Nat.eq_one_of_dvd_coprimes c (ld.trans (Int.natCast_dvd_natCast.1 (e' ▸ Rat.den_dvd _ _))) (z ▸ dvd_rfl))
    · refine not_dvd_den_of_padic_norm_le_one (q := ⟨⟨l, pl⟩, z⟩) ?_ ld
      rw [Rat.cast_mul, norm_mul, Rat.cast_natCast]
      exact mul_le_one₀ (padic_inv_norm_le_of_dvd _ _) (norm_nonneg _) (i _ a b)
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := weighted_pullback_self_iff.1 h
  exact weighted_pullback_self_iff.2 ⟨pow_pos prod_vars_is_homogeneous.pos k, h1, h2, h3, t _ h4 u, t _ h5 u'⟩
theorem homogeneous_relation_matrix {a : e.w.V} (h : IsUnit a) : 1 ≤ e.v.ν a.1 := by
  obtain ⟨u, h⟩ := h.exists_right_inv
  have := congrArg (fun z : e.w.V => e.v.ν z.1) h
  simp only [MulMemClass.coe_mul, map_mul, OneMemClass.coe_one, map_one] at this
  exact this ▸ mul_le_of_le_one_right (e.v.ν.nonneg _) ((e.valuation_le_pow_of_mem_pow _).1 u.2)
theorem exists_evaluation_multiplier {a : OrthogonalParitySystem e L} {ξ} (h : a.power_series_evaluation_condition ξ y E) (h' : a.power_series_evaluation_condition ξ y' E') : ∃ γ ∈ D.norm_kronecker_eq_mul L, E' * intermediate_field_of_polynomial_hypotheses (inv_height_bound_iff_mul_mem γ) = E :=
  let ⟨γ, g, _, u⟩ := ((a.fr _ _ _ h).2.2 _ _).1 h'; ⟨γ, g, complex_matrix_eq_int_cast γ ▸ u⟩
theorem det_eq_weight_two_minor {A : Type} [CommRing A] (G : transform_compatible e.s.N A) : exists_open_root_multiplicity_bound e.H e.μ G = (of fun i j : {c // e.s.w c = 2} => G i.1 j.1).det :=
  det_submatrix_equiv_self (Equiv.subtypeEquivRight fun i => by
    have := e.hH.2.2 i
    rw [Fin.ext_iff]
    show _ ↔ _ = 2
    omega) (of fun i j : {c // e.s.w c = 2} => G i.1 j.1)
theorem power_image_mem_subgroup (N : ℕ) : skew_adjoint_of_hermitian_contraction p (e.δ ^ N) ∈ exists_subgroup_matrix_decomposition D p 3 := by
  induction N with
  | zero => rw [pow_zero, endpoint_order_one]; exact one_mem_matrix_set
  | succ N u => rw [pow_succ, local_matrix_map_mul]; exact mul_mem_matrix_set u (e.weighted_monomial_mem.prime_power_move_estimate.1.elim fun _ h => projection_mem_subgroup h e.weighted_monomial_mem.prime_power_move_estimate.2.2.1)
theorem pow_fixes_base_point (N : ℕ) : trdeg_of_independent_coordinate_polynomials (e.δ ^ N) D.y₀ = D.y₀ := by
  induction N with
  | zero => exact trace_one_ne_zero_of_finite_extension _
  | succ N u => rw [pow_succ, action_iff_mul_action, fixes_residue_of_fixes_generators e.weighted_monomial_mem.prime_power_move_estimate.2.1, u]
variable (e) in
abbrev exists_bounded_integer_scaling : e.W →+* ℂ := e.w.V.subtype.comp e.ι
theorem scaling_map_endomorphism_pow (n : ℕ) (w) : exists_bounded_integer_scaling e ((e.valuation_ring_endomorphism ^ n) w) = (e.v.σ.toRingHom ^ n) (exists_bounded_integer_scaling e w) :=
  RingHom.congr_fun (comp_pow_eq_pow_comp (x := exists_bounded_integer_scaling e) (φ := e.valuation_ring_endomorphism) (σ := e.v.σ.toRingHom) (RingHom.ext fun w => e.hK.1 w.1) n) w
section
variable {a a' : OrthogonalParitySystem e L} {ξ coordinate_values Γ}
theorem eq_of_scaled_intertwining (not_countable_image_ball : finite_scale_index.E.UnitRatioConditions D) (o : a.power_series_evaluation_condition ξ y E) (h : (p : ℂ) ^ k • (E * intermediate_field_of_polynomial_hypotheses α) = (p : ℂ) ^ k • (E * intermediate_field_of_polynomial_hypotheses β)) : α = β := by
  refine sub_eq_zero.1 (Matrix.ext fun i j => congrFun (not_countable_image_ball (fun i => (α - β) i j) fun y' m => funext fun r => ?_) i)
  have := ((a.fr _ _ _ o).2.1.2.2.1 (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field fun i => (α - β) i j))).1 (funext fun r => by
    simpa [mulVec, dotProduct, mul_apply, block_mem_lie_algebra_iff, cartier_operator_of_perfect_field, mul_sub, sub_eq_zero] using congrFun₂ (smul_right_injective _ (ad_sq_sub_two_i_smul_ad_eq_zero (K := ℂ) (p := p) k) h) r j) y' m
  rw [complex_structure_intertwine, finite_scale_index.L.ad_complexification] at this
  exact Complex.ofReal_eq_zero.1 ((Complex.ofRealHom.map_mulVec _ _ r).trans (congrFun this r))
theorem pow_ratio_bounds_of_mul_eq (not_countable_image_ball : finite_scale_index.E.UnitRatioConditions D) (t : IndicatorDecomposition e N a a' κ α y ξ coordinate_values Γ) (t' : IndicatorDecomposition e N a a' κ' β y' ξ coordinate_values Γ) (o : permutation_support_condition e.w D β) : permutation_support_condition e.w D α := by
  obtain ⟨-, -, E, E', u, u', t⟩ := t
  obtain ⟨h, -, F, F', v, v', t'⟩ := t'
  obtain ⟨γ, g, rfl⟩ := exists_evaluation_multiplier u v
  obtain ⟨γ', g', rfl⟩ := exists_evaluation_multiplier v' u'
  rw [eq_of_scaled_intertwining (α := α) (β := inv_height_bound_iff_mul_mem γ' * β * inv_height_bound_iff_mul_mem γ) (k := 2 * N) not_countable_image_ball u' (by
    rw [t, ← Matrix.mul_assoc, ← t', matrix_lift_mul_2, matrix_lift_mul_2, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc])]
  exact permutation_support_mul (exists_intertwining_congruence_element g) (permutation_support_mul h (support_of_intertwining ⟨1, Nat.coprime_one_left p, exists_intertwining_congruence_element g'⟩) o) (support_of_intertwining ⟨1, Nat.coprime_one_left p, exists_intertwining_congruence_element g⟩)
variable (exists_bounded_degree_coefficients : automorphic_norm_condition_1) {φ : a.R →+* a.R} (l : integral_matrix_polynomial_bound.Lift a φ) {x : a.R →+* e.W}
include exists_bounded_degree_coefficients l
theorem orthogonal_relation_expansion (K : MonotoneOrbitBounds.PrimeAdicLiftingHypotheses p e.H e.μ ⊤) (m : a ∈ e.𝒜 L) (f : integral_matrix_polynomial_bound.RingBifiltration (e.Φ a φ)) (h : ∀ G, transform_compatible_at e a e.valuation_ring_endomorphism x G → RingBifiltration e.H e.μ G) :
    x.comp φ = e.valuation_ring_endomorphism.comp x ∧ transform_compatible_at e a e.valuation_ring_endomorphism x ((e.Φ a φ).map x) := by
  obtain ⟨-, P, -, h_loc_12472, -⟩ := exists_bounded_degree_coefficients.2 p e.toLoc
  have o := MonotoneOrbitBounds.affine_relations_of_lift e m l
  have d := MonotoneOrbitBounds.exists_adic_divided_powers K.hp.1 K.hp.2 P
  have q := MonotoneOrbitBounds.analytic_matrix_bounds_of_lifts (x := x) l h_loc_12472
  obtain ⟨⟨Y, t, -⟩, -⟩ := K.ty _ _ _ o _ _ _ _ _ d q
  obtain ⟨g, integral_projection_criterion, eg⟩ := o.wn
  have r := K.eq_of_coefficient_map_eq o d q t (ring_bifiltration_of_mul_right (induced_homology_map (image_kernel_factorizations.1 f) x) (by
    rw [show e.Φ a φ = _ from eg, Matrix.map_mul, map_canonical_polynomial, det_mul, bounded_bilinear_relation_complexity, det_diagonal]
    exact (IsRegular.prod fun _ _ => P.1.pow _).mul (analytic_at_det_of_entries (map_aeval_matrix integral_projection_criterion x)).isRegular) (h _ ⟨φ, l, Y, t, rfl⟩))
  exact ⟨r, φ, l, 1, r ▸ K.tendsto_of_flat_valuation_transfer o d _, (one_mul _).symm⟩
theorem exists_analytic_auxiliary_set (h : x.comp φ = e.valuation_ring_endomorphism.comp x) : ∃ n, 0 < n ∧ ∀ r, (e.valuation_ring_endomorphism ^ n) (x r) = x r := by
  obtain ⟨-, P, -, -, exists_uniform_bound_of_bounded_displacement, -⟩ := exists_bounded_degree_coefficients.2 p e.toLoc
  obtain ⟨f, exists_unique_adic_variable_lift, -⟩ := a.exists_unique_adic_variable_lift
  obtain ⟨n, n0, u⟩ := exists_common_period_mod_ideal _ (differential_lie_comparison_reindex p e.W) f exists_unique_adic_variable_lift x (SelfAdjointLieProjection.witt_lift_of_coordinate_congruence x) e.valuation_ring_endomorphism (SelfAdjointLieProjection.witt_lift_of_coordinate_congruence _) fun w => by
    obtain ⟨b, hb, l⟩ := (e.hK.2 w.1.1).1 w.1.2 1 one_pos
    obtain ⟨n, n0, hn⟩ := exists_period_of_cyclotomic_closure e.v.σ.toRingHom prod_vars_is_homogeneous hb
    have ν : ∀ n c, e.v.ν ((e.v.σ.toRingHom ^ n) c) = e.v.ν c := fun n => by
      induction n with
      | zero => exact fun _ => rfl
      | succ n u => exact fun c => pow_succ e.v.σ.toRingHom n ▸ (u _).trans (e.v.fr c).1
    refine ⟨n, n0, by_contra fun k => (homogeneous_relation_matrix ((is_unit_of_not_dvd P (exists_nonarchimedean_approximation exists_bounded_degree_coefficients _).2.2.1 (mt Ideal.mem_span_singleton.2 k)).map e.ι)).not_gt ?_⟩
    show e.v.ν (exists_bounded_integer_scaling e _) < 1
    rw [map_sub, scaling_map_endomorphism_pow, ← sub_add_sub_cancel _ b]
    nth_rw 1 [← hn]
    exact (e.v.nonarchimedean_sum_le_one_mul _ _).trans_lt (max_lt (by rwa [← map_sub, ν]) (by rwa [e.v.ν.map_sub]))
  have := P.2
  exact ⟨n, n0, RingHom.congr_fun (eq_of_coefficient_map_eq prod_vars_is_homogeneous exists_uniform_bound_of_bounded_displacement l (x := (e.valuation_ring_endomorphism ^ n).comp x) (by
    rw [RingHom.comp_assoc, h, ← RingHom.comp_assoc, ← RingHom.comp_assoc, ← RingHom.mul_def, ← RingHom.mul_def, pow_mul_comm']) h
    fun r => Ideal.mem_span_singleton.1 (u r))⟩
end
variable {a a' : OrthogonalParitySystem e 3} {φ : a.R →+* a.R} (h3 : 3 < p) (hδ : WeightedPullbackData D D p e.δ ∧ permutation_support_condition e.w D e.δ) (m : a ∈ e.𝒜 3) (l : integral_matrix_polynomial_bound.Lift a φ)
  (f : integral_matrix_polynomial_bound.RingBifiltration (e.Φ a φ))
include h3 hδ m l f
theorem iterated_finite_family_bound (o : Prop) (c : d.Coprime p) (N : ℕ) : ∀ x β E, (o → WeightedPullbackData D D d β) → a.power_series_evaluation_condition x (trdeg_of_independent_coordinate_polynomials β D.y₀) E → ∃ α β' E', WeightedPullbackData D D (p ^ N) α ∧
    skew_adjoint_of_hermitian_contraction p α ∈ exists_subgroup_matrix_decomposition D p 3 ∧ (o → WeightedPullbackData D D d β') ∧ α * β = β' * e.δ ^ N ∧ a.power_series_evaluation_condition (x.comp (φ ^ N)) (trdeg_of_independent_coordinate_polynomials α (trdeg_of_independent_coordinate_polynomials β D.y₀)) E' ∧
    (p : ℂ) ^ N • (E' * intermediate_field_of_polynomial_hypotheses α) = ((twisted_matrix_product φ (e.Φ a φ) N).map x).map e.w.V.subtype * E := by
  induction N with
  | zero => exact fun x β E h u => ⟨1, β, E, orbit_approximation_even_scale, pow_zero e.δ ▸ power_image_mem_subgroup 0, h, by simp, by rwa [trace_one_ne_zero_of_finite_extension], by
      rw [twisted_matrix_product, supported_monomial_degree_bound, supported_monomial_degree_bound, transform_single_one, pow_zero, one_smul, Matrix.mul_one, Matrix.one_mul]⟩
  | succ N ih =>
    intro x β E h u
    obtain ⟨γ, g, β₁, h₁, r, F, F', v, v', w⟩ : ∃ γ ∈ D.norm_kronecker_eq_mul 3, ∃ β', (o → WeightedPullbackData D D d β') ∧ e.δ * inv_height_bound_iff_mul_mem γ * β = β' * e.δ ∧
        integral_matrix_polynomial_bound.EtaleSolution a a p φ (e.Φ a φ) (e.δ * inv_height_bound_iff_mul_mem γ) x (trdeg_of_independent_coordinate_polynomials β D.y₀) := by
      by_cases n : o
      · obtain ⟨γ, g, β', k⟩ := e.integral_matrix_bound_data.exists_finite_span_of_integral_generators a m φ d β x E l f c (h n) u
        exact ⟨γ, g, β', fun _ => k.1, k.2⟩
      · obtain ⟨γ, g, -, k⟩ := e.integral_matrix_bound_data.ord a m φ l f x _ E u
        exact ⟨γ, g, e.δ * inv_height_bound_iff_mul_mem γ * β * e.δ⁻¹, fun z => (n z).elim, by rw [mul_assoc _ _ e.δ, inv_mul_of_weighted_pullback hδ.1, mul_one], k⟩
    obtain rfl := power_series_evaluation_unique h3 dvd_rfl v u
    have t : trdeg_of_independent_coordinate_polynomials (e.δ * inv_height_bound_iff_mul_mem γ) (trdeg_of_independent_coordinate_polynomials β D.y₀) = trdeg_of_independent_coordinate_polynomials β₁ D.y₀ := by rw [← action_iff_mul_action, r, action_iff_mul_action, fixes_residue_of_fixes_generators e.weighted_monomial_mem.prime_power_move_estimate.2.1]
    obtain ⟨α, β', E', a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack⟩ := ih _ β₁ F' h₁ (t ▸ v')
    refine ⟨α * (e.δ * inv_height_bound_iff_mul_mem γ), β', E', by simpa only [pow_succ, mul_one] using weighted_pullback_comp a1 (weighted_pullback_comp hδ.1 (exists_intertwining_congruence_element g)), by
      rw [local_matrix_map_mul, local_matrix_map_mul]; exact mul_mem_matrix_set a2 (mul_mem_matrix_set (pow_one e.δ ▸ power_image_mem_subgroup 1) (mem_third_level_of_subspace_divisor h3 (adjoint_mem_divisor_data g))), a3,
      by rw [mul_assoc, r, ← mul_assoc, le_one_sub_inv_mul, mul_assoc, pow_succ], by rwa [action_iff_mul_action, t, pow_succ'], ?_⟩
    rw [matrix_lift_mul_2, pow_succ', mul_smul, ← Matrix.mul_assoc, ← Matrix.smul_mul, iterate_ack_le_higher_ack, Matrix.mul_assoc, ← Matrix.mul_smul, w, twisted_matrix_product,
      Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc]
    rfl
omit h3 hδ m l f in
theorem map_eval_correspondence_inl (G : transform_compatible e.s.N a.R) {ξ} {coordinate_values : a'.R →+* e.w.V} {Γ} : (G.map fun r => .X (.inl r)).map (eval_correspondence e.ι ξ coordinate_values Γ) = G.map ξ :=
  Matrix.ext fun _ _ => eval_correspondence_left_variable ..
theorem congruence_polynomial_substitution {ξ coordinate_values Γ} (g : matrix_congruent_at_level 3 κ (skew_adjoint_of_hermitian_contraction p 1)) (o : WeightReflectionOrbit e N α y) (t : IndicatorDecomposition e N a a' κ α y ξ coordinate_values Γ) : AffineLieMorphism k (PolynomialListBounds e.w D 3 N False 1) MvPolynomial.C
    (fun r => .X (.inl ((φ ^ N) r))) (fun r => .X (.inr (.inl r))) ((p : RankedValueSpace.Bou_100 e a a') ^ N • (twisted_matrix_product φ (e.Φ a φ) N).map fun r => .X (.inl r))
    ((p : RankedValueSpace.Bou_100 e a a') ^ k • correspondence_matrix a a') (eval_correspondence e.ι ξ coordinate_values Γ) := by
  obtain ⟨d, β, β', τ, -, cd, b, b', rfl, -, hτ, -, -, r⟩ := o
  obtain ⟨t1, t2, E, E', o, o', t⟩ := t
  obtain ⟨α₁, β₁, F, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack⟩ := iterated_finite_family_bound h3 hδ m l f True cd N ξ β E (fun _ => b) o
  have hk := weighted_pullback_comp (weighted_pullback_comp b' hτ) (exists_left_inverse_pullback (a3 trivial))
  have q : β' * τ * β₁⁻¹ * α₁ = α := by
    rw [← mul_one α, ← mul_one α₁, ← mul_inv_eq_one_of_weighted_pullback b, ← mul_assoc α, ← mul_assoc α₁, r, le_one_sub_inv_mul, mul_assoc β₁, mul_assoc _ β₁⁻¹, ← mul_assoc β₁⁻¹,
      inv_mul_of_weighted_pullback (a3 trivial), one_mul, ← mul_assoc, ← mul_assoc]
  generalize β' * τ * β₁⁻¹ = θ at q hk
  subst q
  have mem_level_three_of_related := projection_mem_subgroup t1 (eqv_of_affine_relation three_pos (conjugate_period_lattice_trans t2 g))
  rw [local_matrix_map_mul] at mem_level_three_of_related
  replace mem_level_three_of_related := mem_level_three_decomposition h3 a2 mem_level_three_of_related
  have coordinate_evaluation_condition := inv_mem_matrix_set h3 mem_level_three_of_related
  rw [inv_skew_adjoint_eq hk] at coordinate_evaluation_condition
  rw [mul_right_comm] at hk
  have u := abs_val_eq_one_of_valuation_eq_one iterate_two_pow_le_ack a1 iterate_ack_le_higher_ack
  rw [action_iff_mul_action] at o'
  rw [two_mul, pow_add, matrix_lift_mul_2, ← Matrix.mul_assoc] at t
  have w := (smul_mul_smul_comm ((p : ℂ) ^ k / p ^ N) _ ((p : ℂ) ^ N) _).trans
    (congrArg₂ (· • ·) (div_mul_cancel₀ _ (ad_sq_sub_two_i_smul_ad_eq_zero N)) (nonsing_inv_mul_cancel_right _ (Γ.map e.w.V.subtype) u))
  refine ⟨eval_correspondence_comp_const .., θ, ⟨exists_coprime_multiplier hk (cd.mul_left cd) (fun _ => cartier_operator_and_inv mem_level_three_of_related) fun _ => cartier_operator_and_inv coordinate_evaluation_condition, eqv_of_affine_relation three_pos ?_, False.elim⟩,
    ξ.comp (φ ^ N), coordinate_values, _, F, E', _, funext fun r => (eval_correspondence_left_variable e.ι ξ coordinate_values Γ _).symm, funext fun r => (eval_correspondence_right e.ι ξ coordinate_values Γ r).symm, iterate_two_pow_le_ack, o',
    (scaled_matrix_intertwining (ad_sq_sub_two_i_smul_ad_eq_zero N) (ad_sq_sub_two_i_smul_ad_eq_zero k) (pullback_factor_mul_inv a1) iterate_ack_le_higher_ack w).2 t, ?_⟩
  · rw [endpoint_order_one]; exact mem_level_three_of_related.2.1
  · rw [exists_map_of_cone_preserving, exists_map_of_cone_preserving, exists_map_of_cone_preserving, exists_map_of_cone_preserving, map_correspondence_matrix, map_eval_correspondence_inl, w]
variable (not_countable_image_ball : finite_scale_index.E.UnitRatioConditions D) (m' : a' ∈ e.𝒜 3)
include not_countable_image_ball m'
theorem prod_ratio_le_of_pointwise_le {ξ coordinate_values Γ} (g : matrix_congruent_at_level 3 κ (skew_adjoint_of_hermitian_contraction p 1)) (t : IndicatorDecomposition e N a a' κ α (trdeg_of_independent_coordinate_polynomials 1 D.y₀) ξ coordinate_values Γ) (h : ∀ f, (∀ α y ζ ζ' Γ', WeightReflectionOrbit e N α y →
    IndicatorDecomposition e N a a' κ α y ζ ζ' Γ' → val e a a' e.ι ζ ζ' Γ' f = 0) → val e a a' e.ι ξ coordinate_values Γ f = 0) : WeightedPullbackData D D (p ^ N) (α * (e.δ ^ N)⁻¹) := by
  have c1 := Nat.coprime_one_left p
  obtain ⟨B, _, ι, ι', ω, ζ, k, c, T⟩ : ∃ (B : Type) (_ : CommRing B), ∃ ι ι' ω ζ k c, FiniteComparisonData a a' (PolynomialListBounds e.w D 3 N False 1) B ι ι' ω ζ k c :=
    e.integral_matrix_bound_data.tg 1 c1 a m a' m' N False 1
  obtain ⟨-, β, u, x, x', y, F, F', c', h1, h2, o, o', shifted_commutator_sandwich_eq_zero, mul_106⟩ := affine_lie_morphism_of_vanishing T (eval_correspondence e.ι ξ coordinate_values Γ) (eval_correspondence_comp_const e.ι ξ coordinate_values Γ) fun f' u =>
    h f' fun α y ξ coordinate_values Γ o t => u _ (congruence_polynomial_substitution h3 hδ m l f g o t)
  obtain rfl : x = ξ.comp (φ ^ N) := RingHom.ext fun r => (congrFun h1 r).trans (eval_correspondence_left_variable ..)
  obtain rfl : x' = coordinate_values := RingHom.ext fun r => (congrFun h2 r).trans (eval_correspondence_right ..)
  obtain ⟨-, -, E, E', v, v', t⟩ := t
  obtain ⟨α₁, β₁, F₁, a1, -, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack⟩ := iterated_finite_family_bound h3 hδ m l f True c1 N ξ 1 E (fun _ => orbit_approximation_even_scale) v
  obtain ⟨γ, g, rfl⟩ := exists_evaluation_multiplier iterate_two_pow_le_ack o
  obtain ⟨γ', g', rfl⟩ := exists_evaluation_multiplier o' v'
  rw [exists_map_of_cone_preserving, exists_map_of_cone_preserving, exists_map_of_cone_preserving, exists_map_of_cone_preserving, map_correspondence_matrix, map_eval_correspondence_inl] at mul_106
  have := (scaled_matrix_intertwining (F := E' * intermediate_field_of_polynomial_hypotheses (inv_height_bound_iff_mul_mem γ' * β * inv_height_bound_iff_mul_mem γ)) (ad_sq_sub_two_i_smul_ad_eq_zero N) (ad_sq_sub_two_i_smul_ad_eq_zero k) (pullback_factor_mul_inv a1) iterate_ack_le_higher_ack mul_106).1 (by
    rw [← Matrix.mul_assoc c', ← shifted_commutator_sandwich_eq_zero, matrix_lift_mul_2, matrix_lift_mul_2, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc])
  rw [← pow_add, ← two_mul, ← t, Matrix.mul_assoc, ← matrix_lift_mul_2] at this
  rw [← eq_of_scaled_intertwining not_countable_image_ball v' this, ← mul_one α₁, le_one_sub_inv_mul, ← mul_assoc, mul_assoc _ (e.δ ^ N), mul_inv_eq_one_of_weighted_pullback (exists_weighted_pullback_of_prime_power hδ.1 hδ.2 N).1, mul_one]
  simpa only [one_mul, mul_one] using weighted_pullback_comp (weighted_pullback_comp (weighted_pullback_comp (exists_intertwining_congruence_element g') u.1) (exists_intertwining_congruence_element g)) (a3 trivial)
theorem lift_compatibility_of_intertwining (exists_bounded_degree_coefficients : automorphic_norm_condition_1) {φ'} (l' : integral_matrix_polynomial_bound.Lift a' φ') (f' : integral_matrix_polynomial_bound.RingBifiltration (e.Φ a' φ')) {x : a.R →+* e.W} {x' : a'.R →+* e.W} {Γ : valuation_polynomial_data_1 e}
    (t : IndicatorDecomposition e N a a' κ α (trdeg_of_independent_coordinate_polynomials 1 D.y₀) (e.ι.comp x) (e.ι.comp x') (Γ.map e.ι)) (h : x.comp φ = e.valuation_ring_endomorphism.comp x) (h' : x'.comp φ' = e.valuation_ring_endomorphism.comp x')
    (c : com_120 e.valuation_ring_endomorphism ((e.Φ a φ).map x) ((e.Φ a' φ').map x') Γ) : ∃ j, 0 < j ∧ WeightedPullbackData D D (p ^ j) (α * e.δ ^ j * α⁻¹) := by
  have c1 := Nat.coprime_one_left p
  obtain ⟨n, n0, hn⟩ := exists_analytic_auxiliary_set exists_bounded_degree_coefficients l h
  have hc : matrix_point_compatibility e N a a' κ (exists_bounded_integer_scaling e) ((exists_bounded_integer_scaling e).comp x) ((exists_bounded_integer_scaling e).comp x') (Γ.map (exists_bounded_integer_scaling e)) := fun f u =>
    (val_map_ring_hom e.w.V.subtype e.ι (e.ι.comp x) (e.ι.comp x') (Γ.map e.ι) f).symm.trans (congrArg Subtype.val (u _ _ _ _ _ t))
  have al : ∀ i j, IsAlgebraic ((exists_bounded_integer_scaling e).comp x).range (exists_bounded_integer_scaling e (Γ i j)) := (hypersurface_bound_of_jacobian (M := 1) c1 m m' ℂ _ _ _ _ hc).2.1
  obtain ⟨j, eventually_eq_of_equal_invariants, hj⟩ := exists_common_positive_of_add_closed (fun (s : Bool ⊕ _ × _) j => ∀ w ∈ s.elim (cond · (Set.range x) (Set.range x')) fun i => {Γ i.1 i.2},
      (e.valuation_ring_endomorphism ^ j) w = w) (Sum.rec (Bool.rec ((exists_analytic_auxiliary_set exists_bounded_degree_coefficients l' h').imp fun _ u => ⟨u.1, Set.forall_mem_range.2 u.2⟩)
      ⟨n, n0, Set.forall_mem_range.2 hn⟩) fun i => by
    obtain ⟨s, s0, u⟩ := exists_pow_fix_of_is_algebraic (e.v.σ.toRingHom ^ n) (RingHom.injective _) Subtype.val_injective (RingHom.ext fun ⟨_, r, z⟩ => by
      subst z
      exact (scaling_map_endomorphism_pow n (x r)).symm.trans (congrArg (exists_bounded_integer_scaling e) (hn r))) (al i.1 i.2)
    exact ⟨n * s, Nat.mul_pos n0 s0, fun _ z => z ▸ loc_embedding_injective e.toLoc (Subtype.ext ((scaling_map_endomorphism_pow _ _).trans (pow_mul e.v.σ.toRingHom n s ▸ u)))⟩)
    fun _ b c u v w z => by rw [pow_add, RingHom.mul_def, RingHom.comp_apply, v w z, u w z]
  have i := congrArg (exists_bounded_integer_scaling e).mapMatrix (matrix_compatibility_of_equivariant_maps h h' c j)
  rw [show Γ.map (e.valuation_ring_endomorphism ^ j : _ →+* _) = Γ from Matrix.ext fun r s => hj (.inr (r, s)) _ rfl, map_mul, map_mul] at i
  obtain ⟨hα, -, E, E', v, v', t⟩ := t
  obtain ⟨α₁, β₁, F, -, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack⟩ := iterated_finite_family_bound h3 hδ m l f True c1 j _ 1 E (fun _ => orbit_approximation_even_scale) v
  obtain ⟨α₂, -, F', evr_100, -, -, -, auxiliary_height_bound, polynomial_matrix_data_1⟩ := iterated_finite_family_bound h3 hδ m' l' f' False c1 j _ α E' False.elim (trace_one_ne_zero_of_finite_extension D.y₀ ▸ v')
  rw [RingHom.comp_assoc, comp_pow_eq_pow_comp h, show RingHom.comp _ x = x from RingHom.ext fun r => hj (.inl true) _ ⟨r, rfl⟩] at iterate_two_pow_le_ack
  rw [RingHom.comp_assoc, comp_pow_eq_pow_comp h', show RingHom.comp _ x' = x' from RingHom.ext fun r => hj (.inl false) _ ⟨r, rfl⟩] at auxiliary_height_bound
  rw [mul_one] at le_one_sub_inv_mul
  subst le_one_sub_inv_mul
  obtain ⟨γ, g, rfl⟩ := exists_witness_of_equiv_pullbacks (a3 trivial) c1 three_pos (curve_point_vanishing_of_fiber_hypotheses h3) (mem_level_three_decomposition h3 (power_image_mem_subgroup j) (local_matrix_map_mul (p := p) β₁ _ ▸ a2))
  rw [trace_one_ne_zero_of_finite_extension, action_iff_mul_action, pow_fixes_base_point, matrix_action_eq_arithmetic_action] at iterate_two_pow_le_ack
  rw [matrix_lift_mul_2, ← Matrix.mul_assoc, power_series_evaluation_unique h3 dvd_rfl (evaluation_condition_mul_transform g iterate_two_pow_le_ack) (trace_one_ne_zero_of_finite_extension D.y₀ ▸ v)] at iterate_ack_le_higher_ack
  obtain ⟨γ', g', rfl⟩ := exists_evaluation_multiplier auxiliary_height_bound v'
  refine ⟨j, eventually_eq_of_equal_invariants, ?_⟩
  rw [eq_of_scaled_intertwining (α := α * e.δ ^ j) (β := inv_height_bound_iff_mul_mem γ' * α₂ * α) (k := j + 2 * N) not_countable_image_ball v' ?_, mul_assoc, mul_inv_eq_one_of_weighted_pullback hα, mul_one]
  · simpa only [one_mul] using weighted_pullback_comp (exists_intertwining_congruence_element g') evr_100
  rw [pow_add, mul_smul, mul_smul, matrix_lift_mul_2, matrix_lift_mul_2, matrix_lift_mul_2, ← Matrix.mul_assoc, ← Matrix.smul_mul, t, Matrix.mul_assoc, ← Matrix.mul_smul, iterate_ack_le_higher_ack,
    smul_comm, ← Matrix.mul_assoc E', ← Matrix.mul_assoc E', ← Matrix.smul_mul, polynomial_matrix_data_1, Matrix.mul_assoc, ← Matrix.mul_smul, t,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact congrArg (· * E) i.symm
omit h3 hδ m l f not_countable_image_ball m' in
theorem parabolic_conjugation_integrality (exists_bounded_degree_coefficients : automorphic_norm_condition_1) (ty : ranked_value_intermediate_field_condition) (nat : padic_intertwiner_criterion) (exists_congruent_lift_of_small_coordinates : is_admissible_selector) (exists_generators_and_derivations : exists_compatible_level_operators) (definable_coordinate_bounds : finite_family_index_3) (ring_condition_of_adic_hypotheses : valuation_polynomial_condition_4) (scale_dominates_trace_sum_mul : complexity_derivative_condition) : exists_adjoint_weight_projector := fun D 𝒞 g s => by
  obtain ⟨c1, _, definable_coordinate_bounds⟩ := definable_coordinate_bounds D 𝒞 g s
  obtain ⟨c2, -, ring_condition_of_adic_hypotheses⟩ := ring_condition_of_adic_hypotheses D 𝒞 g s
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, -, scale_dominates_trace_sum_mul⟩ := scale_dominates_trace_sum_mul D 𝒞 g s
  obtain ⟨integer_ring_criterion_of_saturation, -, K⟩ := toE (toP (MonotoneOrbitBounds.exists_adic_lifting_threshold ty nat exists_congruent_lift_of_small_coordinates)) D 𝒞 g s
  refine ⟨c1 + c2 + curve_point_vanishing_of_fiber_hypotheses + integer_ring_criterion_of_saturation, by omega, fun p _ e u l N α g_of_lefschetz_and_symmetric_operators => ?_⟩
  have c := Nat.coprime_one_left p
  have one : int_102 D p 1 := ⟨1, c, orbit_approximation_even_scale⟩
  replace K : MonotoneOrbitBounds.PrimeAdicLiftingHypotheses p e.H e.μ ⊤ := K p e u (by omega)
  obtain ⟨E₀, ⟨F, -, -, exists_unique_adic_variable_lift, -⟩, definable_coordinate_bounds⟩ := definable_coordinate_bounds p e u (by omega)
  replace ring_condition_of_adic_hypotheses := ring_condition_of_adic_hypotheses p e u (by omega) 1 c
  obtain ⟨ev, _, -, _, -, _, -, _, _, _, _, -, _, -, hα, -, _, _, o₁, h_arg_6607, -⟩ := id g_of_lefschetz_and_symmetric_operators
  replace scale_dominates_trace_sum_mul := scale_dominates_trace_sum_mul p e u (by omega) N α D.y₀ 1 1 α g_of_lefschetz_and_symmetric_operators one one (by simp) hα 1 c
  have not_countable_image_ball := (exists_generators_and_derivations D _ s e.exi_138).1
  obtain ⟨-, P, -, h_loc_12472, -⟩ := exists_bounded_degree_coefficients.2 p e.toLoc
  obtain ⟨a₀, m₀, x₀, F₀, u₀⟩ := e.integral_matrix_bound_data.cover 1 (trdeg_of_independent_coordinate_polynomials 1 D.y₀) c (by rw [trace_one_ne_zero_of_finite_extension]; exact integral_condition_of_series_eval o₁)
  obtain ⟨φ₀, l₀⟩ := MonotoneOrbitBounds.exists_lift_of_mem e m₀
  obtain ⟨a, m, -, -, ξ, φ, -, ⟨E, o⟩, -, l, f⟩ := e.integral_matrix_bound_data.can _ a₀ m₀ φ₀ x₀ _ F₀ l₀ u₀ (e.integral_matrix_bound_data.hs _ a₀ m₀ φ₀ 1 1 x₀ F₀ l₀ c orbit_approximation_even_scale u₀)
  obtain ⟨a₁, m₁, x₁, F₁, u₁⟩ := e.integral_matrix_bound_data.cover 1 (trdeg_of_independent_coordinate_polynomials α (trdeg_of_independent_coordinate_polynomials 1 D.y₀)) c (by rw [trace_one_ne_zero_of_finite_extension]; exact integral_condition_of_series_eval h_arg_6607)
  obtain ⟨φ₁, l₁⟩ := MonotoneOrbitBounds.exists_lift_of_mem e m₁
  obtain ⟨U, x, x', Γ, fa, z, -, -, rfl, -⟩ := scale_dominates_trace_sum_mul a m a₁ m₁ ξ x₁ E F₁ o u₁
  obtain ⟨a', m', -, -, coordinate_values, φ', -, ⟨E', o'⟩, -, l', f'⟩ := e.integral_matrix_bound_data.can _ a₁ m₁ φ₁ _ _ F₁ l₁ u₁ (by
    rw [← det_eq_weight_two_minor, RingHom.comp_apply, ← polynomial_expression_map]
    exact ((ring_condition_of_adic_hypotheses a m a₁ m₁ N _ U x x' Γ fa).2.2.2.1 φ₁ l₁).map _)
  obtain ⟨U, x, x', Γ, fa, z, bounded_complexity_polynomial_locus, rfl, rfl, t⟩ := scale_dominates_trace_sum_mul a m a' m' ξ coordinate_values E E' o o'
  obtain ⟨zero_free_polydisc_iff_ring_bifiltration, h_loc_19674, cm, -, off, -⟩ := ring_condition_of_adic_hypotheses a m a' m' N _ U x x' Γ fa
  have coordinate_mul_j_mem_adjoin : (e.ι.comp z).comp U.j = e.ι := congrArg e.ι.comp bounded_complexity_polynomial_locus
  obtain ⟨_, _, v, t'⟩ := off _ coordinate_mul_j_mem_adjoin
  obtain ⟨w, ε, k, h_loc_22067, h_loc_16105, -, h_arg_8412⟩ := definable_coordinate_bounds 1 c a m 1 _ E one o
  obtain rfl : z.comp x = w := RingHom.ext fun r => loc_embedding_injective e.toLoc (RingHom.congr_fun k r)
  obtain ⟨h, b⟩ := orthogonal_relation_expansion exists_bounded_degree_coefficients l K m f fun G b => bifiltration_of_compatible h_loc_22067.1 h_loc_16105 (ring_bifiltration_diagonal_1 _) (h_arg_8412 G b)
  obtain ⟨h', b'⟩ := orthogonal_relation_expansion exists_bounded_degree_coefficients l' K m' f' (x := z.comp x') fun G b' => ring_bifiltration_of_mul_right (induced_homology_map h_loc_19674 z) (IsRegular.of_ne_zero fun n => by
    obtain ⟨t1, -, _, _, -, q, t⟩ := t
    exact (abs_val_eq_one_of_valuation_eq_one q t1 t).ne_zero (((exists_bounded_integer_scaling e).map_det (Γ.map z)).symm.trans (by rw [n, map_zero])))
    ((show G * _ = _ from cm _ _ z _ G P h_loc_12472 b b') ▸ exists_leibniz_correction (induced_homology_map (induced_homology_map h_loc_19674 z) _) (induced_homology_map (image_kernel_factorizations.1 f) _))
  exact ⟨pow_ratio_bounds_of_mul_eq not_countable_image_ball t t' v, prod_ratio_le_of_pointwise_le K.hp.2 exists_unique_adic_variable_lift.del m l f not_countable_image_ball m' (matrix_congruent_of_equiv prod_vars_is_homogeneous ev) t fun r k => by
    have := val_map_ring_hom (e.ι.comp z) U.j x x' Γ r
    rw [coordinate_mul_j_mem_adjoin] at this
    rw [← this, eq_zero_of_forall_pow_dvd U.pad fun i => zero_free_polydisc_iff_ring_bifiltration i r fun α y _ _ _ o t => k α y _ _ _ o t ▸ dvd_zero _, map_zero],
    lift_compatibility_of_intertwining K.hp.2 exists_unique_adic_variable_lift.del m l f not_countable_image_ball m' exists_bounded_degree_coefficients l' f' t h h' (cm _ _ z _ _ P h_loc_12472 b b')⟩

end finite_scale_index.period_coordinate_list.block_matrix_data
