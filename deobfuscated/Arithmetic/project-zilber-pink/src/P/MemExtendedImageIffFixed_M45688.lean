import P.TendstoOfFlatValuationTransfer_M28043

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.integral_polynomial_hypothesis.A
open Matrix Filter Topology IsUltrametricDist finite_scale_index.L finite_scale_index.E.comm_ring_condition Module
open NormedSpace (exp)
open E (complex_linear_map_of_rational PeriodIsogenyData rational_matrix_point_condition)
open indexed_polynomial_row (polynomial_base number_field_valuation_bounds_1)
open E.ContinuousPrimeFamilies (exists_generic_point_of_prime)
variable {l : ℕ} [Fact l.Prime] {D : IsHypersurfacePresentation} {π π' : transform_compatible D.n ℚ}

theorem local_adjoint_inverse_relation (r : Bou_100 D.L π π') (mk : extended_lie_algebra D.n) {M : ℕ} (M0 : 0 < M) (c : M.Coprime l) {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X)
    (ny : ad D.L ℝ y * intermediate_field_of_polynomial_hypotheses ℝ π = intermediate_field_of_polynomial_hypotheses ℝ π * ad D.L ℝ y) {s s' : transform_compatible D.n ℚ_[l]} (i : s * s' = 1)
    (as : is_admissible_matrix D.L (intermediate_field_of_polynomial_hypotheses ℚ_[l] π) (intermediate_field_of_polynomial_hypotheses ℚ_[l] π') s) {a : complex_coordinate_condition D.n ℚ_[l]} (map_tensor_action_1 : a ∈ LinearMap.range (intermediate_field_of_polynomial_hypotheses ℚ_[l] π).mulVecLin) (nonarchimedean_sum_le_one_mul : ‖a‖ ≤ 1)
    (h : ∀ b ∈ LinearMap.range (intermediate_field_of_polynomial_hypotheses ℚ_[l] π).mulVecLin, (ad D.L ℚ_[l] a *ᵥ ad D.L ℚ_[l] a *ᵥ b = 0 → ad D.L ℚ_[l] a *ᵥ b = 0) ∧
      (ad D.L ℚ_[l] a *ᵥ b = 0 → s *ᵥ b = b ∧ ∀ b' ∈ LinearMap.range (intermediate_field_of_polynomial_hypotheses ℚ_[l] π).mulVecLin, ad D.L ℚ_[l] a *ᵥ b' = 0 →
        ad D.L ℚ_[l] b *ᵥ b' = 0)) {ε : ℝ} (e : 0 < ε) :
    ∃ τ ∈ PeriodIsogenyData D l M, ∃ (j : ℕ) (v v' w : transform_compatible D.n ℚ_[l]), 0 < j ∧ v * v' = 1 ∧ is_admissible_matrix D.L (intermediate_field_of_polynomial_hypotheses ℚ_[l] π) (intermediate_field_of_polynomial_hypotheses ℚ_[l] π') v ∧ ‖v - 1‖ < ε ∧
      is_admissible_matrix D.L (intermediate_field_of_polynomial_hypotheses ℚ_[l] π) (intermediate_field_of_polynomial_hypotheses ℚ_[l] π') w ∧ ‖w - 1‖ < ε ∧ intermediate_field_of_polynomial_hypotheses ℚ_[l] τ = v * s ^ j * v' * w := by
  have partial_derivative_relations := r.map ℚ_[l]
  obtain ⟨b, evr_100, dec⟩ := exists_bounded_preimage_mod_kernel (partial_derivative_relations.exists_simple_lie_retract a map_tensor_action_1) fun x m => (h x m).1
  have exists_rational_intertwiner_of_weight_vanishing : ∀ (K : Type) [Field K] (P P' : transform_compatible D.n K), Bou_100 D.L P P' → (scaled_mul_mem_filtration D.L K).det ≠ 0 → ∀ x,
      ad D.L K ((P + P' * (1 - P)) *ᵥ x) * P = P * ad D.L K ((P + P' * (1 - P)) *ᵥ x) := fun K _ P P' r u x => by
    rw [add_mulVec, ← mulVec_mulVec, ad_add_3, add_mul, mul_add, r.sub, (r.not_countable_image_ball u _).1, (r.not_countable_image_ball u _).2]
  let V : Submodule ℝ (complex_coordinate_condition D.n ℝ) := (coordinate_linear_map_2 (intermediate_field_of_polynomial_hypotheses ℝ π) 0).toSubmodule.comap (matrix_to_derivation_polynomial D.L ℝ)
  obtain ⟨Θ, hΘ⟩ : ∃ Θ, Θ = π + π' * (1 - π) := ⟨_, rfl⟩
  have h_loc_22041 : intermediate_field_of_polynomial_hypotheses ℝ Θ = intermediate_field_of_polynomial_hypotheses ℝ π + intermediate_field_of_polynomial_hypotheses ℝ π' * (1 - intermediate_field_of_polynomial_hypotheses ℝ π) := by rw [hΘ, map_add, map_mul, map_sub, map_one]
  have ty : intermediate_field_of_polynomial_hypotheses ℝ Θ *ᵥ y = y := by
    rw [h_loc_22041, add_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec, (r.map ℝ).fixes_ad_kernel _ ((r.map ℝ).arithmeticAction_1 ny), add_sub_cancel]
  have shifted_commutator_sandwich_eq_zero : Continuous fun t : complex_coordinate_condition D.n ℝ => intermediate_field_of_polynomial_hypotheses ℝ Θ *ᵥ t := continuous_const.matrix_mulVec continuous_id
  have com_109 := (shifted_commutator_sandwich_eq_zero.subtype_mk (p := (· ∈ V)) fun t => ⟨h_loc_22041 ▸ exists_rational_intertwiner_of_weight_vanishing ℝ _ _ (r.map ℝ) (killing_det_ne_zero D.mem) t, mul_zero _⟩).tendsto' y
    ⟨y, ny, mul_zero _⟩ (Subtype.ext ty)
  have mul_106 : Tendsto (fun t => ‖intermediate_field_of_polynomial_hypotheses ℚ_[l] π *ᵥ t - a‖) (𝓝 a) (𝓝 0) :=
    ((continuous_const.matrix_mulVec continuous_id).sub continuous_const).norm.tendsto' a 0
      (norm_eq_zero.2 (sub_eq_zero.2 (partial_derivative_relations.pow_mul_mem_of_span_mul_le.1 map_tensor_action_1)))
  obtain ⟨t, ⟨⟨x, -, hx, mem_succ_of_bounded_iteration, exists_nonarchimedean_product_approximation⟩, pd⟩, d1, d2⟩ := exists_nonarchimedean_approximation ((com_109.eventually (eventually_exists_nearby_commuting_point (V := V) hy (fun x a z b => by
      show ad D.L ℝ (ad D.L ℝ x *ᵥ z) ∈ coordinate_linear_map_2 _ _
      rw [ad_mul_vec_eq_commutator]; exact sub_mem ((coordinate_linear_map_2 (intermediate_field_of_polynomial_hypotheses ℝ π) 0).mul_mem' a b) ((coordinate_linear_map_2 (intermediate_field_of_polynomial_hypotheses ℝ π) 0).mul_mem' b a)) _ univ_mem)).and
      ((shifted_commutator_sandwich_eq_zero.tendsto' y y ty).eventually (eventually_neg_scaled_affine_pos_def (connectedComponentIn_subset _ _ hy))))
    (((mul_106.const_mul (b ^ 4)).eventually (gt_mem_nhds ((mul_zero _).trans_lt (pow_pos (tendsto_inv_pow_at_top_zero (l := l)) 3)))).and
      ((mul_106.const_mul b).eventually (gt_mem_nhds ((mul_zero _).trans_lt e))))
  simp only [cast_matrix_mul_vec] at exists_nonarchimedean_product_approximation pd
  obtain ⟨v, ⟨wed_100, ev⟩, exists_monic_division_degree_bound⟩ := bounded_decomposition_estimate map_tensor_action_1 ⟨_, rfl⟩ partial_derivative_relations.exists_simple_lie_retract evr_100 nonarchimedean_sum_le_one_mul (fun x m z m' => ((h x m.1).2 m.2).2 z m'.1 m'.2) dec d1.le
  obtain ⟨v', exists_uniform_adjoint_residual_bound, -⟩ := exists_bounded_inverse wed_100
  have measure_estimate_of_continuous_graph := admissible_matrix_of_ad_mem wed_100 fun x m => partial_derivative_relations.linear_independent_algebraic_base_change (partial_derivative_relations.pow_mul_mem_of_span_mul_le.1 m)
  have translation_operator := mul_eq_one_comm.1 exists_uniform_adjoint_residual_bound
  have mul_le_small_rpow := hΘ ▸ exists_rational_intertwiner_of_weight_vanishing ℚ _ _ r (killing_det_ne_zero D.mem) t
  have exists_unimodular_congr_lower_bound_of_diag : ∀ z, intermediate_field_of_polynomial_hypotheses ℚ_[l] π *ᵥ z = z → (ad D.L ℚ_[l] fun i => ((Θ *ᵥ t) i : ℚ_[l])) *ᵥ z = 0 →
      ∃ u ∈ LinearMap.range (intermediate_field_of_polynomial_hypotheses ℚ_[l] π).mulVecLin ⊓ exists_bounded_integer_kernel_generators D.L a, v *ᵥ u = z := fun z m hz => ev.ge ⟨partial_derivative_relations.pow_mul_mem_of_span_mul_le.2 m, by
    rwa [← partial_derivative_relations.act' (by rw [← map_rat_ad, ← map_mul, mul_le_small_rpow, map_mul]) m, cast_matrix_mul_vec, mulVec_mulVec, hΘ, mul_add, ← mul_assoc, r.o, zero_mul, add_zero,
      r.id, ← cast_matrix_mul_vec] at hz⟩
  obtain ⟨τ, h_mem_2458, j, w, eventually_eq_of_equal_invariants, localize_at_element, iterated_directional_deriv, h_loc_8968⟩ := adjoint_commutes_with_level_projector r mk M0 c hx mul_le_small_rpow mem_succ_of_bounded_iteration.1 exists_nonarchimedean_product_approximation pd (s := v * s * v') (s' := v * s' * v')
    (by rw [mul_assoc, mul_assoc v s', ← mul_assoc v', translation_operator, one_mul, mul_assoc, ← mul_assoc s, i, one_mul, exists_uniform_adjoint_residual_bound])
    ((measure_estimate_of_continuous_graph.mul as).mul (measure_estimate_of_continuous_graph.exi_104 exists_uniform_adjoint_residual_bound)) (fun z m hz => by
      obtain ⟨u, mu, rfl⟩ := exists_unimodular_congr_lower_bound_of_diag z m hz
      refine ⟨by rw [mulVec_mulVec, mul_assoc, translation_operator, mul_one, ← mulVec_mulVec, ((h u mu.1).2 mu.2).1], fun z' m' hz' => ?_⟩
      obtain ⟨u', mu', rfl⟩ := exists_unimodular_congr_lower_bound_of_diag z' m' hz'
      rw [← wed_100.1.exists_integral_commutator_expansion, ((h u mu.1).2 mu.2).2 u' mu'.1 mu'.2, mulVec_zero]) e
  exact ⟨τ, h_mem_2458, j, v, v', w, eventually_eq_of_equal_invariants, exists_uniform_adjoint_residual_bound, measure_estimate_of_continuous_graph, exists_monic_division_degree_bound.trans_lt d2, localize_at_element, iterated_directional_deriv, by rw [h_loc_8968, conjugate_pow_3 exists_uniform_adjoint_residual_bound translation_operator]⟩

omit [Fact l.Prime] in
theorem mem_extended_image_iff_fixed {K : Type} [Field K] [CharZero K] {U : RootCorootAxioms D.n} (h : ∀ x, x ∈ U ↔ π *ᵥ x = x) {z : complex_coordinate_condition D.n K} :
    z ∈ Submodule.span K ((fun (x : complex_coordinate_condition D.n ℚ) i => (x i : K)) '' (U : Set _)) ↔ intermediate_field_of_polynomial_hypotheses K π *ᵥ z = z :=
  ⟨fun m => (Submodule.span_le (p := LinearMap.eqLocus (intermediate_field_of_polynomial_hypotheses K π).mulVecLin LinearMap.id)).2 (by
    rintro _ ⟨x, m, rfl⟩; exact (cast_matrix_mul_vec π x).trans (by rw [(h x).1 m]; rfl)) m,
    fun e => mem_rat_span_iff_forall_linear.2 fun φ => (h _).2 (by rw [← map_lift_mul_vec, e])⟩

omit [Fact l.Prime] in
theorem prime_submodule_of_nondegenerate (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (norm_sq_mul_pow_le_sum_of_squares : lie_submodule_condition) (pow_100 : SiegelGeometry.valuation_reduction_principle) (exists_square_decomposition_of_quartic : SiegelGeometry.nondegenerate_matrix_conditions) : number_field_valuation_bounds_1 := by
  intro D U y l _ M Z₀ ht M0 c mZ h_arg_9191 ε₀ e₀
  have p0 := (Fact.out : l.Prime).pos
  obtain ⟨π, π', r, mU, polynomial_scale_index⟩ := exists_complementary_projections count_le_succ_height_mul_pi lie_normalizer_reduction_1 ht
  have partial_derivative_relations := r.map ℚ_[l]
  have ny := (r.map ℝ).exists_spanning_field_generators (killing_det_ne_zero D.mem) (y := y) fun x => (mem_extended_image_iff_fixed mU).1 (ad_mem_of_mem_derivation_residue ht.1.2.2 _ ((mem_extended_image_iff_fixed mU).2 ((r.map ℝ).pp x)))
  obtain ⟨C, hC⟩ : ∃ C : Submonoid (transform_compatible D.n ℚ_[l]), ∀ g, g ∈ C ↔
      g ∈ closure (prime_ideal_matrix_lift D.L (intermediate_field_of_polynomial_hypotheses ℚ_[l] π) (intermediate_field_of_polynomial_hypotheses ℚ_[l] π') (bounded_doubled_coordinates l D M) : Set (transform_compatible D.n ℚ_[l])) :=
    ⟨(prime_ideal_matrix_lift D.L _ _ (bounded_doubled_coordinates l D M)).topologicalClosure, fun _ => Iff.rfl⟩
  obtain ⟨ε, e, e1, analytic_condition_of_polynomial_estimate⟩ : ∃ ε > 0, ε ≤ 1 ∧ ∀ g, is_admissible_matrix D.L (intermediate_field_of_polynomial_hypotheses ℚ_[l] π) (intermediate_field_of_polynomial_hypotheses ℚ_[l] π') g → ‖g - 1‖ < ε → g ∈ C := by
    obtain ⟨ε, e, H⟩ := padic_projector_of_level_span (l := l) r M0 fun x m => norm_sq_mul_pow_le_sum_of_squares D U y π π' ht r mU polynomial_scale_index x ((mU x).2 m)
    refine ⟨min ε 1, lt_min e one_pos, min_le_right _ _, fun g a d => (hC g).2 (Metric.mem_closure_iff.2 fun ε' e' => ?_)⟩
    obtain ⟨g', ⟨_, ⟨γ, m, rfl⟩, k⟩, d'⟩ := H g a (d.le.trans (min_le_left _ _)) ε' e'
    exact ⟨g', ⟨_, ⟨_, mem_period_isogeny_data p0 m, (E.ContinuousPrimeFamilies.map_integral_transform γ).symm⟩, k⟩, by rwa [dist_comm, dist_eq_norm]⟩
  have h_lt_745 : ∀ g g', is_admissible_matrix D.L (intermediate_field_of_polynomial_hypotheses ℚ_[l] π) (intermediate_field_of_polynomial_hypotheses ℚ_[l] π') g → ‖g - 1‖ < ε → g * g' = 1 → g' ∈ C := fun g g' a d i => by
    obtain ⟨_, i', -, n'⟩ := square_corner_bounds_inv (d.trans_le e1)
    rw [← left_inv_eq_right_inv (mul_eq_one_comm.1 i) i'] at n'
    refine analytic_condition_of_polynomial_estimate g' (a.exi_104 i) ?_
    rw [norm_sub_rev, show 1 - g' = (g - 1) * g' by rw [sub_mul, i, one_mul]]
    exact (galois_valuation_estimate n' _).trans_lt d
  have main : ∀ Z, intermediate_field_of_polynomial_hypotheses ℚ_[l] π *ᵥ Z = Z → IsNilpotent (ad D.L ℚ_[l] Z) → IsNilpotent.exp (ad D.L ℚ_[l] Z) ∈ C := fun Z mZ nil => by
    obtain ⟨h, li, t, int_109⟩ := exists_adjoint_grading D.mem partial_derivative_relations mZ nil
    obtain ⟨a, map_tensor_action_1, ha⟩ := ad_square_zero_iff_ad_zero partial_derivative_relations.exists_simple_lie_retract (fun y m k => trace_orthogonality_criterion (killing_det_ne_zero D.mem) fun x => by
      rw [← partial_derivative_relations.pow_mul_mem_of_span_mul_le.1 m, ← partial_derivative_relations.killing_pairing_ne_zero, scaled_pairing_comm]; exact k _ ⟨_, rfl⟩) (h := intermediate_field_of_polynomial_hypotheses ℚ_[l] π *ᵥ h) ⟨_, rfl⟩
    obtain ⟨k, hk⟩ := (aeval_map_subring (l := l) ‖a‖ one_pos).exists
    have t0 : (l : ℚ_[l]) ^ k ≠ 0 := pow_ne_zero k analytic_at_of_local_condition
    have exists_integral_regular_representation : ∀ (j : ℕ) b, intermediate_field_of_polynomial_hypotheses ℚ_[l] π *ᵥ b = b → ad D.L ℚ_[l] (intermediate_field_of_polynomial_hypotheses ℚ_[l] π *ᵥ h) ^ j *ᵥ b = ad D.L ℚ_[l] h ^ j *ᵥ b := fun j => by
      induction j with
      | zero => simp
      | succ j ih => intro b m; rw [pow_succ, pow_succ, ← mulVec_mulVec, ← mulVec_mulVec, partial_derivative_relations.act' li.1 m, ih _ (partial_derivative_relations.exists_integral_commutator_expansion li.1 m)]
    have weighted_projectors_mul_inverse : ∀ (s : transform_compatible D.n ℚ_[l]) (u : ℚ_[l]), SurjectiveParabolicLieEndomorphism D.L s → (∀ k, ∀ w ∈ DifferentialHeightData (ad D.L ℚ_[l] h) k, s *ᵥ w = u ^ k • w) →
        is_admissible_matrix D.L (intermediate_field_of_polynomial_hypotheses ℚ_[l] π) (intermediate_field_of_polynomial_hypotheses ℚ_[l] π') s := fun s u as hs => ⟨as, matrix_ext_of_spanning_weight_spaces t fun k w m => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, hs k w m, mulVec_smul]
      exact hs k _ (fixed_or_fixed_iff_ad_eigenvalue.2 (by rw [mulVec_mulVec, li.1, ← mulVec_mulVec, fixed_or_fixed_iff_ad_eigenvalue.1 m, mulVec_smul])), ext_iff_mulVec.2 fun x => by
      rw [← mulVec_mulVec, hs 0 _ (fixed_or_fixed_iff_ad_eigenvalue.2 (by rw [mulVec_mulVec, li.2]; simp)), zpow_zero, one_smul]⟩
    obtain ⟨s, as, hs⟩ := exists_weight_scaling_automorphism t (analytic_at_of_local_condition (l := l))
    obtain ⟨s', bounded_rational_sub, hs'⟩ := exists_weight_scaling_automorphism t (inv_ne_zero (analytic_at_of_local_condition (l := l)))
    have i : s * s' = 1 := matrix_ext_of_spanning_weight_spaces t fun k w m => by
      rw [← mulVec_mulVec, hs' k w m, mulVec_smul, hs k w m, smul_smul, ← _root_.mul_zpow, inv_mul_cancel₀ analytic_at_of_local_condition, _root_.one_zpow,
        one_smul, one_mulVec]
    have exists_uniform_valuation_bound_of_is_algebraic : ∀ (s s' : transform_compatible D.n ℚ_[l]) (u : ℚ_[l]), s * s' = 1 → SurjectiveParabolicLieEndomorphism D.L s → (∀ k, ∀ w ∈ DifferentialHeightData (ad D.L ℚ_[l] h) k, s *ᵥ w = u ^ k • w) →
        ∃ j, 0 < j ∧ s ^ j ∈ C := fun s s' u i as hs => by
      obtain ⟨τ, m, j, v, v', w, eventually_eq_of_equal_invariants, exists_uniform_adjoint_residual_bound, measure_estimate_of_continuous_graph, exists_monic_division_degree_bound, localize_at_element, iterated_directional_deriv, e2⟩ := local_adjoint_inverse_relation r (R.invariant_subspace_isometry pow_100 exists_square_decomposition_of_quartic _) M0 c ht.1.1 ny i (weighted_projectors_mul_inverse s u as hs)
        (Submodule.smul_mem _ ((l : ℚ_[l]) ^ k) map_tensor_action_1) (by rw [norm_smul, norm_pow]; exact hk.le) (fun b combine_algebra_blocks => by
          simp only [ad_smul_of_comm_ring, smul_mulVec, mulVec_smul, smul_eq_zero_iff_right t0]
          refine ⟨(ha b combine_algebra_blocks).1, fun z => ⟨?_, ((ha b combine_algebra_blocks).2 z).2⟩⟩
          obtain ⟨j, hj⟩ := ((ha b combine_algebra_blocks).2 z).1
          rw [hs 0 b (mem_generalized_kernel_of_pow_mul_vec_eq_zero t j (exists_integral_regular_representation j b (partial_derivative_relations.pow_mul_mem_of_span_mul_le.1 combine_algebra_blocks) ▸ hj)), zpow_zero, one_smul]) e
      obtain ⟨w', differential_subsystem_condition, -⟩ := square_corner_bounds_inv (iterated_directional_deriv.trans_le e1)
      have := C.mul_mem (h_lt_745 v v' measure_estimate_of_continuous_graph exists_monic_division_degree_bound exists_uniform_adjoint_residual_bound) (C.mul_mem (C.mul_mem ((hC _).2 (subset_closure ⟨_, ⟨τ, m, rfl⟩,
        e2 ▸ ((measure_estimate_of_continuous_graph.mul ((weighted_projectors_mul_inverse s u as hs).pow j)).mul (measure_estimate_of_continuous_graph.exi_104 exists_uniform_adjoint_residual_bound)).mul localize_at_element, 1, hypersurface_coefficient_family.tendsto_of_flat_valuation_transfer, (mul_one _).symm⟩)) (h_lt_745 w w' localize_at_element iterated_directional_deriv differential_subsystem_condition))
        (analytic_condition_of_polynomial_estimate v measure_estimate_of_continuous_graph exists_monic_division_degree_bound))
      rw [e2, mul_assoc _ w, differential_subsystem_condition, mul_one, mul_assoc _ v', mul_eq_one_comm.1 exists_uniform_adjoint_residual_bound, mul_one, ← mul_assoc, mul_eq_one_comm.1 exists_uniform_adjoint_residual_bound,
        one_mul] at this
      exact ⟨j, eventually_eq_of_equal_invariants, this⟩
    obtain ⟨j, eventually_eq_of_equal_invariants, exists_uniform_theta_exponent⟩ := exists_uniform_valuation_bound_of_is_algebraic s s' _ i as hs
    obtain ⟨j', h_ne_zero_2, h_arg_4629⟩ := exists_uniform_valuation_bound_of_is_algebraic s' s _ (mul_eq_one_comm.1 i) bounded_rational_sub hs'
    have e2 : ∀ i : ℕ, s ^ i *ᵥ Z = (l : ℚ_[l]) ^ (2 * i) • Z := fun i => by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ s, ← mulVec_mulVec, hs 2 Z int_109, mulVec_smul, ih, smul_smul, zpow_ofNat, ← pow_add, add_comm, mul_add]
    obtain ⟨N, hN⟩ := eventually_atTop.1 (aeval_map_subring (l := l) ‖Z‖ (lt_min e (pow_pos (tendsto_inv_pow_at_top_zero (l := l)) 2)))
    have d := hN (2 * (j * j' * N)) ((Nat.le_mul_of_pos_left N (mul_pos eventually_eq_of_equal_invariants h_ne_zero_2)).trans (Nat.le_mul_of_pos_left _ two_pos))
    rw [← norm_pow, ← norm_smul, ← e2] at d
    obtain ⟨h1, h2, -⟩ := exp_ad_remainder_bound (L := D.L) (partial_derivative_relations.pow_mul_mem_of_span_mul_le.2 (by rw [e2, mulVec_smul, mZ])) (d.le.trans (min_le_right _ _))
    have m1 := analytic_condition_of_polynomial_estimate _ (admissible_matrix_of_ad_mem h1 fun x m => partial_derivative_relations.linear_independent_algebraic_base_change (partial_derivative_relations.pow_mul_mem_of_span_mul_le.1 m)) (h2.trans_lt (d.trans_le (min_le_left _ _)))
    have integrable_fderiv_smul := pow_mul_pow_eq_one (j * j' * N) i
    rw [(parabolic_lie_automorphism_pow as _).adjoint_matrix_eq integrable_fderiv_smul, exp_conjugate_nilpotent nil integrable_fderiv_smul] at m1
    have dot_product_singleton_words := C.pow_mem exists_uniform_theta_exponent (j' * N)
    have ad_cube_apply_eq_ad_apply := C.pow_mem h_arg_4629 (j * N)
    rw [← pow_mul, ← mul_assoc] at dot_product_singleton_words ad_cube_apply_eq_ad_apply
    rw [mul_comm j'] at ad_cube_apply_eq_ad_apply
    have := C.mul_mem ad_cube_apply_eq_ad_apply (C.mul_mem m1 dot_product_singleton_words)
    rwa [mul_assoc _ (s' ^ _), mul_eq_one_comm.1 integrable_fderiv_smul, mul_one, ← mul_assoc, mul_eq_one_comm.1 integrable_fderiv_smul, one_mul] at this
  obtain ⟨N, hN⟩ := (aeval_map_subring (l := l) ‖IsNilpotent.exp (ad D.L ℚ_[l] Z₀)‖ e₀).exists
  obtain ⟨Z, rfl⟩ : ∃ Z, Z₀ = (l : ℚ_[l]) ^ N • Z := ⟨_, (smul_inv_smul₀ (pow_ne_zero N analytic_at_of_local_condition) _).symm⟩
  have nil : IsNilpotent (ad D.L ℚ_[l] Z) := by
    have := h_arg_9191.smul ((l : ℚ_[l]) ^ N)⁻¹
    rwa [ad_smul_of_comm_ring, inv_smul_smul₀ (pow_ne_zero N analytic_at_of_local_condition)] at this
  have f670928 : ∀ m : ℕ, IsNilpotent.exp (ad D.L ℚ_[l] Z) ^ m = IsNilpotent.exp (ad D.L ℚ_[l] ((m : ℚ_[l]) • Z)) := fun m => by
    rw [ad_smul_of_comm_ring]
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ih, Nat.cast_succ, add_smul, one_smul, IsNilpotent.exp_add_of_commute ((Commute.refl _).smul_left _)
        (nil.smul _) nil]
  rw [← Nat.cast_pow, ← f670928] at hN ⊢
  obtain ⟨_, d, _, ⟨α, m, rfl⟩, a, ζ, z, rfl⟩ := mem_closure_iff_nhds.1 ((hC _).1 (main Z (smul_right_injective _ (pow_ne_zero N (analytic_at_of_local_condition (l := l)))
    ((mulVec_smul _ _ _).symm.trans ((mem_extended_image_iff_fixed mU).1 mZ))) nil)) _ (Metric.tendsto_nhds.1 ((continuous_pow (l ^ N)).tendsto _) ε₀ e₀)
  obtain ⟨-, ζ', z', i⟩ := z.exi_104
  obtain ⟨β, generator_lattice_pairs, eβ⟩ := (bounded_doubled_coordinates l D M).pow_mem ⟨α, m, rfl⟩ (l ^ N)
  have h_loc_8253 := eβ ▸ a.pow (l ^ N)
  have inj : Function.Injective (intermediate_field_of_polynomial_hypotheses (n := D.n) ℚ_[l]) := Matrix.map_injective Rat.cast_injective
  have evr_100 : β * π = π * β := inj (by rw [map_mul, map_mul, h_loc_8253.2.1])
  have blm_100 : β * π' = π' := inj (by rw [map_mul, h_loc_8253.2.2])
  obtain ⟨-, β', -, h_loc_5247, -⟩ := (exists_generated_affine_relation p0).1 generator_lattice_pairs
  refine ⟨β, generator_lattice_pairs, fun x k => by rw [← (polynomial_scale_index x).1 k, mulVec_mulVec, blm_100], Submodule.eq_of_le_of_finrank_eq (by
    rintro _ ⟨x, k, rfl⟩
    exact (mU _).2 (by rw [mulVecLin_apply, mulVec_mulVec, ← evr_100, ← mulVec_mulVec, (mU x).1 k])) (finrank_map_mul_vec_of_injective_on fun x _ k => by
      rw [← one_mulVec x, ← mul_eq_one_comm.1 h_loc_5247, ← mulVec_mulVec, k, mulVec_zero]), (matrix_norm_lt_iff e₀).1 ?_⟩
  rw [Set.mem_setOf_eq, dist_eq_norm, Commute.mul_pow (z.2.2 _ a), eβ] at d
  generalize IsNilpotent.exp (ad D.L ℚ_[l] Z) ^ l ^ N = G at d hN
  rw [show complex_linear_map_of_rational β - G = (intermediate_field_of_polynomial_hypotheses ℚ_[l] β * ζ ^ l ^ N - G) * ζ' ^ l ^ N + G * (ζ' ^ l ^ N - 1) by
    rw [sub_mul, mul_assoc, pow_mul_pow_eq_one _ i, mul_one, mul_sub, mul_one, sub_add_sub_cancel]; rfl]
  refine (norm_add_le_max _ _).trans_lt (max_lt ((galois_valuation_estimate (pow_mem (S := exists_ball_differentiable_scaled_chart D.n l) z'.exi_104.1 _) _).trans_lt d)
    ((norm_mul_le _ _).trans_lt (lt_of_le_of_lt ?_ hN)))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right ((norm_prime_power_sub_one_le_1 z'.2.1 N).trans (pow_le_pow_of_le_one tendsto_inv_pow_at_top_zero.le intertwine_and_conjugate_hom.le N.le_succ)) (norm_nonneg _)

end finite_scale_index.integral_polynomial_hypothesis.A
