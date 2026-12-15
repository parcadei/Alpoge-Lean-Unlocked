import P.LieRepresentationOfAdjointGeneration_M83635

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.E7
open Matrix finite_scale_index.L finite_scale_index.indexed_polynomial_row finite_scale_index.E finite_scale_index.E.ArithmeticCoordinates_2 finite_scale_index.Top.U Module finite_scale_index.fib_100 IsUltrametricDist Filter Topology
open finite_scale_index.E.comm_ring_condition hiding map_matrix_ad map_matrix_mul_vec_1
open scoped finite_scale_index.E.comm_ring_condition Nat
open W (bounded_presentation_embedding aeval_eq_zero_iff_of_prime_relation valuative_differential_condition)
open multivariate_polynomial_analytic_hypothesis (polynomial_ideal_point_set_condition)
variable {l : ℕ} [Fact l.Prime] {n : ℕ} {g g' A : transform_compatible n ℚ_[l]} {η : ℝ}
theorem mul_mem_analytic_subring (e : η ≤ 1) (a : ‖g - 1‖ < η) (b : ‖g' - 1‖ < η) : ‖g * g' - 1‖ < η := by
  rw [show g * g' - 1 = g * (g' - 1) + (g - 1) by noncomm_ring]
  exact (norm_add_le_max _ _).trans_lt (max_lt ((padic_value_prime_zpow (square_corner_bounds_inv (a.trans_le e)).choose_spec.2.1 _).trans_lt b) a)
theorem inv_mem_rational_points (e : η ≤ 1) (a : ‖g - 1‖ < η) : ∃ g', g * g' = 1 ∧ ‖g‖ ≤ 1 ∧ ‖g'‖ ≤ 1 ∧ ‖g' - 1‖ < η := by
  obtain ⟨g', i, b, c⟩ := square_corner_bounds_inv (a.trans_le e)
  refine ⟨g', i, b, c, ?_⟩
  rw [norm_sub_rev, show 1 - g' = (g - 1) * g' by rw [sub_mul, i, one_mul]]
  exact (galois_valuation_estimate c _).trans_lt a
theorem map_inverse_eq_of_mul_eq_one {β : transform_compatible n ℚ} (d : β.det ≠ 0) (i : intermediate_field_of_polynomial_hypotheses ℚ_[l] β * g = 1) : intermediate_field_of_polynomial_hypotheses ℚ_[l] β⁻¹ = g := by
  rw [← mul_one (intermediate_field_of_polynomial_hypotheses _ β⁻¹), ← i, ← mul_assoc, ← map_mul, nonsing_inv_mul _ d.isUnit, map_one, one_mul]
theorem norm_pow_le_pow_of_le {R : ℝ} (h : ‖g‖ ≤ R) (k : ℕ) : ‖g ^ k‖ ≤ R ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact pow_le_pow_of_exponent_bound
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul ih h (norm_nonneg _) ((norm_nonneg _).trans ih))
abbrev determinant_product_equations (A : transform_compatible n ℚ_[l]) (s : ℚ_[l]) : transform_compatible n ℚ_[l] := IsNilpotent.exp (s • A)
theorem determinant_product_equations_add (h : IsNilpotent A) (s t : ℚ_[l]) : determinant_product_equations A s * determinant_product_equations A t = determinant_product_equations A (s + t) := by
  rw [determinant_product_equations, determinant_product_equations, determinant_product_equations, add_smul, IsNilpotent.exp_add_of_commute (((Commute.refl A).smul_left s).smul_right t) (h.smul s) (h.smul t)]
theorem ex_zero_2 : determinant_product_equations A 0 = 1 := by rw [determinant_product_equations, zero_smul, IsNilpotent.exp_zero]
theorem exists_fields_with_algebra_structures (h : IsNilpotent A) : (∀ s v, A *ᵥ v = 0 → determinant_product_equations A s *ᵥ v = v) ∧ ∃ c : ℕ,
    (∀ s, ‖s‖ ≤ ‖(l : ℚ_[l])‖ ^ c → ‖determinant_product_equations A s - 1‖ < 1) ∧ ∀ (B : ℕ) s, ‖s‖ ≤ l ^ B → ‖determinant_product_equations A s‖ ≤ l ^ (c * (B + 1)) := by
  obtain ⟨N, z⟩ := h
  have e : ∀ s, determinant_product_equations A s = ∑ i ∈ Finset.range (N + 1), s ^ i • (i ! : ℚ)⁻¹ • A ^ i := fun s => by
    rw [determinant_product_equations, IsNilpotent.exp_eq_sum (k := N + 1) (by rw [smul_pow, pow_succ A, z, zero_mul, smul_zero])]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_pow, smul_comm]
  have matrix_reduction_of_auxiliary_bounds : Continuous (determinant_product_equations A) := by
    rw [show determinant_product_equations A = _ from funext e]
    exact continuous_finset_sum _ fun i _ => (continuous_pow i).smul continuous_const
  obtain ⟨r, lie_representation_of_not_dvd, b⟩ := Metric.continuousAt_iff.1 (matrix_reduction_of_auxiliary_bounds.continuousAt (x := 0)) 1 one_pos
  obtain ⟨c, hc⟩ := eventually_atTop.1 (aeval_map_subring (l := l) 1 lie_representation_of_not_dvd)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (∑ i ∈ Finset.range (N + 1), ‖(i ! : ℚ)⁻¹ • A ^ i‖) (PrimePeriodMatrices.exists_quartic_decomposition (l := l))
  have l1 := (PrimePeriodMatrices.exists_quartic_decomposition (l := l)).le
  refine ⟨fun s v q => ?_, c + k + N, fun s q => ?_, fun B s q => ?_⟩
  · rw [e, Finset.sum_range_succ', add_mulVec, sum_mulVec, Finset.sum_eq_zero fun i _ => by
      rw [pow_succ A, ← smul_mul_assoc, ← smul_mul_assoc, ← mulVec_mulVec, q, mulVec_zero]]
    simp
  · rw [← ex_zero_2 (A := A), ← dist_eq_norm]
    exact b ((dist_zero_right s).trans_lt (q.trans_lt ((mul_one _).symm.trans_lt (hc _ (by omega)))))
  · rw [e]
    refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i u => (norm_smul_le _ _).trans ((mul_le_mul
      ((norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) q i)) ((Finset.single_le_sum (f := fun i => ‖(i ! : ℚ)⁻¹ • A ^ i‖)
        (fun _ _ => norm_nonneg _) u).trans hk.le) (norm_nonneg _) (by positivity)).trans ?_)
    rw [← pow_mul, ← pow_add]
    have := Finset.mem_range.1 u
    exact pow_le_pow_right₀ l1 (by nlinarith [Nat.mul_le_mul_left B (Nat.le_of_lt_succ this)])
theorem eq_zero_of_grid_vanishing (B c : ℕ) {s : ℚ_[l]} (h : ‖s‖ ≤ l ^ B) : ∃ i ∈ Finset.range (l ^ (B + c)), ‖(i : ℚ_[l]) / l ^ B - s‖ ≤ ‖(l : ℚ_[l])‖ ^ c := by
  have p := pow_pos (tendsto_inv_pow_at_top_zero (l := l)) B
  let x : ℤ_[l] := ⟨l ^ B * s, by
    rw [norm_mul, norm_pow, Padic.norm_p, inv_pow]; exact inv_mul_le_one_of_le₀ h (by positivity)⟩
  refine ⟨x.appr (B + c), Finset.mem_range.2 (PadicInt.appr_lt x _), ?_⟩
  have := (PadicInt.norm_le_pow_iff_mem_span_pow _ _).2 (PadicInt.appr_spec (B + c) x)
  rw [lie_representation_of_adjoint_generation, PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_natCast, pow_add, norm_sub_rev] at this
  rw [div_sub' (pow_ne_zero B analytic_at_of_local_condition), norm_div, norm_pow, div_le_iff₀' p]
  exact this
variable {D₀ D : IsHypersurfacePresentation} {M : ℕ} {ε : transform_compatible D.n ℚ_[l]}
theorem exists_subspace_divisor_data {g} (h : g ∈ (bounded_doubled_coordinates l D M).topologicalClosure) {O : Set (transform_compatible D.n ℚ_[l])} (o : O ∈ 𝓝 g) : ∃ α ∈ PeriodIsogenyData D l M, intermediate_field_of_polynomial_hypotheses ℚ_[l] α ∈ O :=
  let ⟨_, a, α, b, c⟩ := mem_closure_iff_nhds.1 h O o
  ⟨α, b, c ▸ a⟩
theorem integral_mvpoly_mem_range {g} (h : ∀ η > 0, ∃ α ∈ PeriodIsogenyData D l M, rational_matrix_point_condition η (complex_linear_map_of_rational α) g) : g ∈ (bounded_doubled_coordinates l D M).topologicalClosure :=
  Metric.mem_closure_iff.2 fun η e => let ⟨α, m, d⟩ := h η e
    ⟨_, ⟨α, m, rfl⟩, by rw [dist_comm, dist_eq_norm]; exact (matrix_norm_lt_iff e).2 d⟩
theorem exists_lattice_element_of_top (norm_sq_mul_pow_le_sum_of_squares : analytic_matrix_data.MatrixNorms_1.compact_domain_coordinate_bound) (pow_100 : SiegelGeometry.valuation_reduction_principle) (exists_square_decomposition_of_quartic : SiegelGeometry.nondegenerate_matrix_conditions) (not_countable_image_ball : UnitRatioConditions D) (M0 : 0 < M) (c : M.Coprime l) {h : complex_coordinate_condition D.n ℚ_[l]}
    (t : projection_sum_smul_eq_self D.L h = ⊤) : ∃ lam ∈ (bounded_doubled_coordinates l D M).topologicalClosure, ∃ h_loc_24045 e, 0 < e ∧ lam * h_loc_24045 = 1 ∧
      ∀ i, ∀ v ∈ wt D.L h i, lam *ᵥ v = ((l : ℚ_[l]) ^ e) ^ i • v := by
  obtain ⟨η, e, H⟩ := ContinuousPrimeFamilies.exists_finite_valuation_neighborhood D l (D.norm_kronecker_eq_mul (3 * M)) (comm_ring_condition.generated_le_of_subset (dvd_mul_right 3 M)) (mem_span_level_differences norm_sq_mul_pow_le_sum_of_squares not_countable_image_ball (by positivity) (dvd_mul_right 3 M))
  have e' := lt_min e one_pos
  have n1 : ∀ g, Lie.ProductFieldAutomorphism D.L g → ‖g - 1‖ < min η 1 → g ∈ (bounded_doubled_coordinates l D M).topologicalClosure := fun g a d => integral_mvpoly_mem_range fun η' p =>
    let ⟨γ, m, d'⟩ := H g a ((matrix_norm_lt_iff e).1 (d.trans_le (min_le_left _ _))) η' p
    ⟨_, mem_period_isogeny_data PrimePeriodMatrices.derivation_finset_prod (comm_ring_condition.generated_le_of_subset (dvd_mul_left M 3) m), d'⟩
  have power_growth_estimate_of_le_pow : ∀ g, Lie.ProductFieldAutomorphism D.L g → rational_matrix_point_condition (min η 1) g 1 → ∃ g' ∈ (bounded_doubled_coordinates l D M).topologicalClosure, g * g' = 1 := fun g a d =>
    let ⟨g', i, _, _, d'⟩ := inv_mem_rational_points (min_le_right _ _) ((matrix_norm_lt_iff e').2 d)
    ⟨g', n1 g' ⟨.of_mul_eq_one _ (mul_eq_one_comm.1 i), SurjectiveParabolicLieEndomorphism.exi_104 a.2 i⟩ d', i⟩
  obtain ⟨a, sp, ha⟩ := derivation_frame_base_change (K := ℚ_[l]) D.mem h
  obtain ⟨s, as, hs⟩ := exists_weight_scaling_automorphism t (analytic_at_of_local_condition (l := l))
  obtain ⟨s', -, hs'⟩ := exists_weight_scaling_automorphism t (inv_ne_zero (analytic_at_of_local_condition (l := l)))
  have i : s * s' = 1 := matrix_ext_of_spanning_weight_spaces t fun k w m => by
    rw [← mulVec_mulVec, hs' k w m, mulVec_smul, hs k w m, smul_smul, ← _root_.mul_zpow, inv_mul_cancel₀ analytic_at_of_local_condition, _root_.one_zpow, one_smul,
      one_mulVec]
  obtain ⟨τ, m, j, v, w, eventually_eq_of_equal_invariants, -, measure_estimate_of_continuous_graph, localize_at_element, exists_monic_division_degree_bound, iterated_directional_deriv, e1, -⟩ := augmented_variable_weight pow_100 exists_square_decomposition_of_quartic D l M s a M0 c ⟨.of_mul_eq_one _ i, as⟩ sp (fun b hb =>
    ⟨by obtain ⟨k, hk⟩ := (ha b hb).1; rw [hs 0 b (mem_generalized_kernel_of_pow_mul_vec_eq_zero t k hk), zpow_zero, one_smul], (ha b hb).2⟩) _ e'
  obtain ⟨v', h_mem_2556, exists_uniform_adjoint_residual_bound⟩ := power_growth_estimate_of_le_pow v measure_estimate_of_continuous_graph exists_monic_division_degree_bound
  obtain ⟨w', h_arg_6387, differential_subsystem_condition⟩ := power_growth_estimate_of_le_pow w localize_at_element iterated_directional_deriv
  have := mul_mem h_mem_2556 (mul_mem (mul_mem (show complex_linear_map_of_rational τ ∈ (bounded_doubled_coordinates l D M).topologicalClosure from subset_closure ⟨τ, m, rfl⟩)
    (n1 v measure_estimate_of_continuous_graph ((matrix_norm_lt_iff e').2 exists_monic_division_degree_bound))) h_arg_6387)
  rw [e1, mul_assoc _ w, differential_subsystem_condition, mul_one, ← mul_assoc, mul_eq_one_comm.1 exists_uniform_adjoint_residual_bound, one_mul] at this
  refine ⟨_, this, s' ^ j, j, eventually_eq_of_equal_invariants, pow_mul_pow_eq_one j i, fun k w m => ?_⟩
  clear this e1 eventually_eq_of_equal_invariants
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, ← mulVec_mulVec, hs k w m, mulVec_smul, ih, smul_smul, pow_succ', _root_.mul_zpow]
set_option maxHeartbeats 800000 in
theorem sig (uniform_bound_self_adjoint_integral_matrix : E.graded_fraction_analytic_polynomial_bound) (not_countable_image_ball : UnitRatioConditions D) (o : PrimePeriodMatrices.AffineRelationSystem D M ε) (M0 : 0 < M) (ad_cube_apply_eq_ad_apply : 3 ∣ M * l) {Z : complex_coordinate_condition D.n ℚ_[l]} {lam h_loc_24045}
    (cl : lam ∈ (bounded_doubled_coordinates l D M).topologicalClosure) (i : lam * h_loc_24045 = 1) (f : ∀ v, ε *ᵥ v = 0 → lam *ᵥ v = v ∧ ad D.L _ Z *ᵥ v = 0)
    (nil : IsNilpotent (ad D.L _ Z)) : ∃ c : ℕ, ∀ B : ℕ, ∀ η > 0, η ≤ 1 → ∃ α₀ ∈ rational_matrix_locus D M ε, ∃ A : Finset (transform_compatible D.n ℚ),
      A.card ≤ l ^ (c * (B + 1)) ∧ (∀ β ∈ A, β ∈ PeriodIsogenyData D l M ∧ polynomial_ideal_point_set_condition (l ^ (c * (B + 1))) β ∧ ∃ s κ, ‖s‖ ≤ l ^ B ∧ ‖κ - 1‖ < η ∧
        intermediate_field_of_polynomial_hypotheses _ β = κ * (determinant_product_equations (ad D.L _ Z) s * lam ^ (2 * D.n * B)) ∧ ∀ v, ε *ᵥ v = 0 → intermediate_field_of_polynomial_hypotheses _ β *ᵥ v = κ *ᵥ v) ∧
      ∀ s : ℚ_[l], ∀ α ∈ PeriodIsogenyData D l M, ‖s‖ ≤ l ^ B → rational_matrix_point_condition 1 (complex_linear_map_of_rational α * determinant_product_equations (ad D.L _ Z) s) 1 → ∃ γ ∈ D.norm_kronecker_eq_mul 3, ∃ β ∈ A, α * α₀ = multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le γ.1 * β := by
  classical
  obtain ⟨e1, c, e2, spe_100⟩ := exists_fields_with_algebra_structures nil
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (max ‖lam‖ ‖h_loc_24045‖) (PrimePeriodMatrices.exists_quartic_decomposition (l := l))
  refine ⟨c + k * (2 * D.n) + 1, fun B η p p1 => ?_⟩
  have embed_doubled_index : ∀ s, determinant_product_equations (ad D.L _ Z) s * determinant_product_equations (ad D.L _ Z) (-s) = 1 := fun s => by rw [determinant_product_equations_add nil, add_neg_cancel, ex_zero_2]
  have ei' := fun s => mul_eq_one_comm.1 (embed_doubled_index s)
  have h_mem_1339 := pow_mem cl (2 * D.n * B)
  have h_loc_4653 := pow_mul_pow_eq_one (2 * D.n * B) i
  have h_loc_18876 := fun v u => fixed_ideal_epsilon_pow (f v u).1 (2 * D.n * B)
  have h_loc_956 := norm_pow_le_pow_of_le (max_lt_iff.1 hk).1.le (2 * D.n * B)
  have h_loc_461 := norm_pow_le_pow_of_le (max_lt_iff.1 hk).2.le (2 * D.n * B)
  generalize lam ^ (2 * D.n * B) = Λ at h_mem_1339 h_loc_4653 h_loc_18876 h_loc_956
  generalize h_loc_24045 ^ (2 * D.n * B) = Λ' at h_loc_4653 h_loc_461
  have arithmetic_lie_lift : ∀ a g b : transform_compatible D.n ℚ_[l], a * g * b = 1 → {x | ‖a * x * b - 1‖ < η} ∈ 𝓝 g := fun a g b e =>
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (show ‖a * g * b - 1‖ < η by rwa [e, sub_self, norm_zero])
  obtain ⟨α₀, a1, a2⟩ := exists_subspace_divisor_data h_mem_1339 ((biInter_finset_mem (Finset.range (l ^ (B + c)))).2 fun (j : ℕ) _ => arithmetic_lie_lift (determinant_product_equations (ad D.L _ Z) (-(j / l ^ B))) Λ
    (Λ' * determinant_product_equations (ad D.L _ Z) (j / l ^ B)) (by rw [mul_assoc, ← mul_assoc Λ, h_loc_4653, one_mul, ei']))
  replace a2 := Set.mem_iInter₂.1 a2
  choose β evr_100 blm_100 using fun s => exists_subspace_divisor_data (integral_mvpoly_mem_range (ad_smul_of_comm_ring (L := D.L) (-s) Z ▸ uniform_bound_self_adjoint_integral_matrix D l M (-s • Z) not_countable_image_ball M0 o.eventually_distance_bound_of_rationality (ad_smul_of_comm_ring (L := D.L) (-s) Z ▸
    nil.smul _))) (arithmetic_lie_lift 1 _ (determinant_product_equations (ad D.L _ Z) s) (by rw [one_mul, ei']))
  simp only [Set.mem_setOf_eq, one_mul] at a2 blm_100
  have norm_sq_mul_pow_le_sum_of_squares : ∀ x y : transform_compatible D.n ℚ_[l], ‖x‖ ≤ l ^ (c * (B + 1)) → ‖y‖ ≤ (l ^ k) ^ (2 * D.n * B) →
      ‖x‖ * ‖y‖ ≤ l ^ ((c + k * (2 * D.n) + 1) * (B + 1)) := fun x y u v => (mul_le_mul u v (norm_nonneg _) (by positivity)).trans (by
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ (PrimePeriodMatrices.exists_quartic_decomposition (l := l)).le (by nlinarith [Nat.zero_le (k * D.n)]))
  refine ⟨α₀, ?_, (Finset.range (l ^ (B + c))).image fun j : ℕ => β (j / l ^ B) * α₀, Finset.card_image_le.trans
    ((Finset.card_range _).trans_le (Nat.pow_le_pow_right PrimePeriodMatrices.derivation_finset_prod (by nlinarith [Nat.zero_le (k * D.n), Nat.zero_le (k * D.n * B)]))),
    fun _ u => ?_, fun s α u v w => ?_⟩
  · have := a2 0 (Finset.mem_range.2 (derivation_finset_prod _))
    rw [Nat.cast_zero, zero_div, neg_zero, ex_zero_2, one_mul, mul_one] at this
    obtain ⟨κ', j, q, q', -⟩ := inv_mem_rational_points p1 this
    have f1 : Λ * (1 - ε) = 1 - ε := ext_iff_mulVec.2 fun v => (mulVec_mulVec _ _ _).symm.trans (h_loc_18876 _ (by
      rw [mulVec_mulVec, mul_sub, mul_one, o.pl.1.1, sub_self, zero_mulVec]))
    have e : intermediate_field_of_polynomial_hypotheses _ α₀ * Λ' * (1 - ε) = (1 - ε) * intermediate_field_of_polynomial_hypotheses _ α₀ := by
      rw [o.adjoint_commutator_estimate a1, mul_assoc]
      exact congrArg _ ((congrArg _ f1).symm.trans (by rw [← mul_assoc, mul_eq_one_comm.1 h_loc_4653, one_mul]))
    have e' : κ' * _ * intermediate_field_of_polynomial_hypotheses ℚ_[l] α₀⁻¹ = κ' * _ * intermediate_field_of_polynomial_hypotheses ℚ_[l] α₀⁻¹ := congrArg (κ' * · * intermediate_field_of_polynomial_hypotheses ℚ_[l] α₀⁻¹) e
    rw [← mul_assoc κ', mul_eq_one_comm.1 j, one_mul, mul_assoc κ', mul_assoc (1 - ε), ← map_mul,
      mul_nonsing_inv _ a1.2.1.choose_spec.2.1.isUnit, map_one, mul_one] at e'
    exact (PrimePeriodMatrices.padic_transform_and_inverse_bounds o.pl).2 ⟨a1, (congrArg norm e).ge.trans (norm_mul_le_one q (PrimePeriodMatrices.nat_cast_add_one_ne_zero o.pl)), (congrArg norm e').trans_le (norm_mul_le_one q' (PrimePeriodMatrices.nat_cast_add_one_ne_zero o.pl))⟩
  · obtain ⟨j, u', rfl⟩ := Finset.mem_image.1 u
    clear u
    have exists_subst_hom_preserving_constant : ‖(j : ℚ_[l]) / l ^ B‖ ≤ l ^ B := by
      rw [norm_div, norm_pow, Padic.norm_p, inv_pow, div_inv_eq_mul]
      exact mul_le_of_le_one_left (by positivity) (norm_natCast_le_one _ j)
    have local_test_mul_left := mul_mem_analytic_subring p1 (blm_100 (j / l ^ B)) (a2 j u')
    have m := PrimePeriodMatrices.period_isogeny_mul (evr_100 (j / l ^ B)) a1
    generalize (j : ℚ_[l]) / l ^ B = s at exists_subst_hom_preserving_constant local_test_mul_left m
    obtain ⟨κ', sec_103, q, q', -⟩ := inv_mem_rational_points p1 local_test_mul_left
    have e : intermediate_field_of_polynomial_hypotheses _ (β s * α₀) = intermediate_field_of_polynomial_hypotheses _ (β s) * determinant_product_equations (ad D.L ℚ_[l] Z) s * (determinant_product_equations (ad D.L ℚ_[l] Z) (-s) * intermediate_field_of_polynomial_hypotheses _ α₀ * (Λ' * determinant_product_equations (ad D.L _ Z) s)) * (determinant_product_equations (ad D.L ℚ_[l] Z) (-s) * Λ) := by
      simp only [map_mul, mul_assoc, ← mul_assoc (determinant_product_equations (ad D.L ℚ_[l] Z) s), embed_doubled_index, one_mul, mul_eq_one_comm.1 h_loc_4653, mul_one]
    refine ⟨m, (PrimePeriodMatrices.ideal_point_iff_norm_bounds m).2 ⟨?_, ?_⟩, -s, _, (norm_neg s).trans_le exists_subst_hom_preserving_constant, local_test_mul_left, e, fun v z => by
      rw [e, ← mulVec_mulVec, ← mulVec_mulVec v, h_loc_18876 v z, e1 _ v (f v z).2]⟩
    · exact e ▸ (padic_value_prime_zpow q _).trans ((norm_mul_le _ _).trans (norm_sq_mul_pow_le_sum_of_squares _ _ (spe_100 B _ ((norm_neg s).trans_le exists_subst_hom_preserving_constant)) h_loc_956))
    · rw [map_inverse_eq_of_mul_eq_one (g := Λ' * determinant_product_equations (ad D.L _ Z) s * κ') m.2.1.choose_spec.2.1 (by
        rw [e, mul_assoc, mul_assoc _ Λ, mul_assoc Λ', ← mul_assoc Λ, h_loc_4653, one_mul, ← mul_assoc (determinant_product_equations (ad D.L ℚ_[l] Z) (-s)) _ κ', ei', one_mul, sec_103])]
      exact (galois_valuation_estimate q' _).trans ((norm_mul_le _ _).trans ((mul_comm _ _).trans_le (norm_sq_mul_pow_le_sum_of_squares _ _ (spe_100 B _ exists_subst_hom_preserving_constant) h_loc_461)))
  · obtain ⟨j, derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := eq_zero_of_grid_vanishing B c v
    obtain ⟨κ', sec_103, -, -, q⟩ := inv_mem_rational_points le_rfl ((blm_100 (j / l ^ B)).trans_le p1)
    have d := (evr_100 (j / l ^ B)).2.1.choose_spec.2.1
    have := mul_mem_analytic_subring le_rfl (mul_mem_analytic_subring le_rfl ((matrix_norm_lt_iff one_pos).2 w) (e2 _ deriv_eq_sub_base_value)) q
    rw [mul_assoc (complex_linear_map_of_rational α), determinant_product_equations_add nil, add_sub_cancel, mul_assoc, ← map_inverse_eq_of_mul_eq_one d ((mul_assoc _ _ _).symm.trans sec_103)] at this
    obtain ⟨γ, g1, g2⟩ := (PrimePeriodMatrices.padic_bound_iff_exists_level_lift (a := 1) o.eventually_distance_bound_of_rationality (PrimePeriodMatrices.period_isogeny_mul u (PrimePeriodMatrices.doubled_coordinates_bound (evr_100 (j / l ^ B))))).1 ((padic_inv_norm_le_of_dvd (by positivity)).2 fun a b => by
      rw [pow_one, ← _root_.zpow_neg_one (l : ℝ), Padic.norm_le_pow_iff_norm_lt_pow_add_one, neg_add_cancel, zpow_zero, map_mul]
      exact (matrix_norm_lt_iff one_pos).1 this a b)
    refine ⟨γ, comm_ring_condition.generated_le_of_subset (by rwa [pow_one]) g1, _, Finset.mem_image_of_mem _ derivation_coordinate_eq_sum, ?_⟩
    rw [show multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le γ.1 = _ from g2, mul_assoc, ← mul_assoc _ _ α₀, nonsing_inv_mul _ d.isUnit, one_mul]
end finite_scale_index.E7
