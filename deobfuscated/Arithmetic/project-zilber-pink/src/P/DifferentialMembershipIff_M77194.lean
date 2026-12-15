import P.TrdegOfIndependentCoordinatePolynomial_M26805
import P.MemOfCoordinateExtension_M41291

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace finite_scale_index.analytic_matrix_data.MatrixEvaluation
open Matrix Complex Filter Topology Set Pointwise
open analytic_on_complex_ball.P (exists_bounded_polynomial_coefficients one_le_log_norm_discr_sum)
variable {D : IsHypersurfacePresentation} {r j : ℕ} {θ : complex_coordinate_condition D.n ℝ → Fin r → ℂ} {f : differential_generation_condition D} {p : complex_coordinate_condition D.n ℝ}

theorem mem_affine_pullback_of_polynomial_growth (h : D.DifferentiablePointGerm f) (m : ∀ i, (θ · i) ∈ D.affine_pullback_mem) {C : ℝ} (c0 : 0 ≤ C) (b : ∀ x ∈ D.X, ‖f x‖ ≤ C * (1 + ‖θ x‖) ^ j) :
    f ∈ D.affine_pullback_mem := by
  choose B n e using fun i => (m i).2
  refine ⟨h, C * (1 + ∑ i, |B i|) ^ j, (∑ i, n i) * j, fun x hx => (b x hx).trans ?_⟩
  rw [mul_assoc, pow_mul, ← mul_pow, add_mul, one_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add (one_le_pow₀ (one_le_log_norm_discr_sum x))
    ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (e i x hx).trans (mul_le_mul ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |B i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))) (pow_le_pow_right₀ (one_le_log_norm_discr_sum x)
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))) (by positivity) (by positivity)))) j) c0
theorem differential_membership_iff {r₀ l : ℝ} {𝒜 : Set (transform_compatible D.n ℚ)} (tendsto_inv_pow_at_top_zero : 0 < r₀) (l1 : 1 < l)
    (commuting_span_involution_bound : ∀ r ≥ r₀, block_diagonal_adjoint D p (l * r) ⊆ ⋃ a ∈ 𝒜, (exists_positive_trace_ratio a).mulVec '' block_diagonal_adjoint D p r) :
    ∀ y ∈ D.X, ∀ᶠ m : ℕ in atTop, ∃ w ∈ 𝒜 ^ m, ∃ x ∈ block_diagonal_adjoint D p r₀, exists_positive_trace_ratio w *ᵥ x = y := by
  have k : ∀ m : ℕ, ∀ y ∈ block_diagonal_adjoint D p (l ^ m * r₀), ∃ w ∈ 𝒜 ^ m, ∃ x ∈ block_diagonal_adjoint D p r₀, exists_positive_trace_ratio w *ᵥ x = y := fun m => by
    induction m with
    | zero => exact fun y h => ⟨1, by simp, y, by simpa using h, by rw [L.trace_ratio_one, one_mulVec]⟩
    | succ m ih =>
      intro y h
      rw [pow_succ', mul_assoc] at h
      obtain ⟨a, q, x, h', rfl⟩ := mem_iUnion₂.1 (commuting_span_involution_bound _ (le_mul_of_one_le_left tendsto_inv_pow_at_top_zero.le (one_le_pow₀ l1.le)) h)
      obtain ⟨w, s, x, t, rfl⟩ := ih x h'
      exact ⟨a * w, pow_succ' 𝒜 m ▸ Set.mul_mem_mul q s, x, t, by rw [L.matrix_transform_mul_1, mulVec_mulVec]⟩
  exact fun y hy => (((tendsto_pow_atTop_atTop_of_one_lt l1).atTop_mul_const tendsto_inv_pow_at_top_zero).eventually_gt_atTop _).mono
    fun m h => k m y ⟨hy, h⟩
theorem rational_matrix_of_mem_pow {S : Set (transform_compatible D.n ℚ)} (o : rational_transform_condition_1 D 1) (h : ∀ a ∈ S, rational_transform_condition_1 D a) (m : ℕ) : ∀ w ∈ S ^ m, rational_transform_condition_1 D w := by
  induction m with
  | zero => exact fun w q => (Set.mem_one.1 (pow_zero S ▸ q)).symm ▸ o
  | succ m ih =>
    rw [pow_succ]
    rintro _ ⟨a, s, b, t, rfl⟩
    exact ProjectiveCoordinates.matrix_cast_mul_1 (ih a s) (h b t)

theorem analytic_matrix_criterion (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (jacobian_matrix_identity : analytic_continuity_condition_9) (complex_of_rooted_direction_system : theta_relations_field_condition) (det_pow_mul_prod_det_eq : analytic_differentiability_condition_5) (rk : etale_solution_power_invariance) (affine_lie_morphism_of_torsion_fixed : compatible_etale_solutions_in_towers) (bounded_aeval_int : adjoint_dilate_cover) (blm_100 : analytic_polynomial_hypothesis_8) (polynomial_continuity_condition_holds_1 : F.polynomial_continuity_condition_4)
    (el : orthogonal_splitting_polynomial_estimate) (weierstrass_invariants_and_torsion_mem : analytic_substitution_condition_2) (e1 : global_etale_solution_extension) : analytic_polynomial_growth_condition_1 := by
  intro D K k r θ B ι _ j f 𝒢 Q hf g1 g2 bracket_quadratic_form_le definable_formula_exists_arrays
  obtain ⟨p, -, hp⟩ := closure_nonempty_iff.1 ⟨_, (polynomial_continuity_condition_holds_1 D).2.2 ⊤ _ ⟨exists_bounded_polynomial_coefficients, fun _ _ _ _ => trivial, L.mem_derivation_residue_set_top⟩⟩
  obtain ⟨U, u, R⟩ := weierstrass_invariants_and_torsion_mem D K k r θ B p hp
  obtain ⟨r₀, l, n, l1, sub, 𝒜, a1, a2, a3, commuting_span_involution_bound⟩ := (bounded_aeval_int D p hp.1).2.2.2 U u
  have bounded_relation_complexity_of_section_coordinate := fun g (h : rational_transform_condition_1 D g) => analytic_matrix_data.K.finite_family_of_ordered_iso h.1
  have exists_uniform_adjoint_residual_bound : ∀ g, rational_transform_condition_1 D g → ∀ x, exists_positive_trace_ratio g⁻¹ *ᵥ exists_positive_trace_ratio g *ᵥ x = x := fun g h x => by
    rw [mulVec_mulVec, mul_eq_one_comm.1 (analytic_matrix_data.K.trace_ratio_mul_inverse h.1), one_mulVec]
  have wd := differential_membership_iff ((Nat.cast_nonneg _).trans_lt n) l1 commuting_span_involution_bound
  obtain ⟨m, h1, h2⟩ := (((eventually_all_finite g1).2 fun g q => wd _ ((bounded_relation_complexity_of_section_coordinate g (g2 g q)).2 p hp.1)).and
    ((eventually_all_finite bracket_quadratic_form_le).2 fun q h => wd q (definable_formula_exists_arrays q h).1)).exists
  choose! w tez_100 x x1 deformed_anticommutator using h1
  choose! v v1 z map_zeta_ratio_inv_action determinant_product_equations_of_fintype using h2
  have eventually_eq_chart_transition := rational_matrix_of_mem_pow (a3 1 a2).1 (fun a h => (a3 a h).1) m
  obtain ⟨S, s0, s1, s, s2⟩ : ∃ S : Set (transform_compatible D.n ℚ), S.Finite ∧ 𝒜 ⊆ S ∧ (∀ a ∈ S, rational_transform_condition_1 D a ∧ exists_positive_trace_ratio a *ᵥ p ∈ block_diagonal_adjoint D p r₀) ∧
      𝒢 ⊆ S ^ (m + 1) := by
    refine ⟨_, a1.union (g1.image fun g => (w g)⁻¹ * g), subset_union_left, ?_, fun g h => ?_⟩
    · rintro _ (h | ⟨g, h, rfl⟩)
      · exact a3 _ h
      · exact ⟨ProjectiveCoordinates.matrix_cast_mul_1 (ProjectiveCoordinates.matrix_mul_inv_and_inv_mul (eventually_eq_chart_transition _ (tez_100 g h))) (g2 g h), by
          rw [L.matrix_transform_mul_1, ← mulVec_mulVec, ← deformed_anticommutator g h, exists_uniform_adjoint_residual_bound _ (eventually_eq_chart_transition _ (tez_100 g h))]; exact x1 g h⟩
    · rw [pow_succ]
      exact ⟨_, pow_subset_pow_left subset_union_left (tez_100 g h), _, .inr ⟨g, h, rfl⟩, (mul_assoc _ _ _).symm.trans (by
        rw [ProjectiveCoordinates.rational_matrix_mul_inv (eventually_eq_chart_transition _ (tez_100 g h)), one_mul])⟩
  have image_mem_span := rational_matrix_of_mem_pow (a3 1 a2).1 fun a h => (s a h).1
  have up : ∀ i ≤ m + 1, S ^ i ⊆ S ^ (m + 1) := fun i => pow_subset_pow_right (s1 a2)
  have : ∀ i : ℕ, (S ^ i).Finite := fun i => by
    induction i with
    | zero => exact pow_zero S ▸ finite_one
    | succ i ih => exact pow_succ S i ▸ ih.mul s0
  have := (this (m + 1)).fintype
  obtain ⟨J, F, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, f1, f2⟩ : ∃ (J : Fin r ⊕ ι → ℕ) (F : Fin r ⊕ ι → differential_generation_condition D), (∀ i, k * J (.inl i) = k) ∧ (∀ i, J (.inr i) = j i) ∧
    (∀ i, F (.inl i) = (θ · i)) ∧ ∀ i, F (.inr i) = f i := ⟨Sum.elim (fun _ => 1) j, Sum.elim (fun i => (θ · i)) f,
      fun _ => mul_one k, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have r1 : ∀ a, FinitelyGeneratedRelAlgClosedBase D (k * J a) (F a) := by
    rintro (i | i)
    · rw [derivation_coordinate_eq_sum, f1]; exact finite_evaluation_comparison cn B i
    · rw [deriv_eq_sub_base_value, f2]; exact hf i
  have r2 := fun a : ↥(S ^ (m + 1)) × (Fin r ⊕ ι) => weight_transform_theta rk K B (dvd_mul_right _ _) (r1 a.2) (image_mem_span _ _ a.1.2)
  obtain ⟨op, ist_100, -⟩ := blm_100 D p hp.1 r₀
  have p0 := (ist_100 n).1
  refine (R _ _ _ S r2 s0 (fun a h => ⟨(s a h).1, sub (s a h).2⟩) (z '' Q) (image_subset_iff.2 fun q h => sub (map_zeta_ratio_inv_action q h))
    (bracket_quadratic_form_le.image _) (forall_mem_image.2 fun q h => ?_)).mono fun σ ⟨θ', F', h⟩ => ?_
  · obtain ⟨α, a, -⟩ := ((el D).1 q (definable_formula_exists_arrays q h)).2.1 0 (zero_mem _) _ univ_mem
    have := (ProjectiveCoordinates.complexity_bound_conjugate (ProjectiveCoordinates.matrix_mul_inv_and_inv_mul (eventually_eq_chart_transition _ (v1 q h))) a).2.1
    rwa [show exists_positive_trace_ratio (v q)⁻¹ *ᵥ q = z q from (congrArg _ (determinant_product_equations_of_fintype q h)).symm.trans (exists_uniform_adjoint_residual_bound _ (eventually_eq_chart_transition _ (v1 q h)) _)] at this
  obtain ⟨c, ⟨rfl, rfl, curve_point_vanishing_of_fiber_hypotheses⟩, -, integer_ring_criterion_of_saturation, curve_point_bound_of_auxiliary_bounds⟩ := h p (sub p0)
  obtain ⟨θ₁, t1, t2, matrix_submodule_bound_combined⟩ := e1 D K k r θ B c θ' r₀ l 𝒜 n l1 a1 a2 curve_point_vanishing_of_fiber_hypotheses (fun a q => ⟨(a3 a q).1, (a3 a q).2,
    (curve_point_bound_of_auxiliary_bounds rfl a (s1 q)).1⟩) commuting_span_involution_bound fun x q => (h x (sub q)).imp fun d a => a.1
  obtain ⟨Φ, h_loc_3617, h_mem_2215⟩ := affine_lie_morphism_of_torsion_fixed D K k r θ B c θ₁ D.X _ _ _ number_field_generation_bounds_self (bounded_aeval_int D _ hp.1).2.1 matrix_submodule_bound_combined hp.1 (EtaleSolution.symplectic_similitude_restriction jacobian_matrix_identity ⟨rfl, rfl, curve_point_vanishing_of_fiber_hypotheses⟩ op p0 t1).2.2 r2
  have hΦ : ∀ a, ∀ x ∈ D.X, analytic_at_point D (Φ a) x := fun a x q => (h_mem_2215 x q).elim fun d e => e.1.2.1 ▸ integral_of_derivation_valuation_bounds jacobian_matrix_identity (e.2 a)
  have e0 : ∀ a, EqOn (F' a) (Φ a) (block_diagonal_adjoint D c.y' r₀) := fun a => (det_pow_mul_prod_det_eq D _).2.2 _ _ op
    (inter_self (block_diagonal_adjoint D c.y' r₀) ▸ (bounded_aeval_int D _ hp.1).2.2.1 _ hp.1 r₀) (fun y q => ⟨(h y (sub q)).elim fun d e =>
      e.1.2.1 ▸ integral_of_derivation_valuation_bounds jacobian_matrix_identity (e.2.2.1 a), hΦ a y q.1⟩) _ p0 ((paired_splitting_comparison jacobian_matrix_identity (integer_ring_criterion_of_saturation a)).1 (h_loc_3617 a))
  have o : 1 ∈ S ^ (m + 1) := one_mem_pow (s1 a2)
  have s1' : ∀ w φ, EqOn (height_estimate_of_quartic_duplication D (exists_positive_trace_ratio 1) w φ) φ D.X := fun w φ y q => L.trace_ratio_one.symm ▸ analytic_matrix_data.K.variable_sub_one_mem cn q
  have E : ∀ a, ∀ i ≤ m + 1, ∀ u ∈ S ^ i, ∀ hu, EqOn (Φ (⟨u, hu⟩, a)) (height_estimate_of_quartic_duplication D (exists_positive_trace_ratio u) (k * J a) (Φ (⟨1, o⟩, a))) D.X := fun a i => by
    induction i with
    | zero =>
      intro _ u q hu
      obtain rfl := Set.mem_one.1 (pow_zero S ▸ q)
      exact (s1' _ _).symm
    | succ i ih =>
      rw [pow_succ S i]
      rintro le _ ⟨u, q, b, t, rfl⟩ hu y hy
      have hu' := up i (Nat.le_of_succ_le le) q
      have norm_leading_coeff_mul_le := bounded_relation_complexity_of_section_coordinate b (s b t).1
      have e : ∀ φ, EqOn (height_estimate_of_quartic_duplication D (exists_positive_trace_ratio b) (k * J a) (height_estimate_of_quartic_duplication D (exists_positive_trace_ratio u) (k * J a) φ)) (height_estimate_of_quartic_duplication D (exists_positive_trace_ratio (u * b)) (k * J a) φ) D.X :=
        fun φ y q => (L.matrix_transform_mul_1 u b).symm ▸ analytic_matrix_data.K.weight_action_mul cn _ norm_leading_coeff_mul_le q
      exact ((det_pow_mul_prod_det_eq D _).2.2 _ _ number_field_generation_bounds_self isPreconnected_connectedComponentIn (fun y q => ⟨hΦ _ y q, (h_mem_2215 _ (norm_leading_coeff_mul_le.2 y q)).elim fun d e =>
        exists_bounded_automorphy_factor_1 cn jacobian_matrix_identity complex_of_rooted_direction_system norm_leading_coeff_mul_le q e.1.2.1 (e.2 (⟨u, hu'⟩, a))⟩) _ hp.1 (((paired_splitting_comparison jacobian_matrix_identity (h_loc_3617 (⟨_, hu⟩, a))).1 (symmetric_lift_of_box jacobian_matrix_identity ((curve_point_bound_of_auxiliary_bounds rfl b t).2 (⟨u, hu'⟩, a))
          (e _))).trans (slash_eventually_eq norm_leading_coeff_mul_le ((e0 _).eventuallyEq_of_mem (op _ (s b t).2).2))) hy).trans
        ((congrArg (· / _) (ih (Nat.le_of_succ_le le) u q hu' (norm_leading_coeff_mul_le.2 y hy))).trans (e _ hy))
  have M : ∀ a, Φ (⟨1, o⟩, a) ∈ D.affine_pullback_mem := fun a => (int jacobian_matrix_identity rk B (r2 (⟨1, o⟩, a)) c.σ).elim fun C b =>
    mem_affine_pullback_of_polynomial_growth ((det_pow_mul_prod_det_eq D _).1.2 (hΦ _)) t2 b.1 fun x q => (h_mem_2215 x q).elim fun d e => b.2 x d _ _ e.1 (e.2 _)
  have A : ∀ d : RationalAndLocalMatrixData D, (∀ a, K.J d (k * J a) (F a) (Φ (⟨1, o⟩, a))) → K.theta_pair_condition d k θ (fun x i => Φ (⟨1, o⟩, .inl i) x) ∧
      ∀ i, K.J d (k * j i) (f i) (Φ (⟨1, o⟩, .inr i)) := fun d e =>
    ⟨fun i => by simpa only [derivation_coordinate_eq_sum, f1] using e (.inl i), fun i => by simpa only [deriv_eq_sub_base_value, f2] using e (.inr i)⟩
  refine ⟨fun x i => Φ (⟨1, o⟩, .inl i) x, fun i => Φ (⟨1, o⟩, .inr i), fun i => M _, fun i => M _, fun y hy => ?_⟩
  obtain ⟨d, d1, d2⟩ := h_mem_2215 y hy
  have d3 := A d fun a => symmetric_lift_of_box jacobian_matrix_identity (d2 (⟨1, o⟩, a)) (s1' _ _)
  refine ⟨?_, d, ⟨d1.1, d1.2.1, d3.1⟩, d3.2, fun g q => ?_⟩
  · by_cases q : y ∈ Q
    · obtain ⟨d, ⟨evr_100, blm_100, -⟩, def_100, par_102, -⟩ := h _ (sub (map_zeta_ratio_inv_action y q))
      have wed_100 := up m m.le_succ (pow_subset_pow_left s1 (v1 y q))
      have is_analytic_over_of_involution_preserving := bounded_relation_complexity_of_section_coordinate _ (image_mem_span _ _ wed_100)
      obtain ⟨e, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4⟩ := exists_transformed_matrix_data (K := K) cn jacobian_matrix_identity complex_of_rooted_direction_system is_analytic_over_of_involution_preserving d
      have := A e fun a => ad_intertwine_mul_vec jacobian_matrix_identity (u4 _ _ _ (ad_intertwine_mul_vec jacobian_matrix_identity (par_102 (⟨_, wed_100⟩, a)) op (blm_100.symm ▸ map_zeta_ratio_inv_action y q) fun x t =>
        (e0 _ t).trans (E a _ le_rfl _ wed_100 wed_100 t.1))) number_field_generation_bounds_self e.ok.2.1 (analytic_growth_of_local_bounds cn is_analytic_over_of_involution_preserving)
      exact ⟨e, ⟨u1.trans evr_100, by rw [triple_sub_one_mul_eq_zero, blm_100, determinant_product_equations_of_fintype y q], this.1⟩, fun _ => by rw [mem_subfield_of_algebraic_sequence, def_100 ⟨y, q, rfl⟩, determinant_product_equations_of_fintype y q], this.2⟩
    · exact ⟨d, ⟨d1.1, d1.2.1, d3.1⟩, fun t => (q t).elim, d3.2⟩
  · have := fun a => ad_intertwine_mul_vec jacobian_matrix_identity (d2 (⟨g, s2 q⟩, a)) number_field_generation_bounds_self d.ok.2.1 (E a _ le_rfl g (s2 q) _)
    exact ⟨fun i => by have := this (.inl i); rwa [derivation_coordinate_eq_sum, f1] at this, fun i => by simpa only [deriv_eq_sub_base_value, f2] using this (.inr i)⟩

end finite_scale_index.analytic_matrix_data.MatrixEvaluation
