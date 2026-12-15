import P.PolynomialExpressionBoundMapOfMonomial_M09576

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix
open Matrix Complex SiegelGeometry Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial Sum

def exists_fraction_of_adjoin_eq {G : ℕ} (F : upper_half_plane_relation G ℂ) (A B : WittCoordinateLift G) : Matrix (power_series_order_ideal G) (Fin G) ℂ := F * (fromRows A B : Matrix (power_series_order_ideal G) (Fin G) ℂ)
theorem affine_coordinate_expansion {G n : ℕ} (F : upper_half_plane_relation G ℂ) (t : Fin n → ℂ) (Ξ : Fin n → WittCoordinateLift G) (a : power_series_order_ideal G) (j : Fin G) :
    exists_fraction_of_adjoin_eq F 1 (∑ s, t s • Ξ s) a j = exists_fraction_of_adjoin_eq F 1 0 a j + ∑ s, t s * exists_fraction_of_adjoin_eq F 0 (Ξ s) a j := by
  have : fromRows (1 : WittCoordinateLift G) (∑ s, t s • Ξ s) = fromRows 1 0 + ∑ s, t s • fromRows 0 (Ξ s) := by
    ext (a | a) a' <;> simp [Matrix.sum_apply]
  rw [exists_fraction_of_adjoin_eq, this, Matrix.mul_add, Matrix.mul_sum, Matrix.add_apply, Matrix.sum_apply]
  simp only [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, exists_fraction_of_adjoin_eq]
theorem stacked_period_matrix_mul_apply {G : ℕ} (T k : WittCoordinateLift G) (i j : Fin G) :
    (stacked_period_matrix T * k) (inl i) j = (T * k) i j ∧ (stacked_period_matrix T * k) (inr i) j = k i j := by simp [stacked_period_matrix, fromRows_mul]
theorem linear_map_matrix_eq_basis_sum {G n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (f : (Fin n → ℂ) →L[ℂ] analytic_index G) (Λ : WittCoordinateLift G →ₗ[ℂ] V)
    (a : Fin n → ℂ) : Λ (Matrix.of (f a)) = ∑ j, a j • Λ (Matrix.of (f (Pi.single j 1))) := by
  have : Matrix.of (f a) = ∑ j, a j • Matrix.of (f (Pi.single j 1)) := by
    conv_lhs => rw [pi_eq_sum_univ' a, map_sum]
    ext i j
    simp only [map_smul, of_apply, Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply, Matrix.smul_apply]
  simp only [this, map_sum, map_smul]
theorem analytic_matrix_bound_of_independence (l : ComplexMatrixIdentities) {M : ℕ} {𝔲 : Sub r} (D : dist_le_of_observable_family_close g r M 𝔲) {𝔮 : Lie (g + r)} (hu : bounded_doubled_coordinates g 𝔲 ≤ 𝔮) {u z : ℕ}
    {S : Fin u → IteratedIdealBounds r ℚ} (S1 : ∀ i, S i ∈ 𝔲) (paired_coordinate_locus_1 : ∀ a : Fin u → ℂ, ∑ i, a i • exists_nonzero_twisted_power_sum (exists_positive_trace_ratio (S i)) = 0 → ∀ i, a i = 0)
    {p : WittCoordinateLift (g + r)} {β : (Fin z → ℂ) → WittCoordinateLift (g + r)} {ρ : ℝ} (hρ : 0 < ρ)
    (evr_100 : ∀ i j, AnalyticOnNhd ℂ (fun w => β w i j) (Metric.ball 0 ρ))
    (blm_100 : ∀ w ∈ Metric.ball (0 : Fin z → ℂ) ρ, SmallRangeSequence 𝔮 (β w) ∧ β w ∈ D.exists_column_choice_for_det_product F.Alg_100 p ∧
      ∀ y, Matrix.of (fderiv ℂ (fun w i j => β w i j) w y) ∈ eval_eq_sum_of_degree_cover (bounded_doubled_coordinates g 𝔲) (β w) → y = 0) :
    ∃ B : (Fin (z + u) → ℂ) → analytic_index (g + r), ∀ w ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ, AnalyticAt ℂ B w ∧
      (SmallRangeSequence 𝔮 (Matrix.of (B w)) ∧ Matrix.of (B w) ∈ D.exists_column_choice_for_det_product F.Alg_100 p) ∧ (∀ a, fderiv ℂ B w a = 0 → ∀ i, a i = 0) ∧
      ∀ i, Matrix.of (fderiv ℂ B w (Pi.single (Fin.natAdd z i) 1)) = idempotent_glue_mul g ((Real.pi * I : ℂ)⁻¹ • exists_nonzero_twisted_power_sum (exists_positive_trace_ratio (S i))) := by
  let S' : Fin u → WittCoordinateLift r := fun i => (Real.pi * I : ℂ)⁻¹ • exists_nonzero_twisted_power_sum (exists_positive_trace_ratio (S i))
  let R : (Fin (z + u) → ℂ) →L[ℂ] Fin z → ℂ := ContinuousLinearMap.pi fun i => .proj (Fin.castAdd u i)
  let L : (Fin (z + u) → ℂ) →L[ℂ] analytic_index (g + r) :=
    ∑ i, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) (Fin.natAdd z i)).smulRight (fun a a' => idempotent_glue_mul g (S' i) a a')
  have eL : ∀ w, Matrix.of (L w) = idempotent_glue_mul g (∑ i, w (Fin.natAdd z i) • S' i) := fun w => by
    refine Eq.trans ?_ (map_sum (witt_coordinate_inclusion g r) _ _).symm
    simp only [map_smul, L, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply]
    rfl
  let B : (Fin (z + u) → ℂ) → analytic_index (g + r) := fun w => (fun a a' => β (R w) a a') + L w
  have hR : ∀ w ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ, R w ∈ Metric.ball (0 : Fin z → ℂ) ρ := fun w hw => by
    rw [mem_ball_zero_iff, pi_norm_lt_iff hρ] at hw ⊢
    exact fun i => hw _
  have h_loc_8253 : ∀ w ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ, AnalyticAt ℂ (fun s a a' => β s a a') (R w) := fun w hw =>
    analytic_at_of_entries fun i j => evr_100 i j _ (hR w hw)
  have integral_mem_local_ring : ∀ w ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ, AnalyticAt ℂ B w := fun w hw =>
    ((h_loc_8253 w hw).comp (R.analyticAt w)).add (L.analyticAt w)
  have spec_sup_to_inverse : ∀ w ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ, ∀ y,
      fderiv ℂ B w y = fderiv ℂ (fun s a a' => β s a a') (R w) (R y) + L y := fun w hw y => by
    have : HasFDerivAt B _ w := ((h_loc_8253 w hw).differentiableAt.hasFDerivAt.comp w R.hasFDerivAt).add L.hasFDerivAt
    rw [this.fderiv]; rfl
  have mul_pair_indexed_matrix_apply : ∀ w ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ, SmallRangeSequence 𝔮 (Matrix.of (B w)) ∧ Matrix.of (B w) ∈ D.exists_column_choice_for_det_product F.Alg_100 p :=
    fun w hw => by
      obtain ⟨x1, deformed_anticommutator, -⟩ := blm_100 _ (hR w hw)
      have y : Matrix.of (B w) ∈ analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) (β (R w)) := by
        rw [(((l.module_condition_1 g r).2.2 _ x1.1).2.2.2.2.2 𝔲 D.symm).2.2.2]
        refine ⟨∑ i, w (Fin.natAdd z i) • S' i, sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span
          ⟨S i, S1 i, by ext; simp [exists_nonzero_twisted_power_sum, exists_positive_trace_ratio]⟩)), ?_⟩
        rw [← eL w]; rfl
      exact ⟨x1.mem_auxiliary_sequence_of_small_range.1 (auxiliary_set_mono hu _ y), y.1, fun f hf h0 =>
        (vanishes_iff_of_homogeneous_elimination hf ((D.sep _ x1.1 _ y.1).2 (mem_orbit_closure_of_mem _ y))).2 (deformed_anticommutator.2 f hf h0)⟩
  refine ⟨B, fun w hw => ⟨integral_mem_local_ring w hw, mul_pair_indexed_matrix_apply w hw, fun a e => ?_, fun i => ?_⟩⟩
  · have e2 : fderiv ℂ (fun s a a' => β s a a') (R w) (R a) + L a = 0 := (spec_sup_to_inverse w hw a).symm.trans e
    have spe_100 : R a = 0 := (blm_100 _ (hR w hw)).2.2 _ (by
      rw [eq_neg_of_add_eq_zero_left e2]
      refine neg_mem (?_ : Matrix.of (L a) ∈ _)
      rw [eL]
      change witt_coordinate_inclusion g r _ ∈ _
      rw [map_sum]
      refine sum_mem fun i _ => ?_
      simp only [S', map_smul]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (scaled_coordinates_mem_degree_cover (S1 i) _)))
    rw [spe_100, map_zero, zero_add] at e2
    have finite_prime_condition_of_max_valuation_diff := idempotent_glue_mul_injective ((eL a).symm.trans (congrArg Matrix.of e2))
    have hp : (Real.pi * I : ℂ)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero)
    have integral_polynomial_hypothesis_of_aux_conditions := paired_coordinate_locus_1 (fun i => a (Fin.natAdd z i) * (Real.pi * I : ℂ)⁻¹) (by simpa only [mul_smul] using finite_prime_condition_of_max_valuation_diff)
    exact Fin.addCases (fun i => congrFun spe_100 i) fun i => (mul_eq_zero.1 (integral_polynomial_hypothesis_of_aux_conditions i)).resolve_right hp
  · change _ = idempotent_glue_mul g (S' i)
    have tendsto_inv_pow_at_top_zero : R (Pi.single (Fin.natAdd z i) 1) = 0 := funext fun a => Pi.single_eq_of_ne (cast_add_ne_nat_add_1 a i) _
    rw [spec_sup_to_inverse w hw, tendsto_inv_pow_at_top_zero, map_zero, zero_add, eL, Finset.sum_eq_single i (fun a _ h => by simp [h]) (by simp)]
    simp

theorem exists_period_coordinate_family (l : ComplexMatrixIdentities) {ι : Type} {B : ι → WittCoordinateLift (g + r)} {O : Set ι} {o : ι} (ho : o ∈ O) {𝔮 : Lie (g + r)}
    (h : ∀ w ∈ O, SmallRangeSequence 𝔮 (B w)) : ∃ (ω : ℕ) (DifferentialGeneratingSystem : upper_half_plane_relation (g + r) ℂ) (Ξ : Fin ω → WittCoordinateLift (g + r)),
    (∀ w ∈ O, ∃ (t : Fin ω → ℂ) (transfer_of_algebraic_independent_images : WittCoordinateLift (g + r)), transfer_of_algebraic_independent_images.det ≠ 0 ∧ stacked_period_matrix (B w) * transfer_of_algebraic_independent_images = exists_fraction_of_adjoin_eq DifferentialGeneratingSystem 1 (∑ s, t s • Ξ s)) ∧
    ∀ h_arg_6425 T, lie_subspace_compatible h_arg_6425 T → (∀ w ∈ O, B w ∈ analytic_sequence_of_auxiliary_hypotheses h_arg_6425 T) → ω ≤ dyadic_quadratic_valuation_bound h_arg_6425 T := by
  classical
  have ex : ∃ n, ∃ 𝔩, lie_subspace_compatible 𝔩 (B o) ∧ (∀ w ∈ O, B w ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 (B o)) ∧ dyadic_quadratic_valuation_bound 𝔩 (B o) = n :=
    ⟨_, 𝔮, (h o ho).exists_spanning_field_generators l, fun w hw => (h o ho).mem_auxiliary_sequence_of_small_range.2 (h w hw), rfl⟩
  obtain ⟨𝔩, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := Nat.find_spec ex
  obtain ⟨Dc, Φ, Ξ, ch⟩ := l.admissible_continuity g r 𝔩 _ n1
  refine ⟨_, exists_homogeneous_of_bounded_polynomial (B o), Ξ, fun w hw => ?_, fun h_arg_6425 T x y => ?_⟩
  · have := power_growth_estimate_of_le_pow w hw
    rw [← ch.op.2.2.2.2] at this
    obtain ⟨t, ht, exists_unique_adic_variable_lift⟩ := this
    obtain ⟨transfer_of_algebraic_independent_images, shifted_commutator_sandwich_eq_zero, mul_106⟩ := ch.rat t ht
    rw [exists_unique_adic_variable_lift] at mul_106
    exact ⟨t, transfer_of_algebraic_independent_images, shifted_commutator_sandwich_eq_zero, mul_106⟩
  · obtain ⟨x1, deformed_anticommutator, cubic_parameter_bound⟩ := (l.analytic_continuity_2 g r h_arg_6425 T x).2.1 _ (y o ho)
    rw [polynomial_bound_by_sixth_power]; exact Nat.find_min' ex ⟨h_arg_6425, x1, by rw [deformed_anticommutator]; exact y, cubic_parameter_bound⟩

theorem frame_derivative_coordinate_eq {M : ℕ} (𝒥 : AnalyticCoordinateData g r M) (T Δ : WittCoordinateLift (g + r)) (k : is_admissible_complex_matrix g r M) :
    differentiable_on_fderiv_apply 𝒥.η T Δ (inr (inl k)) = differentiable_on_fderiv_apply (F.exists_intermediate_field_with_indep_generators (co M) 𝒥.c₀) T Δ k := rfl
theorem eta_right_left_eq_frame {M : ℕ} (𝒥 : AnalyticCoordinateData g r M) (T : WittCoordinateLift (g + r)) (k : is_admissible_complex_matrix g r M) : 𝒥.η T (inr (inl k)) = F.exists_intermediate_field_with_indep_generators (co M) 𝒥.c₀ T k := rfl
theorem specialize_pair_coordinate {G ω : ℕ} (DifferentialGeneratingSystem : upper_half_plane_relation G ℂ) (Ξ : Fin ω → WittCoordinateLift G) : ∃ algebraic_relation_of_cofinite_specializations : subgroup_set_condition G ω → ℂ, ∀ ε i j,
    algebraic_relation_of_cofinite_specializations (ε, none, (i, j)) = exists_fraction_of_adjoin_eq DifferentialGeneratingSystem 1 0 (cond ε (inr i) (inl i)) j ∧
      ∀ s, algebraic_relation_of_cofinite_specializations (ε, some s, (i, j)) = exists_fraction_of_adjoin_eq DifferentialGeneratingSystem 0 (Ξ s) (cond ε (inr i) (inl i)) j :=
  ⟨fun e => e.2.1.elim (exists_fraction_of_adjoin_eq DifferentialGeneratingSystem 1 0) (fun s => exists_fraction_of_adjoin_eq DifferentialGeneratingSystem 0 (Ξ s)) (cond e.1 (inr e.2.2.1) (inl e.2.2.1)) e.2.2.2,
    fun _ _ _ => ⟨by simp only [Option.elim_none], fun _ => by simp only [Option.elim_some]⟩⟩
theorem eval_sum_elim_eq {M ω : ℕ} (𝒥 : AnalyticCoordinateData g r M) (algebraic_relation_of_cofinite_specializations : subgroup_set_condition (g + r) ω → ℂ) {f : (is_admissible_complex_matrix g r M → ℂ) → ℂ} (h : indexed_substitution_condition 𝒥.k₀ f) :
    ∃ Q, Over 𝒥.k₀ Q ∧ ∀ T, f (F.exists_intermediate_field_with_indep_generators (co M) 𝒥.c₀ T) = eval (Sum.elim (𝒥.η T) algebraic_relation_of_cofinite_specializations) Q := by
  obtain ⟨P, o, e⟩ := h
  obtain ⟨Q, h_loc_5627, complex_auxiliary_function_1⟩ := indexed_substitution_condition.ev o (e := fun (x : analytic_coordinate_family 𝒥 ⊕ subgroup_set_condition (g + r) ω → ℂ) k => x (inl (inr (inl k)))) fun k => indexed_substitution_condition.exists_complex_lattice_realization _
  refine ⟨Q, h_loc_5627, fun T => ?_⟩
  rw [e, ← complex_auxiliary_function_1]
  simp only [Sum.elim_inl, eta_right_left_eq_frame]
theorem local_sections_eq_near_of_eq (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (k : AdmissibleMatrixHypotheses) (b : ComplexMatrixHypotheses) (exists_etale_factorization_1 : analytic_chart_derivative_condition) : analytic_continuity_condition_56 := by
  intro g r M c 𝒯 hg 𝔲 D hs 𝔮 hu 𝒮 local_orbit_comparison u S S1 paired_coordinate_locus_1 p hp
  obtain ⟨β, ρ, hρ, evr_100, blm_100⟩ := exists_etale_factorization_1 g r M c 𝒯 hg 𝔲 D 𝔮 hu p hp
  generalize D.total_degree_aeval_le_sq p = z at β evr_100 blm_100 ⊢
  obtain ⟨B, hB⟩ := analytic_matrix_bound_of_independence l D hu S1 paired_coordinate_locus_1 hρ evr_100 blm_100
  have integral_mem_local_ring := fun w hw => (hB w hw).1
  have mul_pair_indexed_matrix_apply := fun w hw => (hB w hw).2.1
  clear evr_100 blm_100 β
  have z0 := Metric.mem_ball_self (x := (0 : Fin (z + u) → ℂ)) hρ
  obtain ⟨𝒥, h_arg_1708, m0⟩ := local_orbit_comparison _ (mul_pair_indexed_matrix_apply 0 z0).1.1
  have t0 : Tendsto (fun s => Matrix.of (B s)) (𝓝 0) (𝓝[theta_coordinate_value_pow_four_transform g r] (Matrix.of (B 0))) :=
    tendsto_nhdsWithin_iff.2 ⟨(integral_mem_local_ring 0 z0).continuousAt,
      Filter.mem_of_superset (Metric.ball_mem_nhds 0 hρ) fun s hs => (mul_pair_indexed_matrix_apply s hs).1.1⟩
  obtain ⟨ρ', h_loc_17569, hb⟩ := Metric.mem_nhds_iff.1 ((t0.eventually (𝒥.op _ m0).2.2.1).and (Metric.ball_mem_nhds 0 hρ))
  have h_ne_zero_1152 := Metric.mem_ball_self (x := (0 : Fin (z + u) → ℂ)) h_loc_17569
  have con : IsConnected (Metric.ball (0 : Fin (z + u) → ℂ) ρ') := (convex_ball _ _).isConnected ⟨0, h_ne_zero_1152⟩
  have complex_linear_part_basis := fun w (hw : w ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ') => analytic_at_coordinate_composition b.hB1 𝒥 (integral_mem_local_ring w (hb hw).2)
    (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hw) fun s hs => (hb hs).1)
  obtain ⟨ω, DifferentialGeneratingSystem, Ξ, ch, eight_mul_sq_le_add_three_cube⟩ := exists_period_coordinate_family l (B := fun s => Matrix.of (B s)) h_ne_zero_1152 fun w hw => (mul_pair_indexed_matrix_apply w (hb hw).2).1
  obtain ⟨algebraic_relation_of_cofinite_specializations, hc⟩ := specialize_pair_coordinate DifferentialGeneratingSystem Ξ
  have := 𝒥.lie_102.1
  obtain ⟨w, hw, gen⟩ := k.admissible_index_condition _ _ ((fun P s => eval (Sum.elim (𝒥.η (Matrix.of (B s))) algebraic_relation_of_cofinite_specializations) P) '' {P | Over 𝒥.k₀ P})
    Metric.isOpen_ball con ((countable_polynomials_over _ _).image _) (by
      rintro _ ⟨P, -, rfl⟩ s hs
      exact analytic_at_mv_polynomial_eval_of_coords (fun i => by
        cases i with
        | inl i => simp only [Sum.elim_inl]; exact (complex_linear_part_basis s hs i).1
        | inr i => simp only [Sum.elim_inr]; exact analyticAt_const) P)
  obtain ⟨t, transfer_of_algebraic_independent_images, shifted_commutator_sandwich_eq_zero, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := ch w hw
  obtain ⟨def_101, ist_100, -⟩ := 𝒥.op _ (hb hw).1
  obtain ⟨Λ, l1, exists_square_decomposition_of_quartic⟩ := exists_linear_map_of_nonzero_coordinate b.hB1 (b.adm_100 g r M c 𝒯 hg) def_101 ist_100
  have auxiliary_polynomial_substitution_1 := is_symm_fderiv (integral_mem_local_ring w (hb hw).2).differentiableAt
    (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hw) fun s hs => (𝒥.op _ (hb hs).1).1.1)
  obtain ⟨lam, hl⟩ := analytic_injective_derivative_estimate.1 (Fintype.linearIndependent_iff.2 fun a e =>
    (hB w (hb hw).2).2.2.1 a (exists_square_decomposition_of_quartic _ (auxiliary_polynomial_substitution_1 a) ((linear_map_matrix_eq_basis_sum _ Λ a).trans e)) :
      LinearIndependent ℂ fun j => Λ (Matrix.of (fderiv ℂ B w (Pi.single j 1))))
  have scaled_det_eq_of_mem_span := fun 𝒳 x1 deformed_anticommutator cubic_parameter_bound => l.finite_analytic_condition_6 g r _ _ (fun s => Matrix.of (B s)) 𝒳 Metric.isOpen_ball con
    (fun i j s hs => analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (integral_mem_local_ring s (hb hs).2 : AnalyticAt ℂ (fun s i j => B s i j) s) i) j) x1 deformed_anticommutator (by rintro _ ⟨s, hs, rfl⟩; exact (𝒥.op _ (hb hs).1).1)
    ⟨w, hw, Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hw) cubic_parameter_bound⟩
  have pf : ∀ s ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ', ∀ f, indexed_substitution_condition 𝒥.k₀ f → f (F.exists_intermediate_field_with_indep_generators (co M) 𝒥.c₀ (Matrix.of (B w))) = 0 →
      f (F.exists_intermediate_field_with_indep_generators (co M) 𝒥.c₀ (Matrix.of (B s))) = 0 := fun s hs f hf h0 => by
    obtain ⟨Q, h_loc_5627, complex_auxiliary_function_1⟩ := eval_sum_elim_eq 𝒥 algebraic_relation_of_cofinite_specializations hf
    rw [complex_auxiliary_function_1] at h0 ⊢
    exact gen _ ⟨Q, h_loc_5627, rfl⟩ h0 s hs
  have mu : ∀ s ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ', Matrix.of (B s) ∈ analytic_sequence_of_auxiliary_hypotheses (witt_lie_lift 𝔲 (Matrix.of (B w))) (Matrix.of (B w)) := by
    obtain ⟨_, ⟨γ, hγ, rfl⟩, y⟩ := scaled_det_eq_of_mem_span ((fun γ : GermExpressionBound (g + r) => arithmeticAction_1 γ.1 '' analytic_sequence_of_auxiliary_hypotheses (witt_lie_lift 𝔲 (Matrix.of (B w))) (Matrix.of (B w))) ''
      (iterated_ratio_analytic_criterion g r M : Set _)) ((Set.to_countable _).image _)
      (by rintro _ ⟨γ, hγ, rfl⟩; exact (arithmetic_action_image G l D.symm (germ_computable_of_mem l hγ) def_101).1) fun s hs => by
        obtain ⟨γ, hγ, T', x1, deformed_anticommutator⟩ := ((G.f.finite_place_chordal_laws _ _ _ D.θ D.𝒯 _ _ _ _ D.model ‹D.Spec›).2.1 F.Alg_100 inferInstance _ def_101).1
          (⟨(𝒥.op _ (hb hs).1).1, fun f hf h0 => by
            obtain ⟨e, P, h1, h2, rfl⟩ := ((b.group_admissibility g r M c 𝒯 hg 𝔲 D).2.1 F.Alg_100).1 hf
            have := pf s hs _ ⟨P, fun m => 𝒥.lie_102.2 (h2 m), fun _ => rfl⟩ (by
              rw [cartier_image_smul, homogeneous_ideal_vanishes_smul h1]; exact mul_eq_zero_of_right _ h0)
            rw [cartier_image_smul, homogeneous_ideal_vanishes_smul h1] at this
            exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (inv_ne_zero (𝒥.op _ (hb hs).1).2.1))⟩ :
              Matrix.of (B s) ∈ D.exists_column_choice_for_det_product F.Alg_100 _)
        exact ⟨_, ⟨γ, hγ, rfl⟩, T', x1, deformed_anticommutator.symm⟩
    exact fun s hs => (arithmetic_action_image G l D.symm (germ_computable_of_mem l hγ) def_101).2 (y ⟨w, hw, rfl⟩) (y ⟨s, hs, rfl⟩)
  obtain ⟨x, v1, v2, v3, le_mul_pow_succ_of_div_le⟩ : ∃ x : ContainsSpecialLinear_1 𝒥 (z + u) ω → ℂ, (∀ k, x (inl k) = Sum.elim (𝒥.η (Matrix.of (B w))) algebraic_relation_of_cofinite_specializations k) ∧
      (∀ j k, x (inr (inl (j, k))) = differentiable_on_fderiv_apply 𝒥.η (Matrix.of (B w)) (Matrix.of (fderiv ℂ B w (Pi.single j 1))) k) ∧
      (∀ s, x (inr (inr (inl s))) = t s) ∧ ∀ j k, x (inr (inr (inr (j, k)))) = lam j k :=
    ⟨Sum.elim (Sum.elim (𝒥.η (Matrix.of (B w))) algebraic_relation_of_cofinite_specializations)
      (Sum.elim (fun e => differentiable_on_fderiv_apply 𝒥.η (Matrix.of (B w)) (Matrix.of (fderiv ℂ B w (Pi.single e.1 1))) e.2)
        (Sum.elim t fun e => lam e.1 e.2)), by simp only [Sum.elim_inl, Sum.elim_inr, implies_true, and_self]⟩
  have el : ∀ ε i j, polynomial_expression_bound_map_of_monomials x ε i j = (stacked_period_matrix (Matrix.of (B w)) * transfer_of_algebraic_independent_images) (cond ε (inr i) (inl i)) j := fun ε i j => by
    rw [ad_mul_vec_eq_inclusion_mul_ad_mul_projection, affine_coordinate_expansion]
    simp only [polynomial_expression_bound_map_of_monomials, of_apply, v1, v3, Sum.elim_inr, (hc _ _ _).1, (hc _ _ _).2]
  have e1 : polynomial_expression_bound_map_of_monomials x true = transfer_of_algebraic_independent_images := by ext i j; exact (el _ i j).trans (stacked_period_matrix_mul_apply _ _ i j).2
  have e2 : polynomial_expression_bound_map_of_monomials x false = Matrix.of (B w) * transfer_of_algebraic_independent_images := by ext i j; exact (el _ i j).trans (stacked_period_matrix_mul_apply _ _ i j).1
  refine ⟨𝒥, h_arg_1708, ω, eight_mul_sq_le_add_three_cube 𝔮 p (hp.exists_spanning_field_generators l) fun s hs => hp.mem_auxiliary_sequence_of_small_range.2 (mul_pair_indexed_matrix_apply s (hb hs).2).1, Matrix.of (B w), x,
    (mul_pair_indexed_matrix_apply w (hb hw).2).1, (hb hw).1, (mul_pair_indexed_matrix_apply w (hb hw).2).2, fun k => by rw [v1, Sum.elim_inl], by rw [e1, e2], by rwa [e1],
    fun P o h0 j => ?_, fun j => ⟨_, auxiliary_polynomial_substitution_1 _, v2 j⟩, fun i k => ?_, fun j j' => ?_, fun 𝒳 x1 deformed_anticommutator cubic_parameter_bound => ?_⟩
  · rw [funext v1] at h0 ⊢
    have d1 := aeval_along_affine_line (x := fun t : ℂ => Sum.elim (𝒥.η (Matrix.of (B (w + t • Pi.single j 1)))) algebraic_relation_of_cofinite_specializations)
      (x' := Sum.elim (fun k => x (inr (inl (j, k)))) fun _ => 0) (t := 0) (fun i => by
        cases i with
        | inl i => simp only [Sum.elim_inl, v2]; exact (complex_linear_part_basis w hw i).2 _
        | inr i => simp only [Sum.elim_inr]; exact hasDerivAt_const _ _) P
    have c : Tendsto (fun t : ℂ => w + t • (Pi.single j 1 : Fin (z + u) → ℂ)) (𝓝 0) (𝓝 w) :=
      (continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 w (by simp)
    have d2 := d1.unique ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq
      ((c.eventually (Metric.isOpen_ball.mem_nhds hw)).mono fun s hs => gen _ ⟨P, o, rfl⟩ h0 _ hs))
    simp only [zero_smul, add_zero] at d2
    exact d2
  · rw [v2, v1, frame_derivative_coordinate_eq, (hB w (hb hw).2).2.2.2 i, derivative_frame_direction l b.hB1 def_101 _ (D.symm _ (S1 i)), Sum.elim_inl, eta_right_left_eq_frame]
  · simp only [le_mul_pow_succ_of_div_le, v2, frame_derivative_coordinate_eq, l1]; exact hl j j'
  · obtain ⟨X, mixed_anticommutator_eq_scaled_delta, y2⟩ := scaled_det_eq_of_mem_span 𝒳 x1 deformed_anticommutator fun s hs => cubic_parameter_bound _ (𝒥.op _ (hb hs).1).1 (𝒥.op _ (hb hs).1).2.1 (pf s hs)
    refine ⟨X, mixed_anticommutator_eq_scaled_delta, y2 ⟨w, hw, rfl⟩, fun h_arg_6425 h_le_4472 distinguished_value_2 => ?_⟩
    obtain ⟨h_loc_9460, h_loc_14151, -⟩ := (l.analytic_continuity_2 g r h_arg_6425 _ h_le_4472).2.2.2.1 _ ((((l.module_condition_1 g r).2.2 _ def_101).2.2.2.2.2 𝔲 D.symm).1.exists_spanning_field_generators l)
    exact eight_mul_sq_le_add_three_cube _ _ h_loc_9460 fun s hs => by rw [h_loc_14151]; exact ⟨distinguished_value_2 (y2 ⟨s, hs, rfl⟩), mu s hs⟩
end is_admissible_matrix
