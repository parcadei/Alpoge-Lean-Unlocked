import P.ExistsMultipleOfEigenvalueMem_M56004
import P.GeneratedLeOfSubset_M15673

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.observable_filtration_of_binary_height_bound
open finite_scale_index PeriodDomainRepresentation Filter Topology MvPolynomial Matrix Metric
open SiegelGeometry (WittCoordinateLift HomogeneousEliminationData)
open SiegelGeometry.F (exists_valuation_comparison_family complex_point_set ProjectiveImageCriterion exists_column_choice_for_det_product exists_intermediate_field_with_indep_generators)
open is_admissible_matrix (co theta_coordinate_value_pow_four_transform ThetaMonodromyCriterion)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : PeriodDomainRepresentation g} {κ : Type} [Fintype κ] {θ : complex_coordinate_condition B.D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)}
  {h_arg_11399 : Finset (Finset (SiegelGeometry.FiniteRelationWitnesses g M))} {l : B.L r} {x z : B.P r}
theorem div_eq_of_homogeneous_elimination_1 {ι : Type} {u v w : ι → ℂ} (p : HomogeneousEliminationData u v) (q : HomogeneousEliminationData v w) : HomogeneousEliminationData u w := by
  obtain ⟨s, s0, rfl⟩ := p
  obtain ⟨t, t0, rfl⟩ := q
  exact ⟨t * s, mul_ne_zero t0 s0, smul_smul _ _ _⟩
section
variable {ι ι' : Type} {α : WittCoordinateLift (g + r) → ι → ℂ} {β : complex_coordinate_condition B.D.n ℝ → ι' → ℂ}
theorem homogeneous_elimination_prod (p : HomogeneousEliminationData (α x.1) (α z.1)) (q : HomogeneousEliminationData (β x.2) (β z.2)) : HomogeneousEliminationData (exists_generators_with_coordinate_ratios α β x) (exists_generators_with_coordinate_ratios α β z) := by
  obtain ⟨s, s0, e⟩ := p
  obtain ⟨t, t0, e'⟩ := q
  exact ⟨s * t, mul_ne_zero s0 t0, funext fun i => by simp only [exists_generators_with_coordinate_ratios, e, e', Pi.smul_apply, smul_eq_mul]; ring⟩
theorem derivation_height_estimate {k i} (n : exists_generators_with_coordinate_ratios α β x (k, i) ≠ 0) (j) : exists_intermediate_field_with_indep_generators (exists_generators_with_coordinate_ratios α β) (k, i) x (j, i) = exists_intermediate_field_with_indep_generators α k x.1 j :=
  mul_div_mul_right _ _ (right_ne_zero_of_mul n)
theorem frame_representative_same_block {k i} (n : exists_generators_with_coordinate_ratios α β x (k, i) ≠ 0) (j) : exists_intermediate_field_with_indep_generators (exists_generators_with_coordinate_ratios α β) (k, i) x (k, j) = exists_intermediate_field_with_indep_generators β i x.2 j :=
  mul_div_mul_left _ _ (left_ne_zero_of_mul n)
theorem homogeneous_elimination_comp (a : α z.1 ≠ 0) (b : β z.2 ≠ 0) (p : HomogeneousEliminationData (exists_generators_with_coordinate_ratios α β x) (exists_generators_with_coordinate_ratios α β z)) : HomogeneousEliminationData (α x.1) (α z.1) ∧ HomogeneousEliminationData (β x.2) (β z.2) := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 a
  obtain ⟨i, hi⟩ := Function.ne_iff.1 b
  have m : exists_generators_with_coordinate_ratios α β z (k, i) ≠ 0 := mul_ne_zero hk hi
  have n := right_coordinate_ne_zero p m
  exact ⟨projective_ratio_map (left_ne_zero_of_mul n) hk (funext fun j => (derivation_height_estimate n j).symm.trans ((is_admissible_matrix.C.homogeneous_coordinate_ratios p _ _).symm.trans (derivation_height_estimate m j))),
    projective_ratio_map (right_ne_zero_of_mul n) hi (funext fun j => (frame_representative_same_block n j).symm.trans ((is_admissible_matrix.C.homogeneous_coordinate_ratios p _ _).symm.trans (frame_representative_same_block m j)))⟩
end
variable (a : EmbeddingWeightHypotheses) (y : LieHeightHypotheses) (b : ThetaMonodromyCriterion g r M h_arg_11399) (s : B.D.Base M θ 𝒯)
include b s in
theorem coefficient_property_of_finite_expansion (hx : x ∈ B.X r) (hz : z ∈ B.X r) : HomogeneousEliminationData (exists_generators_with_coordinate_ratios (co M) θ x) (exists_generators_with_coordinate_ratios (co M) θ z) ↔ z ∈ PeriodDomainRepresentation.mem_of_iterate_smul_relation M {x} := by
  constructor
  · intro p
    obtain ⟨p1, p2⟩ := homogeneous_elimination_comp (is_admissible_matrix.C.coeff_ne_zero_of_det_transform b hz.1) (s.model.ne _ hz.2) p
    obtain ⟨γ, u, e⟩ := b.sep _ hx.1 _ hz.1 p1
    obtain ⟨δ, v, e'⟩ := (s.sep _ hx.2 _ hz.2).1 p2
    exact ⟨γ, u, δ, v, x, rfl, Prod.ext e e'⟩
  · rintro ⟨γ, u, δ, v, _, rfl, rfl⟩
    exact homogeneous_elimination_prod (((b.mem γ).1 u).2 _ hx.1) ((s.sep _ hx.2 _ hz.2).2 ⟨δ, v, rfl⟩)
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {Φ : E → B.P r} {w : E} (h : AnalyticAt ℂ (fun w => smooth_transition_chain_rule (Φ w)) w)
  (m : ∀ᶠ w in 𝓝 w, Φ w ∈ B.X r)
include y s h m
theorem conjugate_projection_add (i : κ) : AnalyticAt ℂ (fun w => θ (Φ w).2 i) w := by
  obtain ⟨φ, p, e⟩ := ((y.analytic_derivative_condition_holds_2 B.D).2.1 _ (s.integral_of_derivation_valuation_bounds i).1).2.1
  exact ((p _ ⟨_, m.self_of_nhds.2, rfl⟩).comp (f := fun w => B.D.co B.D.y₀ (Φ w).2)
    (analyticAt_pi_iff.2 fun j => analyticAt_pi_iff.1 h (.inr j))).congr (m.mono fun w u => (e _ u.2).symm)
include a in
theorem analytic_at_chart_coordinate (c) : AnalyticAt ℂ (fun w => exists_generators_with_coordinate_ratios (co M) θ (Φ w) c) w :=
  (is_admissible_matrix.C.analytic_at_matrix_transform a.b.hB1 (Φ := fun w => (Φ w).1) (fun i j => analyticAt_pi_iff.1 h (.inl (i, j))) m.self_of_nhds.1 M c.1).mul
    (conjugate_projection_add y s h m c.2)
end
include a y s in
theorem continuous_on_coordinate (c) : ContinuousOn (fun p => exists_generators_with_coordinate_ratios (co M) θ p c) (B.X r) :=
  ((is_admissible_matrix.C.continuous_on_coordinate_map a.b.hB1 M c.1).comp continuous_fst.continuousOn fun _ h => h.1).mul
    ((((y.analytic_derivative_condition_holds_2 B.D).2.1 _ (s.integral_of_derivation_valuation_bounds c.2).1).1).comp continuous_snd.continuousOn fun _ h => h.2)
include a b s in
theorem differentiable_transition {β : ℂ → B.P r} {Δ c} (mem : ∀ t ∈ ball (0 : ℂ) 1, β t ∈ B.X r)
    (exists_continuous_polynomial_divided_difference : ∀ t ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ (fun t => smooth_transition_chain_rule (β t)) t) (d1 : HasDerivAt (fun t => smooth_transition_chain_rule (β t)) Δ 0)
    (analytic_complexity_bound : ∀ i, DifferentiableAt ℂ (fun t => θ (β t).2 i) 0) (h0 : exists_generators_with_coordinate_ratios (co M) θ (β 0) c ≠ 0)
    (d2 : HasDerivAt (fun t => exists_intermediate_field_with_indep_generators (exists_generators_with_coordinate_ratios (co M) θ) c (β t)) 0 0) : Δ = 0 := by
  have m0 := mem 0 (mem_ball_self one_pos)
  have ev : ∀ᶠ t in 𝓝 (0 : ℂ), t ∈ ball (0 : ℂ) 1 := ball_mem_nhds _ one_pos
  let D : Fin (g + r) → Fin (g + r) → ℂ := fun i j => Δ (.inl (i, j))
  have e1 : ∀ i j, HasDerivAt (fun t => (β t).1 i j) (D i j) 0 := fun i j => hasDerivAt_pi.1 d1 (.inl (i, j))
  have e2 : ∀ i, HasDerivAt (fun t => B.D.co B.D.y₀ (β t).2 i) (Δ (.inr i)) 0 := fun i => hasDerivAt_pi.1 d1 (.inr i)
  have d3 : ∀ i, HasDerivAt (fun t => co M (β t).1 i) (deriv (fun t : ℂ => co M ((β 0).1 + t • Matrix.of D) i) 0) 0 := fun i => by
    have u : DifferentiableAt ℂ (fun x : Fin (g + r) → Fin (g + r) → ℂ => co M (Matrix.of x) i) (Matrix.of.symm (β 0).1) :=
      (((a.b.hB1 g r).1 _ m0.1).2.2.1 _).differentiableAt
    have L' : HasDerivAt (fun t : ℂ => Matrix.of.symm (β 0).1 + t • D) D 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const D).const_add (Matrix.of.symm (β 0).1)
    have L : HasDerivAt (fun t i j => (β t).1 i j) D 0 := hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 (e1 i)
    exact (u.hasFDerivAt.comp_hasDerivAt_of_eq 0 L rfl).congr_deriv (u.hasFDerivAt.comp_hasDerivAt_of_eq 0 L' (by simp)).deriv.symm
  obtain ⟨S, q⟩ : ∃ S, ∀ k i, deriv (fun t : ℂ => co M ((β 0).1 + t • Matrix.of D) k) 0 * θ (β 0).2 i +
      co M (β 0).1 k * deriv (fun t => θ (β t).2 i) 0 = S * (co M (β 0).1 k * θ (β 0).2 i) :=
    ⟨_, fun k i => integral_log_derivative_matrix ((d3 k).mul (analytic_complexity_bound i).hasDerivAt) ((d3 c.1).mul (analytic_complexity_bound c.2).hasDerivAt) h0 (hasDerivAt_pi.1 d2 (k, i))⟩
  have key : ∀ A B' u v : ℂ, v ≠ 0 → A * v + u * B' = S * (u * v) → A = (S - B' / v) * u := fun A B' u v n e => by
    field_simp
    linear_combination e
  have f1 : Matrix.of D = 0 := b.scalar_eq_zero_of_tangent_relation _ m0.1 _ _ (Matrix.ext fun i j => (e1 j i).unique
    ((e1 i j).congr_of_eventuallyEq (ev.mono fun t h => (mem t h).1.1.apply i j))) fun k =>
      key _ _ _ _ (right_ne_zero_of_mul h0) (q k c.2)
  funext i
  rcases i with i | i
  · exact congrFun (congrFun f1 i.1) i.2
  by_cases k : ∃ t ∈ ball (0 : ℂ) 1, (β t).2 ≠ (β 0).2
  · exact (e2 i).deriv.symm.trans (s.scalar_eq_zero_of_tangent_relation (fun t => (β t).2) ⟨fun i t h =>
      (differentiableAt_pi.1 (exists_continuous_polynomial_divided_difference t h) (.inr i)).differentiableWithinAt, fun t h => (mem t h).2, k⟩ _
      (fun i => key _ (deriv (fun t : ℂ => co M ((β 0).1 + t • Matrix.of D) c.1) 0) _ (co M (β 0).1 c.1) (left_ne_zero_of_mul h0)
        (by linear_combination q c.1 i)) i)
  · exact (e2 i).unique ((hasDerivAt_const (0 : ℂ) (B.D.co B.D.y₀ (β 0).2 i)).congr_of_eventuallyEq (ev.mono fun t h =>
      congrArg (B.D.co B.D.y₀ · i) (by_contra fun n => k ⟨t, h, n⟩)))
include a y b s in
theorem scalar_eq_zero_of_tangent_relation {m : ℕ} {Ω : Set (Fin m → ℂ)} {Φ : (Fin m → ℂ) → B.P r} (op : IsOpen Ω) (sub : Φ '' Ω ⊆ B.X r)
    (ana_103 : AnalyticOnNhd ℂ (fun w => smooth_transition_chain_rule (Φ w)) Ω) {w} (hw : w ∈ Ω) (inj : Function.Injective (fderiv ℂ (fun w => smooth_transition_chain_rule (Φ w)) w))
    (c) (h0 : exists_generators_with_coordinate_ratios (co M) θ (Φ w) c ≠ 0) : Function.Injective (fderiv ℂ (fun w => exists_intermediate_field_with_indep_generators (exists_generators_with_coordinate_ratios (co M) θ) c (Φ w)) w) := by
  suffices H : ∀ v, (∀ t ∈ ball (0 : ℂ) 1, w + t • v ∈ Ω) → fderiv ℂ (fun w => exists_intermediate_field_with_indep_generators (exists_generators_with_coordinate_ratios (co M) θ) c (Φ w)) w v = 0 → v = 0 by
    refine (injective_iff_map_eq_zero _).2 fun v wed_100 => ?_
    obtain ⟨ε, e0, he⟩ := Metric.eventually_nhds_iff_ball.1
      ((show ContinuousAt (fun t : ℂ => w + t • v) 0 by fun_prop).eventually_mem (op.mem_nhds (by simpa using hw)))
    refine (smul_eq_zero.1 (H ((ε : ℂ) • v) (fun t ht => ?_) (by rw [map_smul, wed_100, smul_zero]))).resolve_left
      (by exact_mod_cast e0.ne')
    rw [smul_smul]
    refine he _ ?_
    rw [mem_ball_zero_iff] at ht ⊢
    rw [norm_mul, Complex.norm_of_nonneg e0.le]
    exact mul_lt_of_lt_one_left e0 ht
  intro v wed_100 h
  have L : ∀ t₀, HasDerivAt (fun t : ℂ => w + t • v) v t₀ := fun t₀ => by
    simpa using ((hasDerivAt_id t₀).smul_const v).const_add w
  have e0 : w = w + (0 : ℂ) • v := by simp
  have ev : ∀ᶠ w in 𝓝 w, Φ w ∈ B.X r := (op.eventually_mem hw).mono fun w u => sub ⟨w, u, rfl⟩
  have a1 := analytic_at_chart_coordinate a y s (ana_103 w hw) ev
  have d2 := (differentiableAt_pi.2 fun i => ((a1 i).div (a1 c) h0).differentiableAt :
    DifferentiableAt ℂ (fun w => exists_intermediate_field_with_indep_generators (exists_generators_with_coordinate_ratios (co M) θ) c (Φ w)) w).hasFDerivAt.comp_hasDerivAt_of_eq 0 (L 0) e0
  rw [h] at d2
  exact (injective_iff_map_eq_zero _).1 inj v (differentiable_transition a b s (β := fun t => Φ (w + t • v)) (fun t h => sub ⟨_, wed_100 t h, rfl⟩)
    (fun t h => ((ana_103 _ (wed_100 t h)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq t (L t) rfl).differentiableAt)
    ((ana_103 w hw).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (L 0) e0)
    (fun i => ((conjugate_projection_add y s (ana_103 w hw) ev i).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (L 0) e0).differentiableAt)
    (by rwa [e0] at h0) d2)
include y b s in
theorem homogeneous_dehomogenization_bound (m0 : 0 < M) (ad_cube_apply_eq_ad_apply : 3 ∣ M) (hx : x ∈ B.X r) {c} (h0 : exists_generators_with_coordinate_ratios (co M) θ x c ≠ 0) : ∃ K ⊆ B.X r, IsCompact K ∧
    ∀ᶠ u in 𝓝 (exists_intermediate_field_with_indep_generators (exists_generators_with_coordinate_ratios (co M) θ) c x), ∀ z ∈ B.X r, exists_generators_with_coordinate_ratios (co M) θ z c ≠ 0 → exists_intermediate_field_with_indep_generators (exists_generators_with_coordinate_ratios (co M) θ) c z = u → z ∈ PeriodDomainRepresentation.mem_of_iterate_smul_relation M K := by
  obtain ⟨k, i⟩ := c
  obtain ⟨⟨U, hU, xU⟩, joint_or_coordinate_function⟩ := b.off _ hx.1
  choose cc hcc using joint_or_coordinate_function
  have def_101 : ∀ᶠ v in 𝓝 (exists_intermediate_field_with_indep_generators (co M) k x.1), is_admissible_matrix.uniform_polynomial_criterion h_arg_11399 v := by
    have u : ∀ j, co M x.1 j ≠ 0 → ∀ᶠ v : _ → ℂ in 𝓝 (exists_intermediate_field_with_indep_generators (co M) k x.1), v j ≠ 0 := fun j h =>
      (continuous_apply j).continuousAt.eventually_ne (div_ne_zero h (left_ne_zero_of_mul h0))
    filter_upwards [(eventually_all_finset U).2 fun j h => u _ (Finset.prod_ne_zero_iff.1 xU j h),
      eventually_all.2 fun o => u _ (hcc o)] with v p q
    exact ⟨⟨U, hU, Finset.prod_ne_zero_iff.2 p⟩, fun o => ⟨_, q o⟩⟩
  obtain ⟨K, K1, K2, prime_level_subgroup_1⟩ := local_compact_nhds def_101
  obtain ⟨K', s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := b.proper K prime_level_subgroup_1 K2
  obtain ⟨T, hT, complex_cross_ratio⟩ := s.model.exists_bounded_eliminant_of_invariant_family _ hx.2
  have p0 : 0 < ‖∏ j ∈ T, exists_intermediate_field_with_indep_generators θ i x.2 j‖ := norm_pos_iff.2 (Finset.prod_ne_zero_iff.2 fun j h =>
    div_ne_zero (Finset.prod_ne_zero_iff.1 complex_cross_ratio j h) (right_ne_zero_of_mul h0))
  obtain ⟨ε, e0, he⟩ := exists_pos_mul_lt p0 (‖exists_intermediate_field_with_indep_generators θ i x.2‖ ^ T.card)
  have ist_100 : ∀ᶠ v : κ → ℂ in 𝓝 (exists_intermediate_field_with_indep_generators θ i x.2), ‖v‖ ^ T.card * ε < ‖∏ j ∈ T, v j‖ :=
    ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) he
  obtain ⟨K'', t1, t2, matrix_submodule_bound_combined⟩ := y.loc B.D M κ θ 𝒯 m0 ad_cube_apply_eq_ad_apply s ε e0
  refine ⟨K' ×ˢ K'', Set.prod_mono s1 t1, s2.prod t2, ?_⟩
  have c1 : Tendsto (fun (u : _ × κ → ℂ) j => u (j, i)) (𝓝 (exists_intermediate_field_with_indep_generators (exists_generators_with_coordinate_ratios (co M) θ) (k, i) x)) (𝓝 (exists_intermediate_field_with_indep_generators (co M) k x.1)) :=
    (continuous_pi fun _ => continuous_apply _).tendsto' _ _ (funext (derivation_height_estimate h0))
  have c2 : Tendsto (fun (u : _ × κ → ℂ) j => u (k, j)) (𝓝 (exists_intermediate_field_with_indep_generators (exists_generators_with_coordinate_ratios (co M) θ) (k, i) x)) (𝓝 (exists_intermediate_field_with_indep_generators θ i x.2)) :=
    (continuous_pi fun _ => continuous_apply _).tendsto' _ _ (funext (frame_representative_same_block h0))
  filter_upwards [c1.eventually_mem K1, c2.eventually ist_100] with u p q
  rintro z hz n rfl
  simp only [derivation_height_estimate n, frame_representative_same_block n] at p q
  obtain ⟨γ, h1, T', h2, e1⟩ := mul_vec_eq_zero_of_det_ne_zero z.1 hz.1 (co M z.1 k)⁻¹ (Set.mem_of_eq_of_mem (funext fun j => (div_eq_inv_mul _ _).symm) p)
  obtain ⟨δ, h3, y', h4, e2⟩ := matrix_submodule_bound_combined T hT z.2 hz.2 (by
    obtain ⟨t, v, e, q⟩ : ∃ (t : ℂ) (v : κ → ℂ), θ z.2 = t • v ∧ ‖v‖ ^ T.card * ε < ‖∏ j ∈ T, v j‖ :=
      ⟨θ z.2 i, _, funext fun j => (mul_div_cancel₀ _ (right_ne_zero_of_mul n)).symm, q⟩
    simp only [e, norm_smul, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, norm_mul, norm_pow, mul_pow]
    rw [mul_comm ε, mul_assoc]
    exact mul_le_mul_of_nonneg_left q.le (by positivity))
  exact ⟨γ, h1, δ, h3, (T', y'), ⟨h2, h4⟩, Prod.ext e1 e2⟩
include a y
theorem level_three_congruence (t : hypersurface_action_compatibility) (ad_cube_apply_eq_ad_apply : 3 ∣ M) {γ} (u : γ ∈ is_admissible_matrix.iterated_ratio_analytic_criterion g r M) {δ} (v : δ ∈ B.D.norm_kronecker_eq_mul M) (n : lie_subspace_compatible l x) : ∃ l' : B.L r,
    lie_subspace_compatible l' (aeval_preserves_congruence γ δ x) ∧ aeval_preserves_congruence γ δ '' analytic_sequence_of_auxiliary_hypotheses l x = analytic_sequence_of_auxiliary_hypotheses l' (aeval_preserves_congruence γ δ x) ∧ ∀ 𝔲, is_admissible_matrix.bounded_doubled_coordinates g 𝔲 ≤ l.1 → is_admissible_matrix.bounded_doubled_coordinates g 𝔲 ≤ l'.1 := by
  obtain ⟨η, -, -, -, h⟩ := (t g r B).1 γ (is_admissible_matrix.germ_computable_of_mem a.l u) δ (generated_le_of_subset y.lv _ ad_cube_apply_eq_ad_apply v)
  obtain ⟨l', c, -, -, h⟩ := h l
  exact ⟨l', (h x n).1, (h x n).2.2.1, (is_admissible_matrix.transfer_lie_bounds a.G a.l (is_admissible_matrix.germ_computable_of_mem a.l u) c).2.1⟩
theorem exists_finite_valuation_cover_2 (t : hypersurface_action_compatibility) (lc : analytic_polynomial_condition_11) (m0 : 0 < M) (ad_cube_apply_eq_ad_apply : 3 ∣ M) (n : lie_subspace_compatible l x) {K : Set (B.P r)} (s1 : K ⊆ B.X r) (s2 : IsCompact K) :
    IsCompact (PeriodDomainRepresentation.mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses l x) ∩ K) := by
  refine s2.of_isClosed_subset ?_ Set.inter_subset_right
  have f := (lc g r B M l x m0 n K s1 s2).1.isClosed_biUnion (f := fun Z => Z ∩ K) (by
    rintro _ ⟨⟨γ, u, δ, v, rfl⟩, -⟩
    obtain ⟨l', n', e, -⟩ := level_three_congruence a y t ad_cube_apply_eq_ad_apply u v n
    rw [e]
    exact (lc g r B M l' _ m0 n' K s1 s2).2)
  convert f using 1
  ext z
  simp only [Set.mem_iUnion]
  constructor
  · exact fun ⟨⟨γ, u, δ, v, w, hw, e⟩, k⟩ => ⟨_, ⟨⟨γ, u, δ, v, rfl⟩, z, ⟨w, hw, e.symm⟩, k⟩, ⟨w, hw, e.symm⟩, k⟩
  · rintro ⟨_, ⟨⟨γ, u, δ, v, rfl⟩, -⟩, ⟨w, hw, e⟩, k⟩
    exact ⟨⟨γ, u, δ, v, w, hw, e.symm⟩, k⟩
end ArithmeticMatrix.observable_filtration_of_binary_height_bound
