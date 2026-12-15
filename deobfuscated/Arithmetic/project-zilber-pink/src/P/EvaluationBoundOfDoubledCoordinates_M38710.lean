import P.EventuallyNeOfInjectiveFderiv_M42011

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix
open Matrix Complex SiegelGeometry Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
namespace N
theorem analytic_block_perturbation {T U : ℂ → WittCoordinateLift (g + r)} (hT : witt_curve_condition_1 T) {S : (Fin (g + r) → Fin (g + r) → ℂ) → Fin r → Fin r → ℂ}
    (h1 : ∀ t ∈ ball (0 : ℂ) 1, AnalyticAt ℂ S fun i j => T t i j) (log_104 : ∀ t, U t = T t + idempotent_glue_mul g (Matrix.of (S (T t)))) :
    DifferentiablePointGerm (exists_uniform_residue_bound U) := fun p => by
  simp only [exists_uniform_residue_bound, log_104, Matrix.add_apply, idempotent_glue_mul, reindex_apply, submatrix_apply]
  generalize finSumFinEquiv.symm p.1 = i, finSumFinEquiv.symm p.2 = j
  refine (hT.1 p).fun_add ?_
  rcases i with i | i <;> rcases j with j | j
  iterate 3 exact differentiableOn_const (0 : ℂ)
  exact fun t h => (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 ((h1 t h).comp_of_eq (analytic_on_unit_ball hT t h) rfl) i)
    j).differentiableAt.differentiableWithinAt
theorem evaluation_bound_of_doubled_coordinates (l : ComplexMatrixIdentities) {𝔲 : Sub r} (hu : ∀ S ∈ 𝔲, S.IsSymm) {p : WittCoordinateLift (g + r)} (hp : p ∈ theta_coordinate_value_pow_four_transform g r) :
    (extend_matrix_subspace ℂ 𝔲).map (homogeneous_triple_comparison ℂ g r) ≤ eval_eq_sum_of_degree_cover (bounded_doubled_coordinates g 𝔲) p := by
  rintro _ ⟨S, d1, rfl⟩
  obtain ⟨-, m1, -, dot_product_singleton_words⟩ := ((l.module_condition_1 g r).2.2 p hp).2.2.2.2.2 𝔲 hu
  obtain ⟨𝒬, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := l.admissible_polynomial_condition g r _ _ m1
  refine definable_formula_exists_arrays _ fun P hP => ?_
  rw [funext fun t : ℂ => bracket_quadratic_form_le P hP (p + t • homogeneous_triple_comparison ℂ g r S) (dot_product_singleton_words.ge ⟨_, Submodule.smul_mem _ t d1, by rw [← map_smul]; rfl⟩),
    deriv_const]
theorem eventually_of_block_perturbation {T : ℂ → WittCoordinateLift (g + r)} (hT : witt_curve_condition_1 T) {S : (Fin (g + r) → Fin (g + r) → ℂ) → Fin r → Fin r → ℂ}
    (h : AnalyticAt ℂ S (T 0)) {P : WittCoordinateLift (g + r) → Prop} (h' : ∀ᶠ p in 𝓝[theta_coordinate_value_pow_four_transform g r] (T 0), P p) :
    ∀ᶠ t in 𝓝 0, (AnalyticAt ℂ S fun i j => T t i j) ∧ P (T t) :=
  have c := (analytic_on_unit_ball hT 0 (mem_ball_self one_pos)).continuousAt
  (c.eventually h.eventually_analyticAt).and (((tendsto_nhdsWithin_iff (f := T)).2
    ⟨c, eventually_of_mem (ball_mem_nhds _ one_pos) hT.2⟩).eventually h')
end N
open N

theorem metric_of_uniform_convergence (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (b : ComplexMatrixHypotheses) (ju : coordinate_derivative_condition) (tendsto_diagonal_of_uniform : normalized_witness_ratio_conditions) : valuation_transfer_matrix_submodule_condition := fun g =>
    ThresholdIndexedPath.mono (ThresholdIndexedPath.eve_100 (ThresholdIndexedPath.eve_100 (b.analytic_number_field_condition g) (ju g)) (tendsto_diagonal_of_uniform g))
    fun M _ ⟨⟨⟨c, 𝒯, hg⟩, ju⟩, tendsto_diagonal_of_uniform⟩ r 𝔲 D V T₁ hV hT₁ h1 h2 ⟨t₀, t1, t2⟩ => by
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  have hp := hT₁.2 0 z0
  obtain ⟨⟨_, -, s1⟩, s2⟩ := b.matrix_admissibility g r M c 𝒯 hg 𝔲 D
  obtain ⟨Z, -, int_109⟩ := s1 _ hp
  obtain ⟨mul_vec_eq_zero_of_det_ne_zero, -, -, S, determinant_product_equations_of_pos, det_102⟩ := s2 Z _ int_109
  obtain ⟨T, hT, e0, r1, -, r2, add_le_mul_add_div⟩ := exists_local_witt_lift l hT₁ (P := fun p => p ∈ V ∧ (AnalyticAt ℂ S fun i j => p i j) ∧
    Matrix.of (S p) ∈ extend_matrix_subspace ℂ 𝔲 ∧ p + idempotent_glue_mul g (Matrix.of (S p)) ∈ Z.Z) ((eventually_of_mem (ball_mem_nhds _ one_pos) h1).and
      (eventually_of_block_perturbation hT₁ determinant_product_equations_of_pos det_102)) ⟨t₀, t1, fun e => t2 (by rw [e]; exact mem_analytic_sequence_of_transform _ hp)⟩
  rw [e0] at hp mul_vec_eq_zero_of_det_ne_zero t2 ⊢
  have m := fun T h => ((l.module_condition_1 g r).2.2 T h).2.2.2.2.2 𝔲 D.symm
  obtain ⟨U, log_104⟩ : ∃ U : ℂ → WittCoordinateLift (g + r), ∀ t, U t = T t + idempotent_glue_mul g (Matrix.of (S (T t))) := ⟨_, fun _ => rfl⟩
  have a1 : ∀ t ∈ ball (0 : ℂ) 1, U t ∈ analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) (T t) := fun t h => (m _ (hT.2 t h)).2.2.2.ge ⟨_, (r1 t h).2.2.1, log_104 t⟩
  have a3 := analytic_block_perturbation hT (fun t h => (r1 t h).2.1) log_104
  have le_one_sub_inv_mul := a1 0 z0
  have w := fun T T' h h' => ((l.analytic_continuity_2 g r _ T (m T h).2.1).2.1 T' h').2.1
  have hV' := ((((b.group_admissibility g r M c 𝒯 hg 𝔲 D).2.1 ⊤).2.1 V).1 hV).2
  refine ((tendsto_diagonal_of_uniform r 𝔲 D V hV _ hp).1 _ le_one_sub_inv_mul.1 ((D.sep _ hp _ le_one_sub_inv_mul.1).2 (mem_orbit_closure_of_mem _ le_one_sub_inv_mul))).2 (ju r 𝔲 D V Z U hV
    ⟨a3, fun t h => (a1 t h).1⟩ (mul_vec_eq_zero_of_det_ne_zero le_one_sub_inv_mul) (fun t h => ⟨hV' _ (r1 t h).1 (a1 t h), by rw [log_104]; exact (r1 t h).2.2.2⟩) ?_
      fun 𝔩 evr_100 blm_100 => family_growth_of_difference_mem G hT.1 a3 (r2 _ h2) (U := eval_eq_sum_of_degree_cover (𝔩 ⊓ witt_lie_lift 𝔲 (U 0)) (U 0)) fun Δ h => ?_)
  · by_contra! h
    refine t2 (add_le_mul_add_div _ _ (m _ hp).2.1 (fun t ht => ?_) t₀ t1)
    rw [← w _ _ hp le_one_sub_inv_mul, ← h t ht, w _ _ (hT.2 t ht) (a1 t ht)]
    exact mem_analytic_sequence_of_transform _ (hT.2 t ht)
  rw [((l.analytic_continuity_2 g r _ _ evr_100).2.2.2.1 _ ((m _ le_one_sub_inv_mul.1).1.exists_spanning_field_generators l)).2.2.1]
  exact ⟨difference_mem_degree_cover l h evr_100 blm_100, evaluation_bound_mono le_sup_right _ (evaluation_bound_of_doubled_coordinates l D.symm le_one_sub_inv_mul.1 (difference_mem_of_ball h fun t ht =>
    ⟨_, (r1 t ht).2.2.1, by rw [log_104, add_sub_cancel_left]; rfl⟩))⟩
end is_admissible_matrix
