import P.ExistsMultipleOfEigenvalueMem_M99354
import P.ContDiffAtComplexLinearApply_M22425
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace ProjectiveVarieties_1.centralizes_rational_vector.galois_extension_condition_3
variable {n : ℕ} {Z X : CompactChartedSpace n} {ψ : Z.M → X.M} {Ω F : Z.M → ℂ} {c d : AnalyticLocalSection n Z.M} {c' d' : AnalyticLocalSection n X.M} {z : Z.M} {f g : E n → ℂ}

theorem product_function_ne_zero (C : DifferentialHypotheses) (hc : differentiable_chart_transitions c) (h : z ∈ c.source) : (exists_section_derivative_matrix (toP c (c z))).det ≠ 0 := fun e => by
  have p := ((C.D1 n Z).2.2.1 c ((C.D1 n Z).1 c hc).1 _ (c.map_source h)).2.2
  rw [((C.period_function_space n).1 _ (nondegenerate_matrix_conditions.chart_operator_admissible C hc h)).1, e] at p
  simp at p

theorem jacobian_matrix_identity (C : DifferentialHypotheses) (hψ : DifferentialPointConfiguration ψ F) (h : Pair ψ c c' z) : (exists_section_derivative_matrix (map_prod_det ψ z)).det * (exists_section_derivative_matrix (toP c (c z))).det =
    (exists_section_derivative_matrix (toP c' (c' (ψ z)))).det * (exists_section_derivative_matrix (fderiv ℝ (exists_column_choice_for_det_product ψ c c') (c z))).det := by
  rw [← Matrix.det_mul, ← Matrix.det_mul, ← ((C.period_function_space n).1 _ (nondegenerate_matrix_conditions.admissible_map_prod_det C hψ z)).2.2.1, ← ((C.period_function_space n).1 _ (nondegenerate_matrix_conditions.chart_operator_admissible C h.2.1 h.2.2.2)).2.2.1,
    nondegenerate_matrix_conditions.addition_formula_derivatives C hψ h]

def IsHypersurfacePresentation (ψ : Z.M → X.M) (Ω : Z.M → ℂ) (c : AnalyticLocalSection n Z.M) (c' : AnalyticLocalSection n X.M) (f : E n → ℂ) (x : Z.M) : Prop :=
  Pair ψ c c' x ∧ DifferentiableAt ℂ f (c x) ∧ (exists_section_derivative_matrix (toP c' (c' (ψ x)))).det * Ω x = f (c x) * (exists_section_derivative_matrix (map_prod_det ψ x)).det

theorem lift_unique_of_jacobian (C : DifferentialHypotheses) (hψ : Continuous ψ) (h : ∀ᶠ x in 𝓝 z, IsHypersurfacePresentation ψ Ω c c' f x) (k : ∀ᶠ x in 𝓝 z, IsHypersurfacePresentation ψ Ω d d' g x)
    (fr : ¬ ∀ᶠ x in 𝓝 z, (exists_section_derivative_matrix (map_prod_det ψ x)).det = 0) :
    (exists_section_derivative_matrix (toP c' (c' (ψ z)))).det * (g (d z) / (exists_section_derivative_matrix (toP d' (d' (ψ z)))).det) = f (c z) := by
  obtain ⟨p, pf, -⟩ := h.self_of_nhds
  obtain ⟨q, h_le_4179, -⟩ := k.self_of_nhds
  have h2 : analytic_at_point (d' ∘ c'.symm) (c' (ψ z)) := nondegenerate_matrix_conditions.analytic_at_of_eventually_differentiable_1 p.2.2.2 (by
    filter_upwards [c'.open_source.mem_nhds p.2.2.2, d'.open_source.mem_nhds q.2.2.2] with x h3 h4
    exact (nondegenerate_matrix_conditions.homogeneous_relations_change_basis C p.2.1 q.2.1 h3 h4).1)
  have t1 : ContinuousAt (fun x => (exists_section_derivative_matrix (trdeg_of_independent_coordinate_polynomials c' d' (c' (ψ x)))).det * g (d x)) z :=
    (ContinuousAt.comp (f := fun x => c' (ψ x)) (nondegenerate_matrix_conditions.cont_diff_at_transition C h2).continuousAt ((c'.continuousAt p.2.2.2).comp hψ.continuousAt)).mul
      (h_le_4179.continuousAt.comp (d.continuousAt q.2.2.1))
  have t2 : ContinuousAt (fun x => f (c x)) z := pf.continuousAt.comp (c.continuousAt p.2.2.1)
  have e := tendsto_nhds_unique_of_frequently_eq t1 t2 (((not_eventually.1 fr).and_eventually (h.and k)).mono fun x ⟨a, b, b'⟩ => by
    refine mul_right_cancel₀ a ?_
    rw [← b.2.2, mul_assoc, ← b'.2.2, (nondegenerate_matrix_conditions.homogeneous_relations_change_basis C p.2.1 q.2.1 b.1.2.2.2 b'.1.2.2.2).2]
    ring)
  have := product_function_ne_zero C q.2.1 q.2.2.2
  rw [(nondegenerate_matrix_conditions.homogeneous_relations_change_basis C p.2.1 q.2.1 p.2.2.2 q.2.2.2).2]
  refine Eq.trans ?_ e
  field_simp

theorem rank_correction_bound (a : AnalyticAt ℂ f (c z)) (hz : z ∈ c.source) (h : ¬ ∀ᶠ x in 𝓝 z, f (c x) = 0) :
    ∀ᶠ x in 𝓝 z, x ∈ c.source → ¬ ∀ᶠ x' in 𝓝 x, f (c x') = 0 := by
  obtain ⟨ε, e0, hb⟩ := Metric.eventually_nhds_iff_ball.1 a.eventually_analyticAt
  filter_upwards [(c.continuousAt hz).preimage_mem_nhds (Metric.ball_mem_nhds _ e0)] with x hx xs q
  have := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (U := Metric.ball (c z) ε) hb (convex_ball _ _).isPreconnected hx
    ((c.eventually_nhds (fun y => f y = 0) xs).2 q)
  exact h ((c.eventually_nhds (fun y => f y = 0) hz).1 (mem_of_superset (Metric.ball_mem_nhds _ e0) this))
end ProjectiveVarieties_1.centralizes_rational_vector.galois_extension_condition_3

namespace ProjectiveVarieties_1.centralizes_rational_vector
open galois_extension_condition_3 Classical in
theorem finite_level_of_normal_subgroup : DifferentialHypotheses → analytic_differential_condition → analytic_growth_condition_1 := fun C ana_103 n Z X ψ Ω hψ h => by
  choose c c' f p hl hf he using h
  have o : DifferentialPointConfiguration ψ fun _ => 0 := ⟨hψ, fun z => ⟨_, _, p z, hl z, Eventually.of_forall fun y => by simp⟩⟩
  have D : ∀ z, ∀ᶠ x in 𝓝 z, IsHypersurfacePresentation ψ Ω (c z) (c' z) (f z) x := fun z => by
    filter_upwards [nondegenerate_matrix_conditions.aeval_pi_1 hψ (p z), ((c z).eventually_nhds _ (p z).2.2.1).1 (hf z), ((c z).eventually_nhds _ (p z).2.2.1).1 (he z)] with x a b e
    refine ⟨a, b, mul_right_cancel₀ (product_function_ne_zero C a.1 a.2.2.1) ?_⟩
    unfold local_section_value_1 at e
    rw [(c z).left_inv a.2.2.1] at e
    rw [mul_assoc, mul_comm (Ω x), e, mul_assoc, jacobian_matrix_identity C o a]
    ring
  refine ⟨fun z => if ∀ᶠ x in 𝓝 z, (exists_section_derivative_matrix (map_prod_det ψ x)).det = 0 then 0 else f z (c z z) / (exists_section_derivative_matrix (toP (c' z) (c' z (ψ z)))).det,
    ⟨hψ, fun z => ⟨_, _, p z, hl z, ?_⟩⟩, funext fun z => ?_⟩
  · have m := (p z).2.2.1
    by_cases t : ∀ᶠ x in 𝓝 z, (exists_section_derivative_matrix (map_prod_det ψ x)).det = 0
    · refine (nondegenerate_matrix_conditions.eventually_eq_of_chart_comp (g := fun _ => (0 : ℂ)) m ?_).eventually_nhds.mono fun y e => (differentiableAt_const 0).congr_of_eventuallyEq e
      filter_upwards [t.eventually_nhds, (c z).open_source.mem_nhds m] with x a b
      rw [(c z).left_inv b, if_pos a, mul_zero]
    · refine ((nondegenerate_matrix_conditions.eventually_eq_of_chart_comp (g := f z) m ?_).eventually_nhds.and (hf z)).mono fun y e => e.2.congr_of_eventuallyEq e.1
      have iff : ∀ x, Pair ψ (c z) (c' z) x → ((∀ᶠ x' in 𝓝 x, (exists_section_derivative_matrix (map_prod_det ψ x')).det = 0) ↔
          ∀ᶠ x' in 𝓝 x, (exists_section_derivative_matrix (fderiv ℝ (exists_column_choice_for_det_product ψ (c z) (c' z)) (c z x'))).det = 0) := fun x a =>
        eventually_congr ((nondegenerate_matrix_conditions.aeval_pi_1 hψ a).mono fun x' b => by
          rw [← mul_eq_zero_iff_right (product_function_ne_zero C b.1 b.2.2.1), jacobian_matrix_identity C o b, mul_eq_zero_iff_left (product_function_ne_zero C b.2.1 b.2.2.2)])
      have a : AnalyticAt ℂ (fun y => (exists_section_derivative_matrix (fderiv ℝ (exists_column_choice_for_det_product ψ (c z) (c' z)) y)).det) (c z z) :=
        ana_103 n ℂ _ _ ((Eventually.eventually_nhds (hl z)).mono fun y e => nondegenerate_matrix_conditions.cont_diff_at_transition C e)
      filter_upwards [rank_correction_bound a m fun q => t ((iff z (p z)).2 q), (D z).eventually_nhds] with x b e
      have s := e.self_of_nhds.1
      have u := fun q => b s.2.2.1 ((iff x s).1 q)
      rw [(c z).left_inv s.2.2.1, if_neg u, nondegenerate_matrix_conditions.place_subalgebra_1 s.2.2.1]
      exact lift_unique_of_jacobian C hψ e (D x) u
  · obtain ⟨a, -, e⟩ := (D z).self_of_nhds
    have := product_function_ne_zero C a.2.1 a.2.2.2
    refine mul_left_cancel₀ this (e.trans ?_)
    beta_reduce
    split_ifs with t
    · simp [t.self_of_nhds]
    · field_simp
end ProjectiveVarieties_1.centralizes_rational_vector
