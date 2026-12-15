import P.RadicalModuleHypotheses_M20782
import P.TendstoOfFlatValuationTransfer_M69144
set_option autoImplicit false

open Metric Filter Topology in
theorem ProjectiveVarieties_1.finite_condition_of_metric_control : SmoothHypersurfaces_1.centralizes_rational_vector.analytic_differentiability_condition → ProjectiveVarieties_1.bilinear_growth_of_intertwiner_bounds := by
  intro padic_series_coeff N n d a b J c R θ G m local_pair_relation f
  obtain ⟨e, he, e1⟩ : ∃ e : Fin 1 → ℂ, (fun _ => 1) = e ∧ ‖e‖ = 1 := ⟨_, rfl, (pi_norm_const (1 : ℂ)).trans norm_one⟩
  have v : ∀ y, ProjectiveVarieties_1.compact_chart_density_gluing d θ G y = ‖ProjectiveVarieties_1.exists_rational_intertwiner_of_weight_vanishing d θ G y e‖ ^ 2 := fun y => (ProjectiveVarieties_1.lie_trace_nondegeneracy.tendsto_of_flat_valuation_transfer _).trans (congrArg (fun u => ‖ProjectiveVarieties_1.exists_rational_intertwiner_of_weight_vanishing d θ G y u‖ ^ 2)
    ((funext fun i => by rw [Subsingleton.elim i 0, Pi.single_eq_same]).trans he))
  have mt : ∀ t ∈ ball (0 : ℂ) R, t • e ∈ ball (0 : Fin 1 → ℂ) R := fun t h => by rwa [mem_ball_zero_iff, norm_smul, e1, mul_one, ← mem_ball_zero_iff]
  have matrix_reduction_of_auxiliary_bounds : ContinuousOn (fun t : ℂ => ProjectiveVarieties_1.compact_chart_density_gluing d θ G (t • e)) (ball 0 R) :=
    (Complex.continuous_re.comp_continuousOn ((m.cont 1 _ G f e e).comp (continuous_id.smul continuous_const).continuousOn mt)).congr fun t _ =>
      (v _).trans (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
  have q := padic_series_coeff (fun t => ProjectiveVarieties_1.compact_chart_density_gluing d θ G (t • e)) 0 R c m.pos matrix_reduction_of_auxiliary_bounds (fun t h p => by
    obtain ⟨g, C, g1, g2, lift_compatibility_of_intertwining⟩ := m.support 1 _ G f _ (mt t h) p e
    have s : Tendsto (fun s : ℂ => s - t) (𝓝 t) (𝓝 0) := (continuous_id.sub continuous_const).tendsto' t 0 (sub_self t)
    refine ⟨fun s => g (s - t), C, g1.comp_of_eq (analyticAt_id.sub analyticAt_const) (sub_self t), ?_, (s.eventually lift_compatibility_of_intertwining).mono fun z k => ?_⟩
    · simpa only [sub_self, zero_smul, add_zero] using g2
    · simpa only [sub_zero, ← add_smul, add_sub_cancel, ← v] using k) 0 (mem_ball_self local_pair_relation)
  simp only [zero_smul, v, sub_zero, norm_zero, zero_pow two_ne_zero] at q
  rw [he]
  refine q.trans_eq ?_
  rw [sq (R ^ 2), mul_div_mul_right _ _ (pow_pos local_pair_relation 2).ne']
