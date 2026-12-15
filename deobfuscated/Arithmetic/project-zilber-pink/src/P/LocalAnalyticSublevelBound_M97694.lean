import Mathlib
import P.DistLeOfRareResidueError_M16618
set_option autoImplicit false

namespace MatrixSubmoduleGeometry

open Complex Filter Topology

theorem local_analytic_sublevel_bound : local_analytic_sublevel_bound_1 := by
  intro ι _ _ E J f g hf hg hfg
  by_contra eva_108
  obtain ⟨eq_zero_of_rat_mul_integral, hg0⟩ := not_or.mp eva_108
  obtain ⟨q, hq⟩ : ∃ q, f q ≠ 0 := by simpa using Function.ne_iff.mp eq_zero_of_rat_mul_integral
  obtain ⟨q', hq'⟩ : ∃ q', g q' ≠ 0 := by simpa using Function.ne_iff.mp hg0
  set w := q' - q with hw
  set e : ℂ → ℂ := fun t => exp ((Real.pi * ‖t‖ ^ 2 * exists_bounded_radical_certificate E J w / 2 : ℝ) : ℂ) with he
  set F : ℂ → ℂ := fun t => PeriodUniformization E q f (exists_uniform_bound_of_small_sq_integral J t w) * e t with hF
  set G : ℂ → ℂ := fun t => PeriodUniformization E q g (exists_uniform_bound_of_small_sq_integral J t w) * e t with hG
  have h_diff_80 : Differentiable ℂ F := hf.exists_uniform_residue_bound q w
  have h_loc_19712 : Differentiable ℂ G := hg.exists_uniform_residue_bound q w
  have hFG : ∀ t, F t * G t = 0 := by
    intro t
    have h := hfg (exists_uniform_bound_of_small_sq_integral J t w + q)
    calc F t * G t
        = (f (exists_uniform_bound_of_small_sq_integral J t w + q) * g (exists_uniform_bound_of_small_sq_integral J t w + q)) * (eval_product_coeff_relation (exists_integral_adjoint_separator E q (exists_uniform_bound_of_small_sq_integral J t w) / 2) * e t) ^ 2 := by
          simp only [hF, hG, PeriodUniformization]
          ring
      _ = 0 := by rw [h, zero_mul]
  have hF0 : F 0 ≠ 0 := by
    have hcs : exists_uniform_bound_of_small_sq_integral J 0 w = 0 := by simp [exists_uniform_bound_of_small_sq_integral]
    simp only [hF, he, PeriodUniformization, hcs, zero_add]
    exact mul_ne_zero (mul_ne_zero (exp_ne_zero _) hq) (exp_ne_zero _)
  have continuous_matrix_eq : G 1 ≠ 0 := by
    have hcs : exists_uniform_bound_of_small_sq_integral J 1 w = w := by simp [exists_uniform_bound_of_small_sq_integral]
    have hq'' : w + q = q' := by simp [hw]
    simp only [hG, he, PeriodUniformization, hcs, hq'']
    exact mul_ne_zero (mul_ne_zero (exp_ne_zero _) hq') (exp_ne_zero _)
  have h_loc_20355 : G =ᶠ[𝓝 0] 0 := by
    filter_upwards [h_diff_80.continuous.continuousAt.eventually_ne hF0] with t ht
    exact (mul_eq_zero.mp (hFG t)).resolve_left ht
  have h_mem_309 : AnalyticOnNhd ℂ G Set.univ := Complex.analyticOnNhd_univ_iff_differentiable.mpr h_loc_19712
  exact continuous_matrix_eq (h_mem_309.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ 0) h_loc_20355 (Set.mem_univ 1))

end MatrixSubmoduleGeometry
