import P.MatrixSplittingConditions_M91512
import P.HomogeneousGradientEstimate_M83943
import P.PolynomialExpressionBoundMapOfMonomial_M68655
set_option autoImplicit false

namespace ProjectiveVarieties_1.F
open MvPolynomial
theorem adjoint_spectral_condition_of_local : ProperReductionHypotheses → MatrixSplittingConditions := fun o N c k J _ _ _ G x hI cont_diff_at_smul_fderiv_apply hx => by
  obtain ⟨P, a, b, d, e, r, t, w⟩ := integral_block_form.prime_specialization_of_uniformizer hI (fun y frame_residual hy => by
    obtain ⟨ι, κ, h, h1, h2⟩ := cont_diff_at_smul_fderiv_apply k (RingHom.id k) y ⟨frame_residual, hy⟩
    rw [eval₂_mul] at h2
    obtain ⟨P, p, q⟩ := o.prime_ideal_of_moment_bounds N c k (G ∘ ι) κ y (fun i => hy _ (Ideal.subset_span ⟨ι i, rfl⟩)) (right_ne_zero_of_mul h2)
    exact ⟨P, p, fun f => (q f).trans ⟨fun ⟨g, u, v⟩ => ⟨g, u, Ideal.span_mono (Set.range_comp_subset_range ι G) v⟩,
      fun ⟨g, u, v⟩ => ⟨h * g, (map_mul (eval y) h g).trans_ne (mul_ne_zero (left_ne_zero_of_mul h2) u), by rw [mul_assoc]; exact local_analytic_sublevel_bound_1.mul_mem_of_mul_generators_mem h1 v⟩⟩⟩) hx.1 hx.2
  exact ⟨P, a, b, d, e, r, t, fun l => ⟨(w l).1, (w l).2.1, fun f m _ => ⟨0, Ideal.mul_mem_left _ _ ((w l).2.2 f m)⟩⟩⟩
end ProjectiveVarieties_1.F
