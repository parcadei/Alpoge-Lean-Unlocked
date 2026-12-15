module

public import P.WindowKernel_M12242
public import P.PrimeCountScaleExpLe_M76774
public import P.AbsWindowKernelLe_M83020
public import P.PrimeTransformEqDirichletSeries_M25410

@[expose] public section

namespace com_125

open Real MeasureTheory Filter Topology

theorem window_kernel_lipschitz_on :
    ∃ L : NNReal, LipschitzOnWith L window_kernel (Set.Ici 0) := by
  refine ⟨1, LipschitzOnWith.of_dist_le_mul fun x _ y _ => ?_⟩
  have hc := continuous_normalized_prime_error
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, window_kernel, window_kernel,
    intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x) (C := 1)
    (f := fun u : ℝ => prime_count_scale (exp u) * exp (-u) - 1)
    fun u _ => by rw [Real.norm_eq_abs]; exact abs_normalized_prime_error_le_one u
  rw [Real.norm_eq_abs, one_mul] at hb
  exact hb

theorem laplace_window_kernel {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Set.Ioi (0 : ℝ), (window_kernel t : ℂ) * Complex.exp (-s * t) =
      1 / s * (((s + 1) ^ 2)⁻¹ * ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-(s + 1))
        - 1 / s) := by
  rw [prime_count_laplace_integrand hs, prime_count_laplace_eq hs,
    prime_transform_eq_dirichlet_series (w := s + 1) (by simp only [Complex.add_re, Complex.one_re]; linarith)]

end com_125
