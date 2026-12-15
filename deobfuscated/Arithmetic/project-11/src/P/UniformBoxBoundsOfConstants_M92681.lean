import P.CompactChartDensityGluing_M69642
import P.ScaleRadiusOfBoundedFiltration_M17630
import P.PrimeBoundOfAffineEnlargement_M29215

section

noncomputable section
namespace ExplicitBounds_1.MultivariatePolynomialBounds.PrimeMass_4
open Ari_102

theorem uniform_box_bounds_of_constants {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {C : ℝ} (hP : (3 + 4 * √integral_constant) * Real.pi ≤ C)
    (hC : 16 * 90 + 416 ≤ C) : d.UniformBoxBounds C :=
  ⟨by linarith, prime_measure_bound_of_le d hP, measure_bound_of_large_constant d (by linarith), prime_estimate_of_affine_threshold d (by linarith),
    lob_100 d (by linarith), log_estimate_of_large_constant d (by linarith), prime_finset_bound_of_ninety_le d
                              (by linarith),
    prime_estimate_of_composite_threshold d hC, prime_estimate_of_sum_threshold d (by linarith), global_estimate_of_combined_threshold d (by linarith)⟩

end ExplicitBounds_1.MultivariatePolynomialBounds.PrimeMass_4
