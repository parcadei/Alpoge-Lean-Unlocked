import P.ExistsMultipleOfEigenvalueMem_M99354
import P.ValuationComparisonOfLinearForms_M52179

namespace ProjectiveVarieties_1.centralizes_rational_vector
open SmoothHypersurfaces_1.centralizes_rational_vector

theorem matrix_submodule_of_independence : exists_spanning_family_with_det_norm_sq → det_norm_sq_le_pairing_det_bound := fun gp N n r x T A l S u s hT hs => by
  obtain ⟨w, μ, a, b, κ, c, d⟩ := ComplexMatrixSubspaces.prime_specialization_of_uniformizer gp finProdFinEquiv x T A l S hT
  have e := pow_le_pow_left₀ (norm_nonneg _) (hs w a) 2
  rw [norm_mul] at e
  rw [norm_mul, b, d]
  refine le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (mul_le_mul c e (sq_nonneg _) (by positivity)) (sq_nonneg μ))

end ProjectiveVarieties_1.centralizes_rational_vector
