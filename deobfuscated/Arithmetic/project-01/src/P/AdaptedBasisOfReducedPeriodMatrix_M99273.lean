import P.PolynomialSizeBounds_M82975
import P.ExistsKernelVectorOrBoundedMultiplier_M35805
set_option autoImplicit false

namespace SmoothHypersurfaces_1
theorem adapted_basis_of_reduced_period_matrix : Med_100 → adapted_derivation_basis := by
  intro red n r
  choose c hc using red
  refine ⟨(∑ m ∈ Finset.range (n * r + 1), ⌈c m⌉₊) * (r * n), fun K L _ _ _ _ _ g l => ?_⟩
  have := (RingOfIntegersArithmetic.exists_kernel_vector_or_bounded_multiplier K g).1
  obtain ⟨b, hb⟩ := hc _ (RingOfIntegersArithmetic.M K g) _ ((RingOfIntegersArithmetic.Q K g).comp (RingOfIntegersArithmetic.M K g).subtype.toAddMonoidHom) rfl (RingOfIntegersArithmetic.exists_kernel_vector_or_bounded_multiplier K g).2.2
  exact RingOfIntegersArithmetic.fin K g c l b hb
end SmoothHypersurfaces_1
