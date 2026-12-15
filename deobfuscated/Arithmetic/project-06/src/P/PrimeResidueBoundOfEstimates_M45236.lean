module
public import P.GeneratedFunctionAlgebraMulSl_M91096
public import P.ExistsBoundedCounterexampleCondition_M80534
public import P.LocalFactorCongruence_M58271
public import P.ExistsModularBoundInBall_M14001

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

theorem prime_residue_bound_of_estimates (hF : matrix_fourier_inversion_and_hyperplane_sum) (blo_104 : modular_discriminant_surj_and_orbit_fibers) (hO : valuation_bound_condition_7) (hSt : torsion_coordinate_polynomial_valuation_condition_1)
    (hI : truncated_series_prime_ideal_condition) (hL : arithmetic_orbit_condition)
    (hH : prime_decomposition_condition_4) (hD : dedekind_arithmetic_condition_8) (hS : torsion_coordinate_polynomial_valuation_condition) : modular_lifting_condition_1 := by
  intro p _ t N₀ m₀ c F hp ht H
  obtain ⟨A, r, b, β, n, m, R, h⟩ := H.exists_prime_kernel_expansion hF hp ht
  exact ⟨N₀ / 50000, A, r, b, β, n, m, R,
    { pos := h.pos
      pole := h.pole
      expansion := h.expansion
      modular_reindex := h.modular_reindex
      level := h.level
      tensor := h.tensor
      twist := h.twist
      filtration_transport_of_isometry := h.filtration_transport_of_isometry
      filtered_independent_frame := h.filtered_independent_frame
      order := fun ψ τ₁ τ₂ s hψ hs => h.order ψ τ₁ τ₂ s hψ hs
      ne_zero := fun ψ τ₁ τ₂ hψ hX => h.local_factor_congruence hF blo_104 hO hSt H ht ψ τ₁ τ₂ hψ hX
      size := fun ψ τ₁ τ₂ hψ => h.size blo_104 hI hL hH hD hS H hp ht ψ τ₁ τ₂ hψ }⟩

end Corollaries_1
