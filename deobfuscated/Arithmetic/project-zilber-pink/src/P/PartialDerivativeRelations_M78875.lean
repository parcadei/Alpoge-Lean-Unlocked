import P.BlockMatrixCommutatorEq_M17472
import P.AuxiliaryPolynomialBounds_M62117

set_option autoImplicit false
namespace PolynomialMethods.prime_finset_condition_6
open finite_scale_index Matrix
variable {F : Sc}
theorem absolute_value_extension_of_matrix_extension (h : hypersurface_bound_of_invariant_family F) : exists_bounded_embedding_with_ideal_bounds F := h.1
theorem partial_derivative_relations (h : root_coroot_compatible_card_bound F) : repeated_block_matrix F := h.1
theorem auxiliary_polynomial_bounds_of_family (h : hypersurface_bound_of_invariant_family F) (D : IsHypersurfacePresentation) (R : ℕ) (s : HeightGrowthBounds D R) (m : W.valuative_differential_condition D) (c : ∃ g m, Nonempty (Sym_100.SeparatingFormFamily D.L D.y₀ g m)) : AdjointGeneratingTriple.AuxiliaryPolynomialBounds D (F R) :=
  h.2 D R s m c
end PolynomialMethods.prime_finset_condition_6
