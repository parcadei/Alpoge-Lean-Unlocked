module

public import P.FilterCondition_M91195
public import P.Core_M51285
public import P.ExistsUniformGrowthConstants_M93477
public import P.DerivationExpansionComparison_M96647
public import P.AlgebraicRelationOfCofiniteSpecializat_M45850
public import P.ExistsUniformTraceBound_M21260
public import P.BoundLeNormMulPow_M18995

@[expose] public section

namespace Ari_102

theorem radical_bound_of_exponent_growth (h : exponent_growth_condition) : radical_bound_condition := Pri_101.full_smul_of_valuation_multiple Pri_101.hypersurface_bound_of_jacobian Pri_101.polynomial_bound_of_canonical_heights (Pri_101.bound_le_norm_mul_pow h)

theorem natural_radical_bound : radical_bound_condition :=
  let ⟨c⟩ := PolynomialEliminationData.filter_condition.nonempty_closed_flat_family
  radical_bound_of_exponent_growth (FiniteConfigurations.lifted_constraint_subspace c)

end Ari_102
