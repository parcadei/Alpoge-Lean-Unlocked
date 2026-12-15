module
public import P.ExistsMultipleOfEigenvalueMem_M23882
public import P.OrderedFamilyIso_M29411
public import P.CombinedArithmeticConditions_M53852

@[expose] public section

open Corollaries_1 UpperHalfPlane Matrix Real Module
open scoped MatrixGroups Classical

namespace PrimeValuations.decode_assignment
noncomputable section

theorem witt_discriminant_condition_holds : PrimeValuations.witt_discriminant_condition := fun p _ i y hp hy _ => by
  by_cases hi : i ≤ 4
  swap
  · exact ⟨1, p ^ 2, 0, 0, one_pos, le_rfl, fun U hU => by rcases hU.2 with h | h <;> omega⟩
  obtain ⟨a, ha0, ha⟩ := exists_integral_discriminant_expansion
  obtain ⟨-, hW, hE, hG, hR, hS, -⟩ := prime_residue_properties
  obtain ⟨h_mem_1851, hO, -, blo_104, -⟩ := combined_arithmetic_conditions
  have : FiniteDimensional ℚ (bivariate_coefficient_ring p) := finite_dimensional_modular_span hW hE hG hS blo_104 h_mem_1851 ha ha0
  obtain ⟨M, α, β, hM, h1, h2, h3, h4, h5⟩ := exists_linear_coefficient_projections (p := p) prime_residue_condition_holds_17 finite_group_bound
    (discriminant_fourier_large_prime prime_residue_condition_holds_17 hW hE hG hS blo_104 hR h_mem_1851 hO hp ha ha0) hi hy
  obtain ⟨d, F, z, hd, h⟩ := exists_common_number_field_extension h3 h5
  exact ⟨_, M, _, _, by have := Fintype.card_pos (α := OrderedFamilyIso p); positivity, hM,
    fun U hU => subspace_weight_comparison h1 h2 h4 hd h hU.1⟩

end
end PrimeValuations.decode_assignment
