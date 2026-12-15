module
public import P.ModularValuationConditionHolds_M09011
public import P.ModularDiscriminantRhoEqZero_M94054
public import P.CardStabilizerSmul_M84649
public import P.CardStabilizerI_M55444
public import P.CardStabilizerRho_M94530
public import P.HasDerivAtModularAction_M55744

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

theorem natural_number_condition_1 : torsion_coordinate_polynomial_valuation_condition_1 := by
  intro τ
  split_ifs with h₀ h₁
  · obtain ⟨g, hg⟩ := (modular_valuation_condition_holds.2 UpperHalfPlane.ρ τ).1 (modular_discriminant_rho_eq_zero.trans h₀.symm)
    subst hg
    rw [card_stabilizer_smul, card_stabilizer_rho]
  · obtain ⟨g, hg⟩ := (modular_valuation_condition_holds.2 UpperHalfPlane.I τ).1 (modular_discriminant_at_i.trans h₁.symm)
    subst hg
    rw [card_stabilizer_smul, card_stabilizer_i]
  · exact card_stabilizer_generic h₀ h₁

end Corollaries_1
