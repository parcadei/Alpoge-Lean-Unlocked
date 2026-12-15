module
public import P.HomogeneousVanishingBound_M88718
public import P.CoordinateMinor_M82343
public import P.Value_M15303

@[expose] public section

namespace w_arith.Deduction_1.BinaryValues_1

def modular_independence_reduction_3 : Prop := ∀ (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ), w_arith.V.EffectiveForm_1.uniform_arithmetic_bounds_1 e C → elimination_value

def core_conclusion_1 : Prop := ∀ K : ℕ → ℕ, Corollaries_1.PolynomialAdjoin.nat_sequence_growth_condition K → exists_uniform_sharp_mordell_bound

end w_arith.Deduction_1.BinaryValues_1
