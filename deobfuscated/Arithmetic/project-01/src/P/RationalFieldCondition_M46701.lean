module
public import P.WeightedNormMulLe_M87218

@[expose] public section

namespace w_arith.AbelianHeights_1.PolynomialAlgebra_1

def rational_field_condition_3 : Prop :=
  ∃ (F : ProjectiveChartData ℤ (RatFunc ℚ) 0) (i : F.Open) (E : Fin 0 → F.rank_condition_eq),
    F.den i * F.minor E = 1 ∧ ∀ (k : Type) [Field k], Nonempty (F.ResidueFieldSpecialization k)

def rational_field_condition_1 : Prop := curve_open_pair_data.polynomial_tensor_condition_1 → rational_field_condition_3

end w_arith.AbelianHeights_1.PolynomialAlgebra_1
