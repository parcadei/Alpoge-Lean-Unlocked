import P.PowerSeriesEvaluationCondition_M24435
import P.NormalizedWeightCoordinates_M37564

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.prime_measure_bound_condition_1
open finite_scale_index finite_scale_index.BinaryPolynomial_1

def tagged_matrix_family_condition (P : ∀ {n : ℕ} (_ : IntegralLieBracket n) (ι : Type) [Fintype ι] [DecidableEq ι], ℕ → ℕ → Prop) : Prop :=
  ∀ n (L : IntegralLieBracket n) (ι : Type) [Fintype ι] [DecidableEq ι] (c₀ R : ℕ), ContainsSpecialLinear_1 R → n ≤ R → (∀ i j k, |L.c i j k| ≤ R) →
    Fintype.card ι ≤ R → c₀ ≤ R → P L ι c₀ R
def tagged_matrix_uniform_bound (F : ℕ → ℕ) : Prop := tagged_matrix_family_condition fun L ι _ _ c₀ R => (homogeneous_system_of_integral_extension L).Nonempty → ∃ c ≤ F R,
  ∀ (O : ValuationSubring ℂ) β U (d : Loc L ι c₀ O β U), d.finite_index_span_condition → EquivariantThetaMap L O ((c.factorial * β) ^ c) U
def admissible_growth (F : ℕ → ℕ) : Prop := tagged_matrix_family_condition fun L ι _ _ c₀ R => valuation_subring_family_condition (F R) (subspace_weight c₀ L ι)

end PolynomialMethods.prime_measure_bound_condition_1
