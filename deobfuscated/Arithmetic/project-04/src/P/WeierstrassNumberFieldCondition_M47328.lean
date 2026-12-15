import P.BinaryMapPointCondition_M03585

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace NumberFieldPolynomials_1

def weierstrass_number_field_condition_5 : Prop :=
  ContainsSpecialLinear_1 4 → ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic]
    (T : Finset W.toAffine.Point), (∀ P ∈ T, IsOfFinAddOrder P) → T.card ≤ c * Module.finrank ℚ K ^ 1080

def weierstrass_degree_condition_4 (de : ℕ) : Prop :=
  2 ≤ de → ContainsSpecialLinear_1 de → ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : HomogeneousBinaryMap K de) (x : Option K),
    ¬ binary_map_point_condition f x → size f / (de : ℝ) ^ (c * Module.finrank ℚ K ^ 1080) ≤ binary_map_height f x

end NumberFieldPolynomials_1
