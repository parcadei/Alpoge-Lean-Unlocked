import P.ArithmeticAction_M26055

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace NumberFieldPolynomials_1

def binary_map_point_condition {K : Type} [Field K] {de : ℕ} (f : HomogeneousBinaryMap K de) (x : Option K) : Prop :=
  ∃ m n : ℕ, m < n ∧ ∃ c : K, c ≠ 0 ∧
    f.arithmeticAction_1^[n] (derivation_embedding_entry_1 x) = c • f.arithmeticAction_1^[m] (derivation_embedding_entry_1 x)

def binary_map_point_card_bound_of_special_linear (de : ℕ) : Prop :=
  2 ≤ de → ContainsSpecialLinear_1 de →
    ∃ c : ℕ, 0 < c ∧
      ∀ (K : Type) [Field K] [NumberField K] (f : HomogeneousBinaryMap K de) (T : Finset (Option K)),
        (∀ x ∈ T, binary_map_point_condition f x) →
        (T.card : ℝ) ≤ (c : ℝ) * (Module.finrank ℚ K : ℝ) ^ (1080 : ℕ)

end NumberFieldPolynomials_1
