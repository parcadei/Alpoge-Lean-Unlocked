module
public import P.ExtensionDegreeCondition_M52356

@[expose] public section

noncomputable section

namespace Corollaries_1.ArithmeticHeights_1

def finite_index_bound_17 (B : ℕ) : Prop :=
  ∀ S T : Set ℂ, complex_set_condition_1 S → T ⊆ S → B < T.encard →
    EuclideanGeometry.Cospherical T →
      ∃ T' ⊆ S, (S \ T').encard ≤ 3 ∧ EuclideanGeometry.Cospherical T'

def finite_index_condition_9 : Prop := ∀ B : ℕ, bounded_polynomial_property B → finite_index_bound_17 (B + 7)

def almost_collinear_or_cospherical (N : ℕ) : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), planar_set_condition_1 S → N < S.encard →
    ∃ T ⊆ S, (Collinear ℝ T ∧ (S \ T).encard ≤ 4) ∨
      (EuclideanGeometry.Cospherical T ∧ (S \ T).encard ≤ 3)

def finite_family_condition_13 : Prop :=
  ∀ N B : ℕ, extension_degree_condition_1 N → finite_index_bound_17 B → almost_collinear_or_cospherical (N + B + 4)

end Corollaries_1.ArithmeticHeights_1
