import P.SplitSystemBounds_M61294

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 PolynomialSubstitution_12

namespace split_system_coefficient_condition

theorem nested_polynomial_eval_iterate {s r : ℕ} {φ γ R : Type} [CommRing R] (P : SplitIndexSystem s r φ) (c : γ → R)
    (x : polynomial_index_family s r φ → R) (z : WeightedLevelRepresentation s r φ R)
    (hν : ∀ l k, z.ν l k = eval_nested_mv_polynomial c x (distance_sq_extrapolation_bound l k)) (j : ℕ) (l : Fin s ⊕ Fin r)
    (k : Fin (s + r)) :
    eval_nested_mv_polynomial c x (P.valuation_comparison_of_linear_forms (polynomial_level_representation (γ := γ)) j l k) = P.valuation_comparison_of_linear_forms z j l k := by
  unfold SplitIndexSystem.valuation_comparison_of_linear_forms
  split_ifs <;> simp [polynomial_level_representation, hν]

end split_system_coefficient_condition

theorem specialize_matrix_entries_and_det : split_system_coefficient_condition := by
  intro s r φ γ R _ P c x z hν
  refine ⟨split_system_coefficient_condition.nested_polynomial_eval_iterate P c x z hν, fun j => ?_⟩
  rw [split_index_polynomial_1, RingHom.map_det]
  congr 1
  ext a b
  simp [split_system_coefficient_condition.nested_polynomial_eval_iterate P c x z hν]

end w_arith.FixedDegree_1
