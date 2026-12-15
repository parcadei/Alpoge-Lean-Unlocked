import P.AdjoinGeneratorComparison_M41094
import P.ExistsFilteredSectionOfDegreeZero_M11281
import P.PairedIntegralsEqDiagonal_M73269

namespace w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair

theorem finite_condition_of_radial_contraction : ArithmeticProductHypotheses :=
  have s := Field.model_lifting_principles_1
  have p := s.absolute_value_extension_laws s.closure
  ⟨s.closure, p, s.dedekind_condition_6 s.closure p, s.card_mul_error_le Genus_1.OppositeUnipotentFactorization.eli_100 s.closure p (s.dedekind_condition_6 s.closure p),
    Field.exists_filtered_section_of_degree_zero, Field.IntegralFieldExtensions_1.local_section_differential⟩

theorem exists_arithmetic_estimate_threshold : Field.IntegralFieldExtensions_1.ApproximateInvariantBounds ∧ Field.IntegralFieldExtensions_1.intermediate_field_arithmetic_condition_2 :=
  ⟨Field.IntegralFieldExtensions_1.model_lifting_principles_1.slope Field.model_lifting_principles_1.closure, Field.IntegralFieldExtensions_1.model_lifting_principles_1.submodule_eq_1 Genus_1.OppositeUnipotentFactorization.eli_100⟩

theorem exists_uniform_finset_bound (s g : ℕ) (pos : 0 < g) (le : g ≤ s) :
    ∃ B, genus_rank_bound g s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) B :=
  ⟨_, (finite_bound_iff_shifted _ _ _ _).1 (mordell_bound_of_le s g pos le)⟩

end w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair
