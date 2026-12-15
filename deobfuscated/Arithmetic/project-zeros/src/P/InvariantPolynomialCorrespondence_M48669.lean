module
public import P.BlockEvaluationBound_M98574
public import P.ArithmeticPlaceHypotheses_M26845
public import P.DirichletContinuationOfRh_M01869

@[expose] public section

noncomputable section
namespace com_125

theorem invariant_polynomial_correspondence : InvariantPolynomialCorrespondence.dirichlet_continuation_condition_1 := fun L _ _ _ δ prime_bound_le hδ =>
  prime_set_bound_of_small_delta (galois_prime_weight_condition L) prime_bound_le hδ.le
    (Field.Quantitative_1.galois_prime_weight_exceptional_bound L (Field.Quantitative_1.galois_field_of_place_hypotheses Field.Quantitative_1.arithmetic_place_hypotheses L) δ prime_bound_le hδ)

theorem dirichlet_continuation_theorem : dirichlet_continuation :=
  InvariantPolynomialCorrespondence.dirichlet_continuation_of_rh_1 invariant_polynomial_correspondence block_evaluation_bound

theorem dirichlet_continuation_criterion : dirichlet_continuation_condition :=
  InvariantPolynomialCorrespondence.dirichlet_continuation_of_rh invariant_polynomial_correspondence block_evaluation_bound

end com_125
