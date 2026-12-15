import P.ModelLiftingPrinciples_M35828
import P.ModelLiftingPrinciples_M89399
import P.ModelLiftingPrinciples_M09580
import P.FiniteConditionOfRadialContraction_M13894
import P.SlopeComparisonHypotheses_M58392

namespace w_arith.SmoothCurve_1
open PolynomialLinearAlgebra_1

theorem unipotent_cell_hypotheses : UnipotentCellHypotheses :=
  have s := Field.model_lifting_principles_1
  have c := Genus_1.OppositeUnipotentFactorization.eli_100
  have p := s.absolute_value_extension_laws s.closure
  ⟨finite_condition_of_radial_contraction, c, p, s.dedekind_condition_6 s.closure p, s.card_mul_error_le c s.closure p (s.dedekind_condition_6 s.closure p),
    s.dimension s.closure s.regular,
    s.expansion c s.closure p s.regular finite_condition_of_radial_contraction.exists_theta_mem_mul_with_smul_identity (s.parameter s.closure s.regular finite_condition_of_radial_contraction.exists_theta_mem_mul_with_smul_identity),
    Field.IntegralFieldExtensions_1.model_lifting_principles_1.top c s.closure p⟩

end w_arith.SmoothCurve_1
