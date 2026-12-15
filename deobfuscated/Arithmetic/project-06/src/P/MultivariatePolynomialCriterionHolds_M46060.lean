import P.PolynomialBoundTransform_M43338
import P.MapNormAdjoinRoot_M33800

namespace w_arith.D
open Polynomial

theorem multivariate_polynomial_criterion_holds : bivariate_resultant_map := by
  intro R S _ _ φ G H hG
  exact map_norm_adjoin_root_1 (MvPolynomial.map φ) hG H

end w_arith.D
