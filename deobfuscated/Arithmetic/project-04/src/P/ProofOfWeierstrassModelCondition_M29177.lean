import Mathlib
import P.FrameSeparatorEqSquare_M96382
import P.SectionNeZeroOfInterpolation_M21818

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.F

theorem proof_of_weierstrass_model_condition : residue_matrix_condition_6.F.period_growth_coeff_mem :=
  residue_matrix_condition_6.F.AffineWeierstrassArithmetic.weierstrass_height_bound_of_add (fun K _ _ W _ fr => (residue_matrix_condition_6.C.weierstrass_modular_condition_2 K W fr).2.1)

end residue_matrix_condition_6.F
