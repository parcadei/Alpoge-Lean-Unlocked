module
public import P.EllipticLocalBound_M81770
public import P.AckermannIntermediateFieldBound_M60054

@[expose] public section

namespace Corollaries_1

def analytic_transform_condition : Prop := WeierstrassArithmetic_3.torsion_reduction_principle → elliptic_local_bound_1

def analytic_evaluation_condition_3 : Prop := WeierstrassArithmetic_3.torsion_reduction_principle → weierstrass_valuation_condition_12

end Corollaries_1
