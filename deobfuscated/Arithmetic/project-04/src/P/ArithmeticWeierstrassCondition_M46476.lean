module
public import P.CurveConditionOfNonintegralJ_M43456
public import P.EisensteinFourNeZeroAtI_M19759
public import P.WeierstrassDegreeBound_M35681

@[expose] public section

namespace Corollaries_1

theorem arithmetic_weierstrass_condition : weierstrass_height_condition_10 :=
  ⟨fun _ _ _ W _ hj ↦ curve_condition_of_nonintegral_j W hj, special_curve_not_admissible⟩

end Corollaries_1
