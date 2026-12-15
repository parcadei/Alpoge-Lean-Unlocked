import P.SharpConductorHypotheses_M17918
import P.FieldRangeLeOfRatiosGenerate_M66428
set_option autoImplicit false

namespace ProjectiveVarieties_1.C
open MvPolynomial SmoothHypersurfaces_1 ProjectiveVarieties_1.B

theorem general_type_of_valued_coordinates : SharpConductorHypotheses → point_set_with_small_value_inclusion.shafarevich_variety_condition := by
  intro o N n d a b K _ _ S I a0 exi_122 M g
  refine ⟨((o.exists_bihomogeneous_coordinates N n K I).1 d a b M).1, M.cut, fun R _ _ x f => ?_, fun v m => (g v m).imp fun _ q => ((o.exists_bihomogeneous_coordinates N n _ _).1 d a b q).1⟩
  obtain ⟨J, _, G, h, rfl⟩ := MonomialCoordinates.exists_polynomial_relations_of_integral M.cut
  obtain ⟨⟨l, padic_value_prime_zpow⟩, R₀, _, _, x₀, h_arg_6530, gt⟩ := MonomialCoordinates.field_range_le_of_ratios_generate o.toReductionAndAtlasHypotheses o.polynomial_valuation_condition_holds_4 o.polynomial_valuation_condition_63 a0 exi_122 h M
  have compatible_lift_of_unit_eval : polynomial_system_point_condition G x := ⟨⟨fun z => padic_value_prime_zpow ((f.1 _ 1 (isHomogeneous_X K l)).2 ((aeval_X x l).trans (congrFun z l))), f.1⟩, f.2⟩
  obtain ⟨e⟩ := (o.finite_field_condition_10 N d K R₀ J G x₀ h h_arg_6530).2.2.1 R x compatible_lift_of_unit_eval
  exact MonomialCoordinates.trdeg_of_independent_coordinate_polynomials o.sub e gt (o.finite_field_condition_10 N d K R J G x h compatible_lift_of_unit_eval).2.1
end ProjectiveVarieties_1.C
