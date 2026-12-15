module
public import P.StandardMonomialFamily_M01572
public import P.DerivationConstraintOfEtale_M68453
public import P.HtNatCastLeLog_M37771
public import P.DetMemSubring_M10102

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1

private theorem absolute_value_estimate_3 : absolute_value_condition_5 := by
  intro h_arg_353 h_arg_6737 h_loc_24952 hV _ G G' h_le_8207 h_loc_4793 F K _ _ _ _ 𝓑 P₀ y g H q P z hS hPl hN hE
  obtain ⟨S, hcard, h_loc_24376, hint⟩ :=
    h_arg_6737 hV (h_arg_353 hV) G G' h_le_8207 h_loc_4793 F K 𝓑 P₀ y g H q hS hPl hN
  refine ⟨S, hcard, h_loc_24376, fun w L hw h_loc_10887 hL e he D β hD => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hint w hw h_loc_10887
  exact h_loc_24952 F K 𝓑 y H q P z w L hPl hN hE hw hL h1 h2 h3 h4 e he D β hD

theorem absolute_value_bound_14 : uniform_absolute_value_estimate :=
  absolute_value_estimate_3 number_field_polynomial_bound_30 pol_111
    number_field_local_bound_1

end Corollaries_1.Curves_1
