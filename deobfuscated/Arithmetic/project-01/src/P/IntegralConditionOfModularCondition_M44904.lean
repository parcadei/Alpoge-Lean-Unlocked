import P.ReductionAndAtlasHypotheses_M18148
import P.ExistsColumnChoiceForDetProduct_M26259

set_option autoImplicit false

theorem ProjectiveVarieties_1.integral_condition_of_modular_condition : ProjectiveVarieties_1.ReductionAndAtlasHypotheses → ProjectiveVarieties_1.UniformDehomogenizationBounds → ProjectiveVarieties_1.valuation_extension_condition_214 → ProjectiveVarieties_1.valuation_extension_condition_34 :=
  fun _ _ fn k L _ _ _ _ B _ fg => ProjectiveVarieties_1.ValuativeIntegrality.integral_derivation_of_integral B fg (fn k L B fg)
