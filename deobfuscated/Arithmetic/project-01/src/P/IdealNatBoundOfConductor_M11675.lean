import P.ShafarevichOfFieldBounds_M99734
import P.PrimeSpecializationOfUniformizer_M24418
set_option autoImplicit false

noncomputable section

open MvPolynomial NumberField Module SmoothHypersurfaces_1 SmoothHypersurfaces_1.EffectiveForm_1 ProjectiveVarieties_1.E ProjectiveVarieties_1.B ProjectiveVarieties_1.C ProjectiveVarieties_1.K.GeneralPosition_1

namespace ProjectiveVarieties_1.L

theorem ideal_nat_bound_of_conductor : SharpConductorHypotheses → dedekind_arithmetic_property_1 := by
  intro o
  obtain ⟨G, coordinate_field_condition_reindex, h⟩ := o.maps
  refine ⟨fun σ => G (σ + 1), coordinate_field_condition_reindex.comp Computable.succ, ?_⟩
  intro σ N n d K _ _ S hσ I R _ _ x g f
  obtain ⟨gt, T, ξ, a, b, c⟩ := C.binary_polynomial_absolute_value_condition.prime_specialization_of_uniformizer o g f
  exact C.binary_polynomial_absolute_value_condition.scalar_tower_polynomial_comparison.trans (h _ R (σ + 1) N _ ξ (by omega) ⟨T, fun A u => (a A u).trans (by omega), rfl⟩ b c R gt)

end ProjectiveVarieties_1.L
