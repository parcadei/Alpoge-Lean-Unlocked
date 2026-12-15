import Statements.EffectiveMordellDefinitions
import P.EnergyGapLePerturbedNormSq_M87023
import P.PlaneGenusIffIntermediateFieldEquation_M01366

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace EffectiveMordellProof

theorem plane_genus_iff_intermediate_field_equation : EffectiveMordell.Arithmetic.SmoothCurve.PlaneGenus ↔ _root_.w_arith.SmoothCurve_1.intermediate_field_equation_condition :=
  forall_congr' fun G => iff_congr Iff.rfl (and_congr Iff.rfl (EffectiveMordell_3.model G))

theorem sta_101 : EffectiveMordell.Statement ↔
    ((type_of% @_root_.w_arith.ArithmeticCoordinates.energy_gap_le_perturbed_norm_sq) ∧ (type_of% @_root_.w_arith.SmoothCurve_1.plane_genus_iff_intermediate_field_equation)) :=
  and_congr (Iff.of_eq EffectiveMordell_3.definitions_eq_2.2.2.2.2.2.1) plane_genus_iff_intermediate_field_equation

theorem statement_proved_2 : EffectiveMordell.Statement :=
  sta_101.mpr ⟨_root_.w_arith.ArithmeticCoordinates.energy_gap_le_perturbed_norm_sq, _root_.w_arith.SmoothCurve_1.plane_genus_iff_intermediate_field_equation⟩

theorem row : EffectiveMordell.JointStatement := EffectiveMordell_3.row statement_proved_2

end EffectiveMordellProof

end
