import Statements.EffectiveShafarevich
import P.ValuationEstimateOfLocalCoordinates_M07611

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1600000

noncomputable section
namespace EffectiveShafarevich_1

abbrev toC {F : Type} [Field F] (C : EffectiveShafarevich.Arithmetic.SmoothCurve F) : _root_.w_arith.SmoothCurve_1 F :=
  @_root_.w_arith.SmoothCurve_1.mk F _ C.X C.hom C.smooth C.proper C.integral

abbrev generated_degree_bound_of_zero_free_polydisc {F : Type} [Field F] (C : _root_.w_arith.SmoothCurve_1 F) : EffectiveShafarevich.Arithmetic.SmoothCurve F :=
  @EffectiveShafarevich.Arithmetic.SmoothCurve.mk F _ C.X C.hom C.smooth C.proper C.integral

theorem inverse {F : Type} [Field F] : (∀ C : EffectiveShafarevich.Arithmetic.SmoothCurve F, generated_degree_bound_of_zero_free_polydisc (toC C) = C) ∧
    ∀ C : _root_.w_arith.SmoothCurve_1 F, toC (generated_degree_bound_of_zero_free_polydisc C) = C := ⟨fun _ => rfl, fun _ => rfl⟩

theorem definitions_eq_2 :
    @EffectiveShafarevich.AbcStatement.absoluteLogHeight = @_root_.AbcStatement_1.ht ∧
    @EffectiveShafarevich.Arithmetic.CurveReduction.HasPlaneModel = @_root_.w_arith.scalar_extension_condition_1.bounded_extension_condition_2 ∧
    @EffectiveShafarevich.Arithmetic.CurveReduction.conductorSize = @_root_.w_arith.scalar_extension_condition_1.prime_set_weight ∧
    @EffectiveShafarevich.Arithmetic.SmoothCurve.formsOn = @_root_.w_arith.SmoothCurve_1.formsOn_1 ∧
    @EffectiveShafarevich.Arithmetic.SmoothCurve.constants = @_root_.w_arith.SmoothCurve_1.constants_1 ∧
    @EffectiveShafarevich.Arithmetic.SmoothCurve.localRing = @_root_.w_arith.SmoothCurve_1.localRing_1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem small (A : ℕ → ℕ) : EffectiveShafarevich.Arithmetic.SmoothCurve.SmallModel A ↔ _root_.w_arith.SmoothCurve_1.effective_growth_condition A := by
  constructor
  · intro h F _ _ C S hg hS
    exact h F (generated_degree_bound_of_zero_free_polydisc C) S hg hS
  · intro h F _ _ C S hg hS
    exact h F (toC C) S hg hS

theorem iff : EffectiveShafarevich.Statement ↔ _root_.w_arith.SmoothCurve_1.effective_growth_condition (fun b => ack 28 (b + 5)) := small _

end EffectiveShafarevich_1
end
