import Statements.EffectiveMordell
import P.GaloisEquivariantPlaneData_M92723
import P.FieldValuedPoint_M83574

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace EffectiveMordell_3

theorem definitions_eq_2 :
    @EffectiveMordell.AbcStatement.absoluteLogHeight = @_root_.AbcStatement_1.ht ∧
    @EffectiveMordell.Arithmetic.PlaneModel.AlgebraicNumbers = @_root_.w_arith.PlaneModel_1.Alg_100 ∧
    @EffectiveMordell.Arithmetic.PlaneModel.Place = @_root_.w_arith.PlaneModel_1.Place_1 ∧
    @EffectiveMordell.Arithmetic.PlaneModel.Genus = @_root_.w_arith.PlaneModel_1.Genus_1 ∧
    @EffectiveMordell.Arithmetic.PlaneModel.HasLargeHeight = @_root_.w_arith.PlaneModel_1.HasLargeHeight_1 ∧
    @EffectiveMordell.Arithmetic.CurveHeights.Plane = @_root_.w_arith.ArithmeticCoordinates.GaloisEquivariantPlaneData ∧
    @EffectiveMordell.Arithmetic.SmoothCurve.formsOn = @_root_.w_arith.SmoothCurve_1.formsOn_1 ∧
    @EffectiveMordell.Arithmetic.SmoothCurve.constants = @_root_.w_arith.SmoothCurve_1.constants_1 ∧
    @EffectiveMordell.Arithmetic.SmoothCurve.localRing = @_root_.w_arith.SmoothCurve_1.localRing_1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

abbrev to_arithmetic_curve {F : Type} [Field F] (C : EffectiveMordell.Arithmetic.SmoothCurve F) : _root_.w_arith.SmoothCurve_1 F :=
  @_root_.w_arith.SmoothCurve_1.mk F _ C.X C.hom C.smooth C.proper C.integral

abbrev fixed_pair_of_finite_monotone {F : Type} [Field F] (C : _root_.w_arith.SmoothCurve_1 F) : EffectiveMordell.Arithmetic.SmoothCurve F :=
  @EffectiveMordell.Arithmetic.SmoothCurve.mk F _ C.X C.hom C.smooth C.proper C.integral

theorem inverse {F : Type} [Field F] :
    (∀ C : EffectiveMordell.Arithmetic.SmoothCurve F, fixed_pair_of_finite_monotone (to_arithmetic_curve C) = C ∧ (to_arithmetic_curve C).prime_matrix_condition_of_siegel_geometry = C.genus) ∧
    ∀ C : _root_.w_arith.SmoothCurve_1 F, to_arithmetic_curve (fixed_pair_of_finite_monotone C) = C :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

open MvPolynomial IntermediateField w_arith.PlaneModel_1 in
theorem model (G : MvPolynomial (Fin 2) Alg_100) :
    (∃ (C : EffectiveMordell.Arithmetic.SmoothCurve Alg_100) (x y : C.field),
      Transcendental Alg_100 x ∧ Alg_100⟮x, y⟯ = ⊤ ∧ aeval ![x, y] G = 0 ∧ 2 ≤ C.genus) ↔
    ∃ (C : _root_.w_arith.SmoothCurve_1 Alg_100) (x y : C.field),
      Transcendental Alg_100 x ∧ Alg_100⟮x, y⟯ = ⊤ ∧ aeval ![x, y] G = 0 ∧ 2 ≤ C.prime_matrix_condition_of_siegel_geometry :=
  ⟨fun ⟨C, x, y, h⟩ => ⟨to_arithmetic_curve C, x, y, h⟩, fun ⟨C, x, y, h⟩ => ⟨fixed_pair_of_finite_monotone C, x, y, h⟩⟩

theorem row (h : EffectiveMordell.Statement) : EffectiveMordell.JointStatement :=
  fun d δ K ist_101 ite_101 i G H hd hδ hG => @h.1 d δ K ist_101 ite_101 i G H hd hδ ((h.2 _).2 hG)

end EffectiveMordell_3

end
