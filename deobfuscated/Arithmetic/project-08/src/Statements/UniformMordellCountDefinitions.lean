import Statements.UniformMordellCount
import P.Bounded_M51105
import P.FieldValuedPoint_M83574

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace UniformMordellCount_1

theorem definitions_eq_2 :
    @UniformMordellCount.Arithmetic.VojtaInequality.EffectiveForm.jump = @_root_.w_arith.V.EffectiveForm_1.jump_1 ∧
    @UniformMordellCount.Arithmetic.SmoothCurve.formsOn = @_root_.w_arith.SmoothCurve_1.formsOn_1 ∧
    @UniformMordellCount.Arithmetic.SmoothCurve.constants = @_root_.w_arith.SmoothCurve_1.constants_1 ∧
    @UniformMordellCount.Arithmetic.SmoothCurve.localRing = @_root_.w_arith.SmoothCurve_1.localRing_1 :=
  ⟨rfl, rfl, rfl, rfl⟩

abbrev to_arithmetic_curve {F : Type} [Field F] (C : UniformMordellCount.Arithmetic.SmoothCurve F) : _root_.w_arith.SmoothCurve_1 F :=
  @_root_.w_arith.SmoothCurve_1.mk F _ C.X C.hom C.smooth C.proper C.integral

abbrev fixed_pair_of_finite_monotone {F : Type} [Field F] (C : _root_.w_arith.SmoothCurve_1 F) : UniformMordellCount.Arithmetic.SmoothCurve F :=
  @UniformMordellCount.Arithmetic.SmoothCurve.mk F _ C.X C.hom C.smooth C.proper C.integral

theorem inverse {F : Type} [Field F] :
    (∀ C : UniformMordellCount.Arithmetic.SmoothCurve F, fixed_pair_of_finite_monotone (to_arithmetic_curve C) = C ∧ (to_arithmetic_curve C).prime_matrix_condition_of_siegel_geometry = C.genus) ∧
    ∀ C : _root_.w_arith.SmoothCurve_1 F, to_arithmetic_curve (fixed_pair_of_finite_monotone C) = C :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

theorem points (G : ℕ → ℕ) :
    UniformMordellCount.Arithmetic.SmoothCurve.UniformPoints G ↔ _root_.w_arith.SmoothCurve_1.uniform_mordell_count_bound G :=
  ⟨fun h F ist_101 ite_101 C => @h F ist_101 ite_101 (fixed_pair_of_finite_monotone C), fun h F ist_101 ite_101 C => @h F ist_101 ite_101 (to_arithmetic_curve C)⟩

end UniformMordellCount_1

end
