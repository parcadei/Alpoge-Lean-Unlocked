import Statements.UniformMordellCountSharp
import P.UniformMordellCountBoundAckermann_M64130

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace UniformMordellCountSharpProofC

theorem definitions_eq_2 :
    @UniformMordellCountSharp.Arithmetic.SmoothCurve.formsOn = @_root_.w_arith.SmoothCurve_1.formsOn_1 ∧
    @UniformMordellCountSharp.Arithmetic.SmoothCurve.constants = @_root_.w_arith.SmoothCurve_1.constants_1 ∧
    @UniformMordellCountSharp.Arithmetic.SmoothCurve.localRing = @_root_.w_arith.SmoothCurve_1.localRing_1 :=
  ⟨rfl, rfl, rfl⟩

abbrev to_arithmetic_curve {F : Type} [Field F] (C : UniformMordellCountSharp.Arithmetic.SmoothCurve F) : _root_.w_arith.SmoothCurve_1 F :=
  @_root_.w_arith.SmoothCurve_1.mk F _ C.X C.hom C.smooth C.proper C.integral

abbrev fixed_pair_of_finite_monotone {F : Type} [Field F] (C : _root_.w_arith.SmoothCurve_1 F) : UniformMordellCountSharp.Arithmetic.SmoothCurve F :=
  @UniformMordellCountSharp.Arithmetic.SmoothCurve.mk F _ C.X C.hom C.smooth C.proper C.integral

theorem inverse {F : Type} [Field F] :
    (∀ C : UniformMordellCountSharp.Arithmetic.SmoothCurve F, fixed_pair_of_finite_monotone (to_arithmetic_curve C) = C ∧ (to_arithmetic_curve C).prime_matrix_condition_of_siegel_geometry = C.genus) ∧
    ∀ C : _root_.w_arith.SmoothCurve_1 F, to_arithmetic_curve (fixed_pair_of_finite_monotone C) = C :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

theorem points (G : ℕ → ℕ) :
    UniformMordellCountSharp.Arithmetic.SmoothCurve.UniformPoints G ↔ _root_.w_arith.SmoothCurve_1.uniform_mordell_count_bound G :=
  ⟨fun h F ist_101 ite_101 C => @h F ist_101 ite_101 (fixed_pair_of_finite_monotone C), fun h F ist_101 ite_101 C => @h F ist_101 ite_101 (to_arithmetic_curve C)⟩

theorem sta_101 : UniformMordellCountSharp.Count ↔ (type_of% @_root_.w_arith.SmoothCurve_1.uniform_mordell_count_bound_ackermann) :=
  points _

theorem statement_proved_2 : UniformMordellCountSharp.Count := sta_101.mpr _root_.w_arith.SmoothCurve_1.uniform_mordell_count_bound_ackermann

end UniformMordellCountSharpProofC

end
