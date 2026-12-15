import Statements.UniformMordellCountSharp
import P.DegreeBoundSpec_M25770

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace UniformMordellCountSharpProofM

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

theorem differential_membership_iff :
    @UniformMordellCountSharp.AbcStatement.absoluteLogHeight = @_root_.AbcStatement_1.ht ∧
    @UniformMordellCountSharp.Corollaries.Curves.DegreeLe = @_root_.Corollaries_1.Curves_1.DegreeLe_1 ∧
    @UniformMordellCountSharp.Corollaries.Curves.height = @_root_.Corollaries_1.Curves_1.height_1 ∧
    @UniformMordellCountSharp.Arithmetic.CurveBounds.strongBound = @_root_.w_arith.CurveBounds_1.strongBound_1 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem is_model_iff_integral_projective_family {k K : Type} [Field k] [Field K] [Algebra k K] (G : Polynomial (Polynomial k)) (t y : K) :
    UniformMordellCountSharp.Corollaries.Curves.IsModel G t y ↔ _root_.Corollaries_1.Curves_1.IntegralProjectiveFamily G t y :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩⟩

theorem model (G : ℕ → ℕ) :
    UniformMordellCountSharp.Arithmetic.SmoothCurve.UniformModel G ↔ _root_.w_arith.SmoothCurve_1.uniform_mordell_bound_2 G :=
  ⟨fun h F ist_101 ite_101 C hg hc =>
    (@h F ist_101 ite_101 (fixed_pair_of_finite_monotone C) hg hc).elim fun P a => a.elim fun t b => b.elim fun y c =>
      ⟨P, t, y, (is_model_iff_integral_projective_family P t y).mp c.1, c.2⟩,
   fun h F ist_101 ite_101 C hg hc =>
    (@h F ist_101 ite_101 (to_arithmetic_curve C) hg hc).elim fun P a => a.elim fun t b => b.elim fun y c =>
      ⟨P, t, y, (is_model_iff_integral_projective_family P t y).mpr c.1, c.2⟩⟩

theorem sta_101 : UniformMordellCountSharp.Model ↔ (type_of% @_root_.w_arith.SmoothCurve_1.strong_bound_spec) := by
  unfold UniformMordellCountSharp.Model
  rw [differential_membership_iff.2.2.2]
  exact model _

theorem statement_proved_2 : UniformMordellCountSharp.Model := sta_101.mpr _root_.w_arith.SmoothCurve_1.strong_bound_spec

end UniformMordellCountSharpProofM

end
