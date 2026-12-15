import Statements.BombieriLangConjecture
import P.ModelLiftingPrinciples_M33423

namespace BombieriLangConjectureProofB

theorem definitions_eq_2 :
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.wedgeD = @_root_.w_arith.V.SchemeSetting_1.wedgeD_1 ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.PluriForm = @_root_.w_arith.V.SchemeSetting_1.PluriForm_1 ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.HasTrdeg = @_root_.w_arith.V.SchemeSetting_1.HasTrdeg_1 ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.IndependentRatios = @_root_.w_arith.V.SchemeSetting_1.IndependentRatios_1 ∧
    @BombieriLangConjecture.Arithmetic.Hyperbolic.Log.OffBoundary = @_root_.w_arith.Hyperbolic_1.Log_1.OffBoundary_1 ∧
    @BombieriLangConjecture.Arithmetic.Hyperbolic.Log.IsLogOn = @_root_.w_arith.Hyperbolic_1.Log_1.IsLogOn_1 ∧
    @BombieriLangConjecture.Arithmetic.Hyperbolic.Log.IsLogGeneralType = @_root_.w_arith.Hyperbolic_1.Log_1.IsLogGeneralType_1 ∧
    @BombieriLangConjecture.Arithmetic.Hyperbolic.HyperbolicFinite = @_root_.w_arith.Hyperbolic_1.HyperbolicFinite_1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def projective_criterion_of_model {k K : Type} [Field k] [Field K] [Algebra k K] (Y : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.Model k K) :
    _root_.w_arith.V.SchemeSetting_1.ProjectiveImageCriterion k K where
  M := Y.M
  x := Y.x
  x_zero := Y.x_zero
  x_ne := Y.x_ne
  integral_comparison_eq := Y.adjoin_x

def model_of_projective_criterion {k K : Type} [Field k] [Field K] [Algebra k K] (Y : _root_.w_arith.V.SchemeSetting_1.ProjectiveImageCriterion k K) :
    BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.Model k K where
  M := Y.M
  x := Y.x
  x_zero := Y.x_zero
  x_ne := Y.x_ne
  adjoin_x := Y.integral_comparison_eq

theorem inverse {k K : Type} [Field k] [Field K] [Algebra k K] :
    (∀ Y : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.Model k K, model_of_projective_criterion (projective_criterion_of_model Y) = Y) ∧
      ∀ Y : _root_.w_arith.V.SchemeSetting_1.ProjectiveImageCriterion k K, projective_criterion_of_model (model_of_projective_criterion Y) = Y :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem lang_vojta_generated_iff : BombieriLangConjecture.Arithmetic.Hyperbolic.Log.LangVojtaGenerated ↔ _root_.w_arith.Hyperbolic_1.Log_1.polynomial_relation_bombieri_lang_condition :=
  ⟨fun h k K _ _ _ _ Y => h k K (model_of_projective_criterion Y), fun h k K _ _ _ _ Y => h k K (projective_criterion_of_model Y)⟩

theorem iff : BombieriLangConjecture.LangVojtaFiniteness ↔
    ((type_of% @w_arith.Hyperbolic_1.Log_1.bombieri_lang_height_condition_holds_1) ∧ (type_of% @w_arith.Hyperbolic_1.hyperbolic_finiteness)) :=
  and_congr lang_vojta_generated_iff Iff.rfl

theorem statement_proved_2 : BombieriLangConjecture.LangVojtaFiniteness :=
  iff.2 ⟨w_arith.Hyperbolic_1.Log_1.bombieri_lang_height_condition_holds_1, w_arith.Hyperbolic_1.hyperbolic_finiteness⟩

end BombieriLangConjectureProofB
