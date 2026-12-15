import Statements.BombieriLangConjecture
import P.ModelLiftingPrinciples_M15044

namespace BombieriLangConjectureProofA

theorem definitions_eq_2 :
    @BombieriLangConjecture.Arithmetic.VojtaInequality.EffectiveForm.Bounded = @_root_.w_arith.V.EffectiveForm_1.Bounded_1 ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.EffectiveForm.Exceptional = @_root_.w_arith.V.EffectiveForm_1.Exceptional_1 ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize = @_root_.w_arith.V.EffectiveForm_1.Alg_102 ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.EffectiveForm.QuotOfSize = @_root_.w_arith.V.EffectiveForm_1.Quo_100 ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.wedgeD = @_root_.w_arith.V.SchemeSetting_1.wedgeD_1 ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.PluriForm = @_root_.w_arith.V.SchemeSetting_1.PluriForm_1 ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.IsRegularOn = @_root_.w_arith.V.SchemeSetting_1.IsRegularOn_1 ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.HasTrdeg = @_root_.w_arith.V.SchemeSetting_1.HasTrdeg_1 ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.IsDivisorial = @_root_.w_arith.V.SchemeSetting_1.IsDivisorial_1 ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.IndependentRatios = @_root_.w_arith.V.SchemeSetting_1.IndependentRatios_1 ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.IsGeneralType = @_root_.w_arith.V.SchemeSetting_1.IsGeneralType_1 ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BigDivisorial = @_root_.w_arith.V.SchemeSetting_1.BigDivisorial_1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def projective_criterion_of_model {k : Type} [Field k] (V : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k) : _root_.w_arith.V.SchemeSetting_1.HomogeneousPrimeIdeal k where
  M := V.M
  ideal := V.ideal
  isPrime := V.isPrime
  homogeneous := V.homogeneous
  relevant := V.relevant

def model_of_projective_criterion {k : Type} [Field k] (V : _root_.w_arith.V.SchemeSetting_1.HomogeneousPrimeIdeal k) : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k where
  M := V.M
  ideal := V.ideal
  isPrime := V.isPrime
  homogeneous := V.homogeneous
  relevant := V.relevant

theorem inverse {k : Type} [Field k] :
    (∀ V : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k, model_of_projective_criterion (projective_criterion_of_model V) = V) ∧
      ∀ V : _root_.w_arith.V.SchemeSetting_1.HomogeneousPrimeIdeal k, projective_criterion_of_model (model_of_projective_criterion V) = V :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem bombieri_lang_iff_scheme_form : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLang ↔ _root_.w_arith.V.SchemeSetting_1.bombieri_lang_conjecture_6 :=
  ⟨fun h k _ _ V => h k (model_of_projective_criterion V), fun h k _ _ V => h k (projective_criterion_of_model V)⟩

theorem bombieri_lang_scheme_theorem (G : ℕ → ℕ) : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLangWith G ↔ _root_.w_arith.V.SchemeSetting_1.bombieri_lang_growth G :=
  ⟨fun h g k _ _ θ V => h g k θ (model_of_projective_criterion V), fun h g k _ _ θ V => h g k θ (projective_criterion_of_model V)⟩

theorem iff : BombieriLangConjecture.BombieriLangBound ↔
    ((type_of% @w_arith.polynomial_submodule_integrality_condition.scheme_bombieri_lang_conjecture) ∧ (type_of% @w_arith.polynomial_submodule_integrality_condition.bombieri_lang_growth_ackermann)) :=
  and_congr bombieri_lang_iff_scheme_form (bombieri_lang_scheme_theorem _)

theorem statement_proved_2 : BombieriLangConjecture.BombieriLangBound :=
  iff.2 ⟨w_arith.polynomial_submodule_integrality_condition.scheme_bombieri_lang_conjecture, w_arith.polynomial_submodule_integrality_condition.bombieri_lang_growth_ackermann⟩

end BombieriLangConjectureProofA
