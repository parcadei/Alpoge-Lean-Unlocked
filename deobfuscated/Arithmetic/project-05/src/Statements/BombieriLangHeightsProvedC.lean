import Statements.BombieriLangHeights
import P.ModelLiftingPrinciples_M15044

namespace BombieriLangHeightsProofC

theorem definitions_eq_2 :
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Bounded = @_root_.w_arith.V.EffectiveForm_1.Bounded_1 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Exceptional = @_root_.w_arith.V.EffectiveForm_1.Exceptional_1 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize = @_root_.w_arith.V.EffectiveForm_1.Alg_102 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.QuotOfSize = @_root_.w_arith.V.EffectiveForm_1.Quo_100 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Specialises = @_root_.w_arith.V.EffectiveForm_1.Specialises_1 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.IsDivisorial = @_root_.w_arith.V.SchemeSetting_1.IsDivisorial_1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

def toPair (P : BombieriLangHeights.AbcStatement.Pair) : _root_.AbcStatement_1.Pair :=
  @_root_.AbcStatement_1.Pair.mk P.K P.field P.charZero P.M P.x P.x_zero P.x_ne P.adjoin_x P.n P.der P.r P.g P.deg P.homogeneous P.proper

def twist_by_torsion (P : _root_.AbcStatement_1.Pair) : BombieriLangHeights.AbcStatement.Pair :=
  @BombieriLangHeights.AbcStatement.Pair.mk P.K P.field P.charZero P.M P.x P.x_zero P.x_ne P.integral_comparison_eq P.n P.aev_100 P.r P.g P.deg P.homogeneous P.proper

theorem inverse : (∀ P, twist_by_torsion (toPair P) = P) ∧ ∀ P, toPair (twist_by_torsion P) = P :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem bombieri_lang_scheme_theorem (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.DivisorialModels.LangVojtaWith G ↔ _root_.w_arith.polynomial_submodule_integrality_condition.bombieri_lang_height_condition_5 G :=
  ⟨fun h g P => h g (twist_by_torsion P), fun h g P => h g (toPair P)⟩

theorem divisorial_form_iff : BombieriLangHeights.LogFormsAreDivisorial ↔ (type_of% @w_arith.polynomial_submodule_integrality_condition.height_pair_of_regular) :=
  ⟨fun h {P m k f} => h (twist_by_torsion P) m k f, fun h P m k f => @h (toPair P) m k f⟩

theorem iff : BombieriLangHeights.WithForms ↔ ((type_of% @w_arith.polynomial_submodule_integrality_condition.bombieri_lang_height_bound_ackermann) ∧
    (type_of% @w_arith.polynomial_submodule_integrality_condition.height_pair_of_regular)) :=
  and_congr (bombieri_lang_scheme_theorem _) divisorial_form_iff

theorem statement_proved_2 : BombieriLangHeights.WithForms :=
  iff.2 ⟨w_arith.polynomial_submodule_integrality_condition.bombieri_lang_height_bound_ackermann, @w_arith.polynomial_submodule_integrality_condition.height_pair_of_regular⟩

end BombieriLangHeightsProofC
