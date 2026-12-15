import Statements.BombieriLangHeights
import P.Core_M74634

namespace BombieriLangHeightsProofD

theorem definitions_eq_2 :
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.SearchProcedure = @_root_.w_arith.V.SchemeSetting_1.Sea_100 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.SearchProcedure.val = @_root_.w_arith.V.SchemeSetting_1.Sea_100.val ∧
    @BombieriLangHeights.Arithmetic.Hyperbolic.Space = @_root_.w_arith.Hyperbolic_1.Space_1 ∧
    @BombieriLangHeights.Arithmetic.SearchHeights.zerosOf = @_root_.w_arith.SearchHeights_1.zerosOf_1 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem chain_iff_projective_kobayashi_chain {N : ℕ} (S : Set (Fin N → ℂ)) (L : ℝ) (p q : Fin N → ℂ) :
    BombieriLangHeights.Arithmetic.Hyperbolic.Chain S L p q ↔ _root_.w_arith.Hyperbolic_1.ProjectiveKobayashiChain S L p q := by
  constructor
  · intro h
    induction h with
    | refl p c hc => exact .refl p c hc
    | step L p X a c h1 h2 h3 h4 _ ih => exact .step L p X a c h1 h2 h3 h4 ih
  · intro h
    induction h with
    | refl p c hc => exact .refl p c hc
    | step L p X a c h1 h2 h3 h4 _ ih => exact .step L p X a c h1 h2 h3 h4 ih

theorem hyperbolic_modulo_iff_height_exceptional {N : ℕ} (S Δ : Set (Fin N → ℂ)) :
    BombieriLangHeights.Arithmetic.Hyperbolic.HyperbolicModulo S Δ ↔ _root_.w_arith.Hyperbolic_1.height_exceptional_set_condition S Δ :=
  ⟨fun h p hp q hq hc => h p hp q hq fun ε hε => (hc ε hε).imp fun L hL => ⟨hL.1, (chain_iff_projective_kobayashi_chain S L p q).2 hL.2⟩,
    fun h p hp q hq hc => h p hp q hq fun ε hε => (hc ε hε).imp fun L hL => ⟨hL.1, (chain_iff_projective_kobayashi_chain S L p q).1 hL.2⟩⟩

theorem iff : BombieriLangHeights.ExplicitlyComputed ↔ (type_of% @w_arith.SearchHeights_1.number_field_polynomial_condition_46) := by
  constructor
  · rintro ⟨f, hf, h⟩
    exact ⟨f, hf, fun N w G H θ h1 h2 h3 h4 hm => h N w G H θ h1 h2 h3 h4 ((hyperbolic_modulo_iff_height_exceptional _ _).2 hm)⟩
  · rintro ⟨f, hf, h⟩
    exact ⟨f, hf, fun N w G H θ h1 h2 h3 h4 hm => h N w G H θ h1 h2 h3 h4 ((hyperbolic_modulo_iff_height_exceptional _ _).1 hm)⟩

theorem statement_proved_2 : BombieriLangHeights.ExplicitlyComputed :=
  iff.2 w_arith.SearchHeights_1.number_field_polynomial_condition_46

end BombieriLangHeightsProofD
