import Statements.BombieriLangHeights
import P.ExistsSubringSpecialization_M28944
import P.EncardBoundedPolynomialPairsLe_M71396

namespace BombieriLangHeightsProofA

theorem definitions_eq_2 :
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Bounded = @_root_.w_arith.V.EffectiveForm_1.Bounded_1 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Exceptional = @_root_.w_arith.V.EffectiveForm_1.Exceptional_1 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize = @_root_.w_arith.V.EffectiveForm_1.Alg_102 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Specialises = @_root_.w_arith.V.EffectiveForm_1.Specialises_1 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.wedgeD = @_root_.w_arith.V.SchemeSetting_1.wedgeD_1 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.PluriForm = @_root_.w_arith.V.SchemeSetting_1.PluriForm_1 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.IsRegularOn = @_root_.w_arith.V.SchemeSetting_1.IsRegularOn_1 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.HasTrdeg = @_root_.w_arith.V.SchemeSetting_1.HasTrdeg_1 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.IsDivisorial = @_root_.w_arith.V.SchemeSetting_1.IsDivisorial_1 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.IndependentRatios = @_root_.w_arith.V.SchemeSetting_1.IndependentRatios_1 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.IsGeneralType = @_root_.w_arith.V.SchemeSetting_1.IsGeneralType_1 ∧
    @BombieriLangHeights.Arithmetic.HeightTransfer.count = @_root_.w_arith.HeightTransfer_1.count_1 ∧
    @BombieriLangHeights.Arithmetic.HeightTransfer.Data = @_root_.w_arith.HeightTransfer_1.Data_1 ∧
    @BombieriLangHeights.Arithmetic.Hyperbolic.Space = @_root_.w_arith.Hyperbolic_1.Space_1 ∧
    @BombieriLangHeights.Arithmetic.Hyperbolic.NoEntireCurve = @_root_.w_arith.Hyperbolic_1.NoEntireCurve_1 ∧
    @BombieriLangHeights.Arithmetic.Hyperbolic.Log.OffBoundary = @_root_.w_arith.Hyperbolic_1.Log_1.OffBoundary_1 ∧
    @BombieriLangHeights.Arithmetic.Hyperbolic.Log.IsLogOn = @_root_.w_arith.Hyperbolic_1.Log_1.IsLogOn_1 ∧
    @BombieriLangHeights.Arithmetic.Hyperbolic.Log.IsLogGeneralType = @_root_.w_arith.Hyperbolic_1.Log_1.IsLogGeneralType_1 ∧
    @BombieriLangHeights.Arithmetic.Brody.value = @_root_.w_arith.Brody_1.value_1 ∧
    @BombieriLangHeights.Arithmetic.Brody.IsForm = @_root_.w_arith.Brody_1.IsForm_1 ∧
    @BombieriLangHeights.Arithmetic.Brody.cone = @_root_.w_arith.Brody_1.con_100 ∧
    @BombieriLangHeights.Arithmetic.Brody.boundary = @_root_.w_arith.Brody_1.boundary_1 ∧
    @BombieriLangHeights.Arithmetic.ProjectiveHeights.zerosAt = @_root_.w_arith.ProjectiveHeights_1.zerosAt_1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def site_to_residue_model {M : ℕ} (X : BombieriLangHeights.Arithmetic.HeightTransfer.Site M) : _root_.w_arith.HeightTransfer_1.EquivariantResidueModel M :=
  @_root_.w_arith.HeightTransfer_1.EquivariantResidueModel.mk M X.K X.field X.charZero X.n X.x X.T X.D X.one X.top X.basis X.dual

def residue_model_to_site {M : ℕ} (X : _root_.w_arith.HeightTransfer_1.EquivariantResidueModel M) : BombieriLangHeights.Arithmetic.HeightTransfer.Site M :=
  @BombieriLangHeights.Arithmetic.HeightTransfer.Site.mk M X.K X.field X.charZero X.n X.x X.T X.D X.one X.top X.basis X.dual

theorem inverse {M : ℕ} : (∀ X : BombieriLangHeights.Arithmetic.HeightTransfer.Site M, residue_model_to_site (site_to_residue_model X) = X) ∧
    ∀ X : _root_.w_arith.HeightTransfer_1.EquivariantResidueModel M, site_to_residue_model (residue_model_to_site X) = X :=
  ⟨fun _ => rfl, fun _ => rfl⟩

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

theorem projective_level_with_iff (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.ProjectiveHeights.LevelWith G ↔ _root_.w_arith.ProjectiveHeights_1.height_alternative_with_auxiliary_family G :=
  ⟨fun h g M r m B e X => h g M r m B e (residue_model_to_site X),
    fun h g M r m B e X => h g M r m B e (site_to_residue_model X)⟩

theorem general_over_iff_field_condition (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.ProjectiveHeights.GeneralWith G ↔ _root_.w_arith.ProjectiveHeights_1.height_transfer_condition_1 G :=
  ⟨fun h g M X => h g M (residue_model_to_site X),
    fun h g M X => h g M (site_to_residue_model X)⟩

theorem projective_special_with_iff (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.ProjectiveHeights.SpecialWith G ↔ _root_.w_arith.ProjectiveHeights_1.height_bound_or_residue_model G :=
  ⟨fun h g M hM F _ _ y hy => (h g M hM F y hy).elim Or.inl fun hX => hX.elim fun X hX => Or.inr ⟨site_to_residue_model X, hX⟩,
    fun h g M hM F _ _ y hy => (h g M hM F y hy).elim Or.inl fun hX => hX.elim fun X hX => Or.inr ⟨residue_model_to_site X, hX⟩⟩

theorem projective_hyperbolic_with_iff (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.ProjectiveHeights.HyperbolicWith G ↔ _root_.w_arith.ProjectiveHeights_1.boundary_discriminant_height_bound G :=
  ⟨fun h g M E hM hE F _ _ σ θ hθ y hy exists_linear_derivation_matrix => h g M E hM hE F σ θ hθ y hy (exists_linear_derivation_matrix.elim (fun x => Or.inl x)
      fun ⟨s, a, f, h1, h2, h3⟩ => Or.inr ⟨s, a, f, h1, h2, (hyperbolic_modulo_iff_height_exceptional _ _).2 h3⟩),
    fun h g M E hM hE F _ _ σ θ hθ y hy exists_linear_derivation_matrix => h g M E hM hE F σ θ hθ y hy (exists_linear_derivation_matrix.elim (fun x => Or.inl x)
      fun ⟨s, a, f, h1, h2, h3⟩ => Or.inr ⟨s, a, f, h1, h2, (hyperbolic_modulo_iff_height_exceptional _ _).1 h3⟩)⟩

theorem logarithmic_general_with_iff (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.LogarithmicHeights.GeneralWith G ↔ _root_.w_arith.ValuedPolynomialExtensions.height_transfer_condition_1 G :=
  ⟨fun h g M r e B X => h g M r e B (residue_model_to_site X),
    fun h g M r e B X => h g M r e B (site_to_residue_model X)⟩

theorem logarithmic_special_with_iff (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.LogarithmicHeights.SpecialWith G ↔ _root_.w_arith.ValuedPolynomialExtensions.height_bound_or_residue_model G :=
  ⟨fun h g M r e B hD F _ _ y hy hB => (h g M r e B hD F y hy hB).elim (fun x => Or.inl x)
      fun hX => hX.elim fun X hX => Or.inr ⟨site_to_residue_model X, hX⟩,
    fun h g M r e B hD F _ _ y hy hB => (h g M r e B hD F y hy hB).elim (fun x => Or.inl x)
      fun hX => hX.elim fun X hX => Or.inr ⟨residue_model_to_site X, hX⟩⟩

theorem logarithmic_hyperbolic_with_iff (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.LogarithmicHeights.HyperbolicWith G ↔ _root_.w_arith.ValuedPolynomialExtensions.boundary_discriminant_height_bound G :=
  ⟨fun h g M r s e a' t E a B f h1 h2 h3 h4 F _ _ σ θ hθ hm =>
      h g M r s e a' t E a B f h1 h2 h3 h4 F σ θ hθ ((hyperbolic_modulo_iff_height_exceptional _ _).2 hm),
    fun h g M r s e a' t E a B f h1 h2 h3 h4 F _ _ σ θ hθ hm =>
      h g M r s e a' t E a B f h1 h2 h3 h4 F σ θ hθ ((hyperbolic_modulo_iff_height_exceptional _ _).1 hm)⟩

theorem iff : BombieriLangHeights.FromEquations ↔
    ((type_of% @w_arith.ProjectiveHeights_1.hom_congruence_of_trace_nondegenerate) ∧
      (type_of% @w_arith.ProjectiveHeights_1.projective_valuation_criterion) ∧
      (type_of% @w_arith.ProjectiveHeights_1.exi_118) ∧
      (type_of% @w_arith.ProjectiveHeights_1.hyperbolic_of_observable_filtration) ∧
      (type_of% @w_arith.ValuedPolynomialExtensions.projective_valuation_criterion) ∧
      (type_of% @w_arith.ValuedPolynomialExtensions.exi_118) ∧
      (type_of% @w_arith.ValuedPolynomialExtensions.hyperbolic_of_observable_filtration)) :=
  and_congr (projective_level_with_iff _) (and_congr (general_over_iff_field_condition _) (and_congr (projective_special_with_iff _) (and_congr (projective_hyperbolic_with_iff _)
    (and_congr (logarithmic_general_with_iff _) (and_congr (logarithmic_special_with_iff _) (logarithmic_hyperbolic_with_iff _))))))

theorem statement_proved_2 : BombieriLangHeights.FromEquations :=
  iff.2 ⟨w_arith.ProjectiveHeights_1.hom_congruence_of_trace_nondegenerate, w_arith.ProjectiveHeights_1.projective_valuation_criterion, w_arith.ProjectiveHeights_1.exi_118, w_arith.ProjectiveHeights_1.hyperbolic_of_observable_filtration, w_arith.ValuedPolynomialExtensions.projective_valuation_criterion, w_arith.ValuedPolynomialExtensions.exi_118, w_arith.ValuedPolynomialExtensions.hyperbolic_of_observable_filtration⟩

end BombieriLangHeightsProofA
