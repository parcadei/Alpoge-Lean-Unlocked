import P.Bounded_M93876

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData

open Module Polynomial IntermediateField
open scoped NNReal Classical

set_option linter.unusedVariables false

def dedekind_height_condition_12 : Prop := valuation_family_principle fun L Ω F _ _ _ _ _ b S V =>
  ∀ f (B : Finset S.monodromy_comparison_condition), is_valid_search_procedure b V.v f → (∀ β ∈ B, V.EquivariantDomainMap f β) →
  ∃ g ∈ V.A Ω f, ∀ β ∈ B, ∀ β' ∈ B, V.ev β g = V.ev β' g → V.ReciprocalAffineCharts Ω f β β'

def dedekind_height_of_bounded_interpolation : Prop := polynomial_bound_condition_3 → dedekind_height_condition_12

def root_relation_place_condition : Prop := valuation_family_principle fun L Ω F _ _ _ _ _ b S V =>
  ∀ f (φ : F → L), is_valid_search_procedure b V.v f →
  (∀ a ∈ V.A Ω f, ∀ a' ∈ V.A Ω f, φ (a + a') = φ a + φ a' ∧ φ (a * a') = φ a * φ a') →
  (∀ (c : Ω) (l : L), b (c - algebraMap L Ω l) < 1 → φ (algebraMap Ω F c) = l) →
    ∃ β, V.EquivariantDomainMap f β ∧ ∀ a ∈ V.A Ω f, V.ev β a = φ a

def valuation_interpolation_condition : Prop := Bou_101 → valuation_extension_compatibility_4 → bounded_valuation_tower_condition → valuation_field_hypothesis → polynomial_bound_condition_3 → DifferentialMatrixModel → condition_on_valuation_extensions → root_relation_place_condition

def valuation_tuple_compatibility : Prop := valuation_family_principle fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, is_valid_search_procedure b V.v f →
  (∀ x : Place_1 Ω F, x.finrank_le_sum_local_contributions 0 f → b (x.val f) ≤ 1 → ∃ β, V.SubspaceDivisorData b f β x) ∧
  ∀ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b c) → w f ≤ 1 → (∃ i, V.v i = w) ∨
    ∃ β, V.EquivariantDomainMap f β ∧ ∀ a ∈ V.A Ω f, w (a - algebraic_relation_of_cofinite_specializations Ω (V.ev β a)) < 1

def valuation_field_extension_1 : Prop := Bou_101 → valuation_subring_condition_8 → polynomial_bound_condition_3 → root_relation_place_condition → valuation_tuple_compatibility

def reciprocal_charts_inv_sub_stability : Prop := valuation_family_principle fun L Ω F _ _ _ _ _ b S V =>
  ∀ f (l : L), is_valid_search_procedure b V.v f → is_valid_search_procedure b V.v (f - algebraic_relation_of_cofinite_specializations Ω l)⁻¹ ∧
  (∀ β, (V.EquivariantDomainMap (f - algebraic_relation_of_cofinite_specializations Ω l)⁻¹ β ↔ ¬(V.EquivariantDomainMap f β ∧ V.ev β f = l)) ∧
    (¬V.EquivariantDomainMap f β ↔ V.EquivariantDomainMap (f - algebraic_relation_of_cofinite_specializations Ω l)⁻¹ β ∧ V.ev β (f - algebraic_relation_of_cofinite_specializations Ω l)⁻¹ = 0)) ∧
  ∀ β β', V.ReciprocalAffineCharts Ω f β β' → V.ev β f ≠ l → V.ReciprocalAffineCharts Ω (f - algebraic_relation_of_cofinite_specializations Ω l)⁻¹ β β'

def valued_extension_condition_4 : Prop := Bou_101 → valuation_subring_condition_8 → valuation_field_hypothesis → polynomial_bound_condition_3 → reciprocal_charts_inv_sub_stability

def CompatibleScaleExtensions : Prop := valuation_family_principle fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, is_valid_search_procedure b V.v f → ∀ g ∈ V.A Ω f, ∃ n : ℕ, ∀ ν : L,
  is_valid_search_procedure b V.v (f ^ n + algebraic_relation_of_cofinite_specializations Ω ν * g) ∧ (∀ x : Place_1 Ω F, x.finrank_le_sum_local_contributions 0 (f ^ n + algebraic_relation_of_cofinite_specializations Ω ν * g) ↔ x.finrank_le_sum_local_contributions 0 f) ∧
    ∀ β, V.EquivariantDomainMap (f ^ n + algebraic_relation_of_cofinite_specializations Ω ν * g) β ↔ V.EquivariantDomainMap f β

def valuation_field_extension_condition_1 : Prop := Bou_101 → valuation_subring_condition_8 → valuation_field_hypothesis → polynomial_bound_condition_3 → CompatibleScaleExtensions

def is_unramified_extension_1 : Prop := valuation_family_principle fun L Ω F _ _ _ _ _ b S V =>
  ∀ f β, is_valid_search_procedure b V.v f → V.EquivariantDomainMap f β → ∀ a ∈ V.A Ω f, (∀ i, V.v i a = 1) →
  ∑ᶠ (x) (_ : V.SubspaceDivisorData b f β x), x.valuation_pow_degree_le_of_total_degree_le a = ∑ᶠ (β') (_ : V.ReciprocalAffineCharts Ω f β β'), β'.2.valuation_pow_degree_le_of_total_degree_le (V.red β'.1 a)

def integral_pair_condition : Prop := Bou_101 → valuation_field_hypothesis → polynomial_bound_condition_3 → DifferentialMatrixModel → dedekind_height_condition_12 → valuation_tuple_compatibility → CompatibleScaleExtensions → is_unramified_extension_1

def rational_shadow_condition : Prop := valuation_family_principle fun L Ω F _ _ _ _ _ b S V =>
  ∀ f β a, is_valid_search_procedure b V.v f → V.EquivariantDomainMap f β → a ≠ 0 →
  ∑ᶠ (x) (_ : V.SubspaceDivisorData b f β x), x.valuation_pow_degree_le_of_total_degree_le a = ∑ᶠ (β') (_ : V.ReciprocalAffineCharts Ω f β β'), V.height_estimate_of_quartic_duplication Ω β' a

def valued_subfield_assumption : Prop := Bou_101 → valuation_extension_compatibility_4 → bounded_valuation_tower_condition → WeightedFiberEstimate → valuation_field_hypothesis → polynomial_bound_condition_3 → is_unramified_extension_1 → rational_shadow_condition

def subfield_valuation_normalization : Prop := valuation_family_principle fun L Ω F _ _ _ _ _ b S V =>
  ∀ (W : Submodule Ω F) (U : Submodule L (∀ i, S.K i)), PeriodPairCorrespondence b (valuation_aggregate V.v) W →
  Module.Finite L U → (∀ a ∈ W, (∀ i, V.v i a ≤ 1) → (fun i => V.red i a) ∈ U) → finrank Ω W ≤ finrank L U ∧
    (finrank L U ≤ finrank Ω W → ∀ y ∈ U, ∃ a ∈ W, ∀ i, V.v i a ≤ 1 ∧ V.red i a = y i)

def valued_extension_estimate_1 : Prop := valuation_field_hypothesis → subfield_valuation_normalization

def subfield_valuation_condition_4 : Prop :=
  ∀ (L : Type) [Field L] (S : FiniteFieldFamily L) (y : ∀ i, S.K i) (B : Finset S.monodromy_comparison_condition) (π : S.monodromy_comparison_condition → S.monodromy_comparison_condition),
  (∀ i (l : L), y i ≠ algebraMap L _ l) → (∀ β ∈ B, β.2.finrank_le_sum_local_contributions 0 (y β.1) ∧ (π β).2.finrank_le_sum_local_contributions 0 (y (π β).1) ∧ π β ∉ B) →
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ U : Submodule L (∀ i, S.K i), Module.Finite L U ∧
      (∀ q, q ∈ U ↔ (∀ β : S.monodromy_comparison_condition, β.2.finrank_le_sum_local_contributions (n * min 0 (β.2.valuation_pow_degree_le_of_total_degree_le (y β.1))) (q β.1)) ∧
        ∀ β ∈ B, β.2.val (q β.1) = (π β).2.val (q (π β).1)) ∧
      (finrank L U + B.card + ∑ i, prime_matrix_condition_of_siegel_geometry L (S.K i) : ℤ) = n * ∑ i, (hol_100 L (y i)).divisor_degree_1 + S.n

def valued_extension_hypothesis_4 : Prop := Bou_101 → subfield_valuation_condition_4

def number_ring_ideal_condition_1 : Prop := valuation_family_principle fun L Ω F _ _ _ _ _ b S V =>
  ∀ f (B : Finset S.monodromy_comparison_condition) (π : S.monodromy_comparison_condition → S.monodromy_comparison_condition), is_valid_search_procedure b V.v f →
  (∀ β ∈ B, V.ReciprocalAffineCharts Ω f β (π β) ∧ π β ∉ B) → ∑ i, prime_matrix_condition_of_siegel_geometry L (S.K i) + B.card + 1 ≤ prime_matrix_condition_of_siegel_geometry Ω F + S.n ∧
    (prime_matrix_condition_of_siegel_geometry Ω F + S.n ≤ ∑ i, prime_matrix_condition_of_siegel_geometry L (S.K i) + B.card + 1 → ∀ q : ∀ i, S.K i,
      (∀ β, V.EquivariantDomainMap f β → β.2.finrank_le_sum_local_contributions 0 (q β.1)) → (∀ β ∈ B, β.2.val (q β.1) = (π β).2.val (q (π β).1)) →
        ∃ a ∈ V.A Ω f, ∀ i, V.red i a = q i)

def valued_subfield_axiom : Prop := Bou_101 → valuation_subring_condition_8 → hypothesis_on_valuation_extensions → valuation_field_hypothesis → polynomial_bound_condition_3 → valuation_extension_property → subfield_valuation_normalization → subfield_valuation_condition_4 → number_ring_ideal_condition_1

def reciprocal_chart_pair_characterization : Prop := valuation_family_principle fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, V.TranscendentalPlaceData b f →
  2 * (prime_matrix_condition_of_siegel_geometry Ω F + S.n) = 2 * ∑ i, prime_matrix_condition_of_siegel_geometry L (S.K i) + S.filtration_data_of_injective_cast.card + 2 ∧
  (∀ q : ∀ i, S.K i, (∀ β, V.EquivariantDomainMap f β → β.2.finrank_le_sum_local_contributions 0 (q β.1)) →
    (∀ β ∈ S.filtration_data_of_injective_cast, β.2.val (q β.1) = (S.adj_100 β).2.val (q (S.adj_100 β).1)) → ∃ a ∈ V.A Ω f, ∀ i, V.red i a = q i) ∧
  ∀ β β', V.EquivariantDomainMap f β → (V.ReciprocalAffineCharts Ω f β β' ↔ β' = β ∨ β' = S.adj_100 β)

def valued_extension_criterion : Prop := Bou_101 → valuation_field_hypothesis → polynomial_bound_condition_3 → number_ring_ideal_condition_1 → reciprocal_chart_pair_characterization

def valued_subfield_property_1 : Prop := valuation_family_principle fun L Ω F _ _ _ _ _ b S V =>
  ∀ f (β : S.monodromy_comparison_condition) (y : S.K β.1), V.TranscendentalPlaceData b f → V.EquivariantDomainMap f β → β.2.finrank_le_sum_local_contributions 0 y →
  ∃ s ∈ V.A Ω f, ∃ a ∈ V.A Ω f, V.ev β s = 1 ∧ (∀ i, i ≠ β.1 → i ≠ (S.adj_100 β).1 → V.v i s < 1) ∧
    V.red β.1 a = y * V.red β.1 s ∧ (β ∈ S.filtration_data_of_injective_cast → V.red (S.adj_100 β).1 a = β.2.val y • V.red (S.adj_100 β).1 s)

def valued_extension_property_3 : Prop := Bou_101 → valuation_field_hypothesis → polynomial_bound_condition_3 → reciprocal_chart_pair_characterization → valued_subfield_property_1

def exists_normalized_local_denominator : Prop := valuation_family_principle fun L Ω F _ _ _ _ _ b S V =>
  ∀ f β, V.TranscendentalPlaceData b f → V.EquivariantDomainMap f β → ∀ a ∈ V.Loc β (V.SubspaceDivisorData b f β),
  ∃ s ∈ V.A Ω f, V.ev β s = 1 ∧ s * a ∈ V.A Ω f

def subfield_valuation_criterion : Prop := Bou_101 → valuation_field_hypothesis → polynomial_bound_condition_3 → valued_subfield_property_1 → exists_normalized_local_denominator

def local_section_box_parametrization : Prop := valuation_family_principle fun L Ω F _ _ _ _ _ b S V =>
  ∀ f β, V.TranscendentalPlaceData b f → V.EquivariantDomainMap f β → V.Germ b β (V.SubspaceDivisorData b f β)

def analytic_growth_of_normal_level_subgroup : Prop := Bou_101 → valuation_field_hypothesis → polynomial_bound_condition_3 → rational_shadow_condition → reciprocal_chart_pair_characterization → valued_subfield_property_1 → exists_normalized_local_denominator → local_section_box_parametrization

def exists_nonzero_placewise_combination : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (C : Place_1 k F → Prop) (u : F)
  (n : ℕ) (r : Fin (n + 1) → F), u ≠ 0 → (∀ x, C x → x.finrank_le_sum_local_contributions 0 u ∧ ∀ j, x.finrank_le_sum_local_contributions 0 (r j)) →
  ∑ᶠ (x) (_ : C x), x.valuation_pow_degree_le_of_total_degree_le u = n → ∃ c : Fin (n + 1) → k, c ≠ 0 ∧ ∀ x, C x → x.finrank_le_sum_local_contributions 0 ((∑ j, c j • r j) / u)

def valuation_transfer_of_height_interpolation : Prop := Bou_101 → exists_nonzero_placewise_combination

def subfield_valuation_estimate : Prop := valuation_family_principle fun L Ω F _ _ _ _ _ b S V =>
  ∀ β ∈ S.filtration_data_of_injective_cast, ∀ C, V.Germ b β C → V.Germ b (S.adj_100 β) C →
  ∀ a ∈ V.Loc β C, ∀ a' ∈ V.Loc β C, β.2.valuation_pow_degree_le_of_total_degree_le (V.red β.1 a) = 1 → V.v (S.adj_100 β).1 a < 1 →
  (S.adj_100 β).2.valuation_pow_degree_le_of_total_degree_le (V.red (S.adj_100 β).1 a') = 1 → V.v β.1 a' < 1 → ∀ r ∈ V.Loc β C,
    ∃ e : Ω, b e ≤ 1 ∧ ∃ r₁ ∈ V.Loc β C, ∃ r₂ ∈ V.Loc β C, r = algebraMap Ω F e + a * r₁ + a' * r₂

def valued_extension_assertion : Prop := Bou_101 → valuation_field_hypothesis → exists_nonzero_placewise_combination → subfield_valuation_estimate

def subfield_valuation_control : Prop := valuation_family_principle fun L Ω F _ _ _ _ _ b S V =>
  ∀ β ∈ S.filtration_data_of_injective_cast, ∀ C t, V.Germ b β C → V.Germ b (S.adj_100 β) C →
  V.WronskianValuationBounds β (S.adj_100 β) C t → ∃ s : ℝ≥0, 0 < s ∧ ∀ a ∈ V.Loc β C, β.2.valuation_pow_degree_le_of_total_degree_le (V.red β.1 a) = 1 → s ≤ V.v (S.adj_100 β).1 a

def valued_extension_hypothesis_1 : Prop := Bou_101 → valuation_field_hypothesis → subfield_valuation_control

def subfield_valuation_lifting : Prop := valuation_family_principle fun L Ω F _ _ _ _ _ b S V =>
  ∀ β ∈ S.filtration_data_of_injective_cast, ∀ C t, V.Germ b β C → V.Germ b (S.adj_100 β) C →
  V.WronskianValuationBounds β (S.adj_100 β) C t → ∃ x ∈ V.Loc β C, ∃ y ∈ V.Loc β C, β.2.valuation_pow_degree_le_of_total_degree_le (V.red β.1 x) = 1 ∧
    (S.adj_100 β).2.valuation_pow_degree_le_of_total_degree_le (V.red (S.adj_100 β).1 y) = 1 ∧ ∃ c, c ≠ 0 ∧ b c < 1 ∧ x * y = algebraMap Ω F c

def valued_extension_premise : Prop := Bou_101 → valuation_field_hypothesis → subfield_valuation_estimate → subfield_valuation_control → subfield_valuation_lifting

def subfield_valuation_existence : Prop := valuation_family_principle fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, V.TranscendentalPlaceData b f → ∃ l : L, V.TranscendentalPlaceData b (f - algebraic_relation_of_cofinite_specializations Ω l)⁻¹

def valued_extension_statement : Prop := reciprocal_charts_inv_sub_stability → subfield_valuation_existence

def subfield_valuation_separation : Prop := valuation_family_principle fun L Ω F _ _ _ _ _ b S V =>
  ∀ f (w : Valuation F ℝ≥0), V.TranscendentalPlaceData b f → (∀ c, w (algebraMap Ω F c) = b c) →
  w f ≤ 1 → ∃ β, V.EquivariantDomainMap f β ∧ (w f < 1 → V.ev β f = 0) ∧ ∀ a ∈ V.Loc β (V.SubspaceDivisorData b f β), w a ≤ 1

def valued_extension_assumption : Prop := valuation_subring_condition_8 → polynomial_bound_condition_3 → valuation_tuple_compatibility → exists_normalized_local_denominator → subfield_valuation_separation

def SeparatingFormFamily : Prop := valuation_family_principle fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, V.TranscendentalPlaceData b f → ∃ sp : Place_1 Ω F → S.monodromy_comparison_condition,
  (∀ β, V.Germ b β fun x => sp x = β ∨ sp x = S.adj_100 β) ∧
  (∀ β ∈ S.filtration_data_of_injective_cast, ∀ x, sp x = β ∨ sp x = S.adj_100 β ↔ V.SubspaceDivisorData b f β x) ∧
  ∀ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b c) →
    ∃ β, ∀ a ∈ V.Loc β fun x => sp x = β ∨ sp x = S.adj_100 β, w a ≤ 1

def separated_basis_arithmetic_scheme_condition : Prop := Bou_101 → polynomial_bound_condition_3 → valuation_tuple_compatibility → reciprocal_charts_inv_sub_stability → reciprocal_chart_pair_characterization → local_section_box_parametrization → subfield_valuation_existence → subfield_valuation_separation → SeparatingFormFamily

def invariant_set_valuation_extension_condition : Prop := valuation_family_principle fun L Ω F _ _ _ _ _ b S V =>
  ∀ f (X : Frame Ω F), V.TranscendentalPlaceData b f →
  (∀ β ∈ S.filtration_data_of_injective_cast, ∃ t, V.WronskianValuationBounds β (S.adj_100 β) (V.SubspaceDivisorData b f β) t) → ∃ sp par, IntegralProjectiveFamily X b ⟨V, sp, par⟩

def valued_extension_requirement : Prop := Bou_101 → valuation_subring_condition_8 → residue_derivation_compatible → valuation_field_hypothesis → extension_valuation_invariance → reciprocal_chart_pair_characterization → subfield_valuation_lifting → SeparatingFormFamily → invariant_set_valuation_extension_condition

def subfield_valuation_bound_3 : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (b : Valuation Ω ℝ≥0), AlgebraicallyClosedValuedExtension L b →
  ∀ B : Finset Ω, ∃ p, SeparatedValuationCenters b B p

def valued_extension_postulate : Prop := subfield_valuation_bound_3

def subfield_valuation_compatibility_1 : Prop := universal_valuation_condition fun L Ω F _ _ _ _ _ b =>
  ∀ (x : F) (B : Finset Ω) (p : Ω × Ω → Ω) (w : Valuation F ℝ≥0), SeparatedValuationCenters b B p → ∀ π₀ ∈ B.offDiag,
  IntegralValuationPresentation b w (scaled_ball_mean_le_integral x π₀.1 π₀.2) → (∀ π ∈ B.offDiag, w (pair_transform x p π) ≤ 1) ∧ IntegralValuationPresentation b w (∑ π ∈ B.offDiag, pair_transform x p π)

def valued_extension_claim : Prop := valuation_extension_compatibility_4 → valuation_subring_condition_8 → bounded_valuation_tower_condition → subfield_valuation_compatibility_1

def subfield_valuation_restriction : Prop := universal_valuation_condition fun L Ω F _ _ _ _ _ b =>
  ∀ (x : F) (B : Finset Ω) (p : Ω × Ω → Ω) (w : Valuation F ℝ≥0), SeparatedValuationCenters b B p →
  (∀ c, x ≠ algebraMap Ω F c) → IntegralValuationPresentation b w (∑ π ∈ B.offDiag, pair_transform x p π) →
    ∃ π ∈ B.offDiag, IntegralValuationPresentation b w (scaled_ball_mean_le_integral x π.1 π.2)

def valued_extension_conjecture : Prop := valuation_subring_condition_8 → subfield_valuation_restriction

def subfield_valuation_comparison : Prop := universal_valuation_condition fun L Ω F _ _ _ _ _ b =>
  ∀ [IsCurveFunctionField Ω F] (x : F) (B : Finset Ω) (p : Ω × Ω → Ω) (y : Place_1 Ω F), SeparatedValuationCenters b B p →
  (∀ c, x ≠ algebraMap Ω F c) → (y.finrank_le_sum_local_contributions 0 (∑ π ∈ B.offDiag, pair_transform x p π) → ∀ π ∈ B.offDiag, y.finrank_le_sum_local_contributions 0 (pair_transform x p π)) ∧
    ((y.finrank_le_sum_local_contributions 0 x → y.val x ∈ B) → y.finrank_le_sum_local_contributions 0 (∑ π ∈ B.offDiag, pair_transform x p π) ∧ b (y.val (∑ π ∈ B.offDiag, pair_transform x p π)) ≤ 1)

def valued_germ_condition : Prop := Bou_101 → subfield_valuation_comparison

def subfield_valuation_extension : Prop := valuation_family_principle fun L Ω F _ _ _ _ _ b S V =>
  ∀ (x : F) (B : Finset Ω) (p : Ω × Ω → Ω) (β : S.monodromy_comparison_condition), SeparatedValuationCenters b B p → ∀ π₀ ∈ B.offDiag,
  V.z β.1 = scaled_ball_mean_le_integral x π₀.1 π₀.2 → ¬β.2.finrank_le_sum_local_contributions 0 (S.X β.1).x → ∀ π ∈ B.offDiag, V.EquivariantDomainMap (pair_transform x p π) β

def valuation_restriction_condition_33 : Prop := Bou_101 → valuation_field_hypothesis → subfield_valuation_extension

def subfield_valuation_descent : Prop := universal_valuation_condition fun L Ω F _ _ _ _ _ b =>
  ∀ [IsCurveFunctionField Ω F] (X : Frame Ω F) (B : Finset Ω), B.offDiag.Nonempty →
  (∀ y : Place_1 Ω F, y.finrank_le_sum_local_contributions 0 X.x → X.K y ≠ 0 → y.val X.x ∈ B) →
    ∃ (S : FiniteFieldFamily L) (V : ResidueValuationFamily F S) (f : F), CompatibleValuationReductions b V ∧ V.FramePoleData b X B f ∧
      ∀ w, (∃ i, V.v i = w) ↔ ∃ π ∈ B.offDiag, IntegralValuationPresentation b w (scaled_ball_mean_le_integral X.x π.1 π.2)

def valued_extension_auxiliary_condition : Prop := Bou_101 → valuation_subring_condition_8 → bounded_valuation_tower_condition → exists_finite_injective_valuation_family → GradedCoefficientSystem → valuation_field_hypothesis → subfield_valuation_bound_3 →
  subfield_valuation_compatibility_1 → subfield_valuation_restriction → subfield_valuation_comparison → subfield_valuation_extension → subfield_valuation_descent

def HeightTransfer_1 : Prop := valuation_family_principle fun L Ω F _ _ _ _ _ b S V =>
  ∀ (X : Frame Ω F) B f, V.FramePoleData b X B f → ∀ π ∈ B.offDiag, ∀ β,
  (∀ β', V.ReciprocalAffineCharts Ω f β β' → (V.padic_matrix_polynomial_condition β (scaled_ball_mean_le_integral X.x π.1 π.2)⁻¹ → V.padic_matrix_polynomial_condition β' (scaled_ball_mean_le_integral X.x π.1 π.2)⁻¹) ∧
    ∀ e, b (e - π.1) ≤ b (π.2 - π.1) → V.padic_matrix_polynomial_condition β (scaled_ball_mean_le_integral X.x e (e + π.2 - π.1)) → V.padic_matrix_polynomial_condition β' (scaled_ball_mean_le_integral X.x e (e + π.2 - π.1))) ∧
  ∀ y e, V.SubspaceDivisorData b f β y → y.finrank_le_sum_local_contributions 0 X.x → y.val X.x = e → e ∈ B → b (e - π.1) ≤ b (π.2 - π.1) →
    V.padic_matrix_polynomial_condition β (scaled_ball_mean_le_integral X.x e (e + π.2 - π.1))

def index_block_hypothesis : Prop := Bou_101 → valuation_field_hypothesis → polynomial_bound_condition_3 → HeightTransfer_1

def subfield_valuation_uniqueness : Prop := valuation_family_principle fun L Ω F _ _ _ _ _ b S V =>
  ∀ (X : Frame Ω F) B f β, V.FramePoleData b X B f → V.EquivariantDomainMap f β → ∃ a : Ω,
  (∀ β', V.ReciprocalAffineCharts Ω f β β' → V.height_estimate_of_quartic_duplication Ω β' (X.x - algebraMap Ω F a) ≠ 0) ∧
    ∀ y, V.SubspaceDivisorData b f β y → y.finrank_le_sum_local_contributions 0 X.x → y.val X.x ∈ B → y.val X.x = a

def valuation_reduction_condition : Prop := Bou_101 → valuation_subring_condition_8 → valuation_field_hypothesis → polynomial_bound_condition_3 → HeightTransfer_1 → subfield_valuation_uniqueness

def valuation_extension_compatibility_1 : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (X : Frame k F) (P : Place_1 k F),
  (∀ c : k, X.x ≠ algebraMap k F c) ∧ (P.finrank_le_sum_local_contributions 0 X.x → 0 ≤ X.K P) ∧ ∀ u c : k, u ≠ 0 →
    P.valuation_pow_degree_le_of_total_degree_le (u • X.x + algebraMap k F c) ≠ 0 → X.K P = P.valuation_pow_degree_le_of_total_degree_le (u • X.x + algebraMap k F c) - 1

def valuation_extension_condition_8 : Prop := Bou_101 → valuation_extension_compatibility_1

def subfield_valuation_density : Prop := valuation_family_principle fun L Ω F _ _ _ _ _ b S V =>
  ∀ (X : Frame Ω F) B f β (a : Ω), V.FramePoleData b X B f → V.EquivariantDomainMap f β →
  (∀ β', V.ReciprocalAffineCharts Ω f β β' → V.height_estimate_of_quartic_duplication Ω β' (X.x - algebraMap Ω F a) ≠ 0) →
  (∀ y, V.SubspaceDivisorData b f β y → y.finrank_le_sum_local_contributions 0 X.x → y.val X.x ∈ B → y.val X.x = a) →
    (∀ β', V.ReciprocalAffineCharts Ω f β β' → S.analytic_growth_bound_of_local_estimates β' = V.height_estimate_of_quartic_duplication Ω β' (X.x - algebraMap Ω F a) - 1) ∧
    V.up b X f β - V.exists_prime_le_of_derivative_det_not_mem Ω f β =
      V.o097893 Ω f β - {y | V.SubspaceDivisorData b f β y ∧ y.valuation_pow_degree_le_of_total_degree_le (X.x - algebraMap Ω F a) ≠ 0}.ncard

def valued_extension_main_condition : Prop := Bou_101 → valuation_field_hypothesis → polynomial_bound_condition_3 → rational_shadow_condition → valuation_extension_compatibility_1 → subfield_valuation_density

def local_conductor_szpiro_inequality : Prop := valuation_family_principle fun L Ω F _ _ _ _ _ b S V =>
  ∀ (X : Frame Ω F) B f β, V.FramePoleData b X B f → V.EquivariantDomainMap f β →
  V.up b X f β - V.exists_prime_le_of_derivative_det_not_mem Ω f β ≤ 2 * ((V.o097893 Ω f β : ℤ) - 1) ∧
    (2 * ((V.o097893 Ω f β : ℤ) - 1) ≤ V.up b X f β - V.exists_prime_le_of_derivative_det_not_mem Ω f β → V.SublatticeShiftAndTailConditions b X f β)

def szpiro_conjecture_condition : Prop := Bou_101 → valuation_field_hypothesis → polynomial_bound_condition_3 → rational_shadow_condition → subfield_valuation_uniqueness → valuation_extension_compatibility_1 → subfield_valuation_density → local_conductor_szpiro_inequality

def frame_genus_sum_condition : Prop := valuation_family_principle fun L Ω F _ _ _ _ _ b S V =>
  ∀ (X : Frame Ω F) B f β₀, V.FramePoleData b X B f → V.EquivariantDomainMap f β₀ →
  ∃ R : Finset S.monodromy_comparison_condition, β₀ ∈ R ∧ V.quadruple_pair_condition Ω f R ∧ ∑ β ∈ R, V.up b X f β = 2 * (prime_matrix_condition_of_siegel_geometry Ω F : ℤ) - 2 ∧
    ∑ β ∈ R, V.exists_prime_le_of_derivative_det_not_mem Ω f β ≤ ∑ i, (2 * (prime_matrix_condition_of_siegel_geometry L (S.K i) : ℤ) - 2)

def valued_extension_local_condition : Prop := Bou_101 → polynomial_bound_condition_3 → valuation_tuple_compatibility → valuation_extension_compatibility_1 → frame_genus_sum_condition

def subfield_valuation_invariance : Prop := valuation_family_principle fun L Ω F _ _ _ _ _ b S V =>
  ∀ f (R : Finset S.monodromy_comparison_condition), is_valid_search_procedure b V.v f → V.quadruple_pair_condition Ω f R →
  ∑ i, (prime_matrix_condition_of_siegel_geometry L (S.K i) : ℤ) + ∑ β ∈ R, ((V.o097893 Ω f β : ℤ) - 1) + 1 ≤ prime_matrix_condition_of_siegel_geometry Ω F + S.n

def valued_extension_global_condition : Prop := polynomial_bound_condition_3 → number_ring_ideal_condition_1 → subfield_valuation_invariance

def subfield_valuation_approximation : Prop := valuation_family_principle fun L Ω F _ _ _ _ _ b S V =>
  ∀ (X : Frame Ω F) B f, V.FramePoleData b X B f → (∀ β, V.EquivariantDomainMap f β → V.SublatticeShiftAndTailConditions b X f β) ∧
  ∃ R : Finset S.monodromy_comparison_condition, V.quadruple_pair_condition Ω f R ∧
    (prime_matrix_condition_of_siegel_geometry Ω F + S.n : ℤ) ≤ ∑ i, (prime_matrix_condition_of_siegel_geometry L (S.K i) : ℤ) + ∑ β ∈ R, ((V.o097893 Ω f β : ℤ) - 1) + 1

def valued_extension_comparison_condition : Prop := polynomial_bound_condition_3 → local_conductor_szpiro_inequality → frame_genus_sum_condition → subfield_valuation_invariance → subfield_valuation_approximation

def subfield_valuation_finiteness : Prop := valuation_family_principle fun L Ω F _ _ _ _ _ b S V =>
  ∀ (X : Frame Ω F) B f, V.FramePoleData b X B f →
  ∃ (S' : FiniteFieldFamily L) (V' : ResidueValuationFamily F S'), CompatibleValuationReductions b V' ∧ V'.TranscendentalPlaceData b f ∧ Set.range V'.v = Set.range V.v ∧
    ∀ β ∈ S'.filtration_data_of_injective_cast, ∃ a : Ω, V'.WronskianValuationBounds β (S'.adj_100 β) (V'.SubspaceDivisorData b f β) (X.x - algebraMap Ω F a)

def valuation_family_condition_2 : Prop := polynomial_bound_condition_3 → subfield_valuation_approximation → subfield_valuation_finiteness

def valued_subfield_law : Prop := universal_valuation_condition fun L Ω F _ _ _ _ _ b =>
  ∀ [IsCurveFunctionField Ω F] (X : Frame Ω F) (B : Finset Ω), B.offDiag.Nonempty →
  (∀ y : Place_1 Ω F, y.finrank_le_sum_local_contributions 0 X.x → X.K y ≠ 0 → y.val X.x ∈ B) → ∃ (S : FiniteFieldFamily L) (M : AnalyticLocalSection Ω F S), IntegralProjectiveFamily X b M ∧
    (∀ w, (∃ i, M.v i = w) ↔ ∃ π ∈ B.offDiag, IntegralValuationPresentation b w (scaled_ball_mean_le_integral X.x π.1 π.2)) ∧
    ∀ β ∈ S.filtration_data_of_injective_cast, ∃ a : Ω, M.v β.1 (X.x - algebraMap Ω F a) ≠ M.v (S.adj_100 β).1 (X.x - algebraMap Ω F a)

def polynomial_valuation_condition_54 : Prop := invariant_set_valuation_extension_condition → subfield_valuation_descent → subfield_valuation_finiteness → valued_subfield_law

def valued_subfield_hypothesis : Prop := universal_valuation_condition fun L Ω F _ _ _ _ _ b =>
  ∀ [IsCurveFunctionField Ω F] (X : Frame Ω F) (S : FiniteFieldFamily L) (M : AnalyticLocalSection Ω F S), IntegralProjectiveFamily X b M → S.LocalSiegelChart

def valued_extension_reduction_condition : Prop := Bou_101 → valuation_field_hypothesis → valued_subfield_hypothesis

def exists_invariant_finset_of_place_values : Prop := field_tower_predicate fun L Ω F _ _ _ _ _ t =>
  ∀ C : witt_homogeneous_certificate L F t, ∃ B : Finset Ω, B.offDiag.Nonempty ∧
  (∀ y : Place_1 Ω F, y.finrank_le_sum_local_contributions 0 C.X.x → C.X.K y ≠ 0 → y.val C.X.x ∈ B) ∧ ∀ γ : Ω ≃ₐ[C.N.1] Ω, ∀ a ∈ B, γ a ∈ B

def valued_extension_compatibility_condition : Prop := Bou_101 → valuation_extension_compatibility_1 → exists_invariant_finset_of_place_values

def indexed_configuration : Prop := field_tower_predicate fun L Ω F _ _ _ _ _ t =>
  ∀ (C : witt_homogeneous_certificate L F t) (b : AbsoluteValueExtensionPoint L t) (B : Finset Ω) (S : FiniteFieldFamily L) (M : AnalyticLocalSection Ω F S),
  (∀ γ : Ω ≃ₐ[C.N.1] Ω, ∀ a ∈ B, γ a ∈ B) →
  (∀ w, (∃ i, M.v i = w) ↔ ∃ π ∈ B.offDiag, IntegralValuationPresentation b.1 w (scaled_ball_mean_le_integral C.X.x π.1 π.2)) → C.weighted_witt_matrix_condition b M

def indexed_configuration_of_discriminant_error : Prop := indexed_configuration

def uniform_integral_presentation_iff_off_diag : Prop := field_tower_predicate fun L Ω F _ _ _ _ _ t =>
  ∀ (x : F) (B : Finset Ω),
  uniform_extension_property fun b : AbsoluteValueExtensionPoint L t => ∀ π ∈ B.offDiag, ∀ w, IntegralValuationPresentation b.1 w (scaled_ball_mean_le_integral x π.1 π.2) ↔ IntegralValuationPresentation b.1 w x

def valued_intermediate_field_condition_2 : Prop := ValuationNormMeanHypotheses → valuation_subring_condition_8 → intermediate_valuation_bound_2 → uniform_integral_presentation_iff_off_diag

def valued_subfield_criterion : Prop := field_tower_predicate fun L Ω F _ _ _ _ _ t =>
  ∀ x a : F, (∀ c, x ≠ algebraMap Ω F c) →
  uniform_extension_property fun b : AbsoluteValueExtensionPoint L t => ∀ w, IntegralValuationPresentation b.1 w x → w a ≤ 1

def valued_extension_existence_condition : Prop := Bou_101 → ValuationNormMeanHypotheses → valuation_extension_compatibility_4 → bounded_valuation_tower_condition → intermediate_valuation_bound_2 → valued_subfield_criterion

def frame_stabilizer_fixes_subfield : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t → ∀ N N' : IterateUpperBound L t,
  uniform_extension_property fun b : AbsoluteValueExtensionPoint L t => ∀ γ : Ω ≃ₐ[N.1] Ω, b.TranslatedFrame γ b → ∀ a ∈ N'.1, γ a = a

def valued_extension_finiteness_condition : Prop := ValuationNormMeanHypotheses → intermediate_valuation_bound_2 → frame_stabilizer_fixes_subfield

def frame_stabilizer_difference_valuation_lt_one : Prop := field_tower_predicate fun L Ω F _ _ _ _ _ t =>
  ∀ C : witt_homogeneous_certificate L F t, uniform_extension_property fun b : AbsoluteValueExtensionPoint L t => ∀ γ : Ω ≃ₐ[C.N.1] Ω, b.TranslatedFrame γ b →
  ∀ f, (∀ w, IntegralValuationPresentation b.1 w C.X.x → w f ≤ 1) → ∀ w, IntegralValuationPresentation b.1 w C.X.x → w (C.ρ γ f - f) < 1

def valued_extension_bound_condition : Prop := Bou_101 → ValuationNormMeanHypotheses → valuation_extension_compatibility_4 → bounded_valuation_tower_condition → exists_finite_injective_valuation_family → valuation_lift_condition_1 → intermediate_valuation_bound_2 →
  valuation_extension_compatibility_1 → valued_subfield_criterion → frame_stabilizer_fixes_subfield → frame_stabilizer_difference_valuation_lt_one

def valuation_field_condition_1 : Prop := field_tower_predicate fun L Ω F _ _ _ _ _ t =>
  ∀ C : witt_homogeneous_certificate L F t, uniform_extension_property C.Num_100 ∧
  uniform_extension_property fun b : AbsoluteValueExtensionPoint L t => ∃ (S : FiniteFieldFamily L) (M : AnalyticLocalSection Ω F S), IntegralProjectiveFamily C.X b.1 M ∧ ∀ i, IntegralValuationPresentation b.1 (M.v i) C.X.x

def valued_extension_regularity_condition : Prop := ValuationNormMeanHypotheses → intermediate_valuation_bound_2 → valued_subfield_law → valued_subfield_hypothesis → exists_invariant_finset_of_place_values → uniform_integral_presentation_iff_off_diag → frame_stabilizer_difference_valuation_lt_one →
  valuation_field_condition_1

end w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData
