import P.IsTermBinaryApply_M90886
import P.FourTermEquationCondition_M72668

noncomputable section
namespace w_arith.distance_configuration_condition
open Classical w_arith.PolyValuations w_arith.BaseValGeom w_arith.LevelSeven_1

def field_tower_condition_for_lifted_quadruple : Prop := ∀ (L : Type) [Field L] [Algebra ℂ L] (u : Fin 4 → L), IsCurveFunctionField ℂ L → prime_matrix_condition_of_siegel_geometry ℂ L ≤ 1 →
  ∑ i, u i = 0 → (∀ i, u i ≠ 0) → (∀ i j, i ≠ j → u i + u j ≠ 0) → (∃ i j, Transcendental ℂ (u i / u j)) →
  four_integer_conditions ℂ u (fun _ e => e = 0 ∨ 7 ≤ e) → ValueGroupArithmetic.field_tower_principle_1 fun i => algebraMap L (AlgebraicClosure L) (u i)

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (u : Fin 4 → F) (S : DirectionalValuationData 2 K F D)
def directional_valuation_condition_1 (q : F → F) (T : Set F) (d : S.Dir) (v : Valuation F Γ) : Prop := Place_1 K v ∧ (∃ t, sum_109 (v t) = 1) ∧
  (∀ g, D g ≠ 0 → (0 ≤ sum_109 (v g) → 0 ≤ sum_109 (v (D g))) ∧ -1 ≤ sum_109 (v (D g)) - sum_109 (v g)) ∧
  (∀ g, v (S.δ d g) ≤ v g ∧ v (q g) ≤ v g ^ 2) ∧ ∀ g ∈ T, sum_109 (S.w d g) = sum_109 (v g) ∧ (S.w d g ≤ 1 → v g ≤ 1)
def BlockNormalForm {B : Set F} {T : (F → F) → (F → F) → Set F} (C : RootedValuationFamily D B T) : Prop :=
  (∃ l : K → K, ∀ x d c, (C.S x).δ d (algebraMap K F c) = algebraMap K F (l c)) ∧
  ∀ v, Place_1 K v → (∃ g ∈ B, sum_109 (v g) ≠ 0) → ∃ x d v', (∀ g, v g ≤ 1 ↔ v' g ≤ 1) ∧
    directional_valuation_condition_1 (C.S x) (C.q x d) (T ((C.S x).δ d) (C.q x d)) d v'
variable (D) in
def intermediate_field_valuation_extension_1 : Prop := ∀ (B : Set F) (T : (F → F) → (F → F) → Set F), B.Finite → (∀ δ q, (T δ q).Finite) →
  ∃ C : RootedValuationFamily D B T, BlockNormalForm C
def valuation_pair_condition_1 (L Θ : Γ) : Prop := L ≠ 0 ∧ sum_109 L = 0 ∧ Θ ≠ 0 ∧ sum_109 Θ = 0 ∧ Θ < 1 ∧ One D S.wei_121 S.δ0 u L Θ ∧
  ∀ d, One D (S.w d) (S.δ d) u L Θ
def ComplexPeriodPresentation (L Θ : Γ) : Prop := scaled_from_cols_weight_le S.wei_121 u = 1 → S.wei_121 (recursive_weight_bound D u) ^ 7 ≤ S.wei_121 2 ^ 7 * Θ ^ 4 * L ^ 7
def value_group_condition_1 (Θ : Γ) : Prop := adjoint_conjugate_bracket_coordinates D S.wei_121 u ≤ S.wei_121 2 ^ 4 * Θ ^ 2 ∧ ∀ d, adjoint_conjugate_bracket_coordinates D (S.w d) u ≤ S.wei_121 2 ^ 4 * Θ ^ 2
def direction_threshold_condition (Θ : Γ) (d : S.Dir) : Prop := ∀ b ∈ [ordered_tuple_of_valuation_lt (S.w d) u, exi_116 (ordered_tuple_of_valuation_lt (S.w d) u)],
  sum_109 (S.w d (b 0 / b 1)) = 8 → S.w d (b 0 * b 1 * (is_term_binary_apply D b ^ 2 / 8) ^ 4 / b 3 ^ 2) ≤ S.wei_121 8 ^ 4 * Θ ^ 2
end

def universal_directional_condition (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}, (Fin 4 → F) →
    DirectionalValuationData 2 K F D → Γ → Prop) : Prop :=
  IterateGrowthBounds fun {K F} _ _ _ D u => ∀ (S : DirectionalValuationData 2 K F D) L Θ, valuation_pair_condition_1 u S L Θ → P u S Θ

def valuation_field_condition_17 : Prop := IterateGrowthBounds fun {K F} _ _ _ D u => RegularDerivation D → IsCurveFunctionField K F → intermediate_field_valuation_extension_1 D →
  four_integer_conditions K u (fun _ e => e = 0 ∨ 7 ≤ e) → four_integer_conditions K u fun _ e => e = 0 ∨ e = 8
def local_approximation_data_transfer : Prop := Over fun p _ _ _ _ D => p = 2 → ∀ l (A : PolynomialReconstructionConditions l D), A.InvariantPairApproximation → RegularDerivation D → intermediate_field_valuation_extension_1 D
def valuation_extension_condition_202 : Prop := ResidueBasisLifts fun p _ F _ _ D => p = 2 → RegularDerivation D ∧ IsCurveFunctionField (PadicAlgCl p) F ∧ intermediate_field_valuation_extension_1 D
def archimedean_bound : Prop := universal_derivation_condition fun {_ _} _ _ _ {D} u {_} C => ∀ x, LevelSeven_1.o153732 D (C.S x).wei_121 u < LevelSeven_1.f670928 D (C.S x).wei_121 u →
  ∃ L Θ, ∀ y, valuation_pair_condition_1 u (C.S y) L Θ ∧ ComplexPeriodPresentation u (C.S y) L Θ
def invariant_family_valued_field_condition : Prop := universal_directional_condition fun {_ _} _ _ _ {D} u S Θ => value_group_condition_1 u S Θ → (TranslatedFrame u S → S.wei_121 2 ^ 4 * Θ ^ 2 ≤ analytic_jet_coordinates D S.wei_121 S.δ0 u) ∧
  ∃ Y, Y ≠ 0 ∧ sum_109 Y = 0 ∧ Y < max (analytic_jet_coordinates D S.wei_121 S.δ0 u) (S.wei_121 2 ^ 4 * Θ ^ 2) ∧ ∀ d, ∀ b ∈ [u, exi_116 u],
    eta_100 (max (distinguished_group_element D (S.w d) (S.δ d) b) Y) = eta_100 (max (distinguished_group_element D S.wei_121 S.δ0 b) Y)
def directional_group_element_eq_analytic_jet : Prop := universal_directional_condition fun {_ _} _ _ _ {D} u S Θ => value_group_condition_1 u S Θ → value_group_condition_2 u S Θ → ¬ TranslatedFrame u S → ∀ b ∈ [u, exi_116 u],
  distinguished_group_element D S.wei_121 S.δ0 b = analytic_jet_coordinates D S.wei_121 S.δ0 u → ∀ d, distinguished_group_element D (S.w d) (S.δ d) b = analytic_jet_coordinates D S.wei_121 S.δ0 u
def valuation_field_principle_1 : Prop := universal_directional_condition fun {_ _} _ _ _ {D} u S Θ => value_group_condition_1 u S Θ → value_group_condition_2 u S Θ → TranslatedFrame u S →
  ∃ b ∈ [u, exi_116 u], ∃ d, S.w d (b 1) < S.w d (b 3) ∧ distinguished_group_element D (S.w d) (S.δ d) b = analytic_jet_coordinates D S.wei_121 S.δ0 u
def directional_valuation_identity : Prop := universal_directional_condition fun {K _} _ _ _ {D} u S _ => four_integer_conditions K u (fun _ e => e = 0 ∨ 7 ≤ e) → ∀ d q,
  directional_condition S q (valuation_set D (S.δ d) u) d → ∀ b ∈ [ordered_tuple_of_valuation_lt (S.w d) u, exi_116 (ordered_tuple_of_valuation_lt (S.w d) u)],
    sum_109 (S.w d (b 1 / b 3)) = 0 ∧ 0 ≤ sum_109 (distinguished_value_2 D (S.w d) (S.δ d) b) ∧
    (8 ∣ sum_109 (S.w d (b 0 / b 1)) → 0 ≤ sum_109 (S.w d (b 0 / b 1 * is_term_binary_apply D b ^ 8)) ∧
      0 ≤ sum_109 (S.w d (b 0 / b 1 * eval_to_adjoin D (S.δ d) b ^ 8))) ∧ (sum_109 (S.w d (b 0 / b 1)) ≠ 0 →
    distinguished_value_2 D (S.w d) (S.δ d) b ≠ 0 → sum_109 (distinguished_value_2 D (S.w d) (S.δ d) b) = 0 → sum_109 (S.w d (b 0 / b 1)) = 8 ∧
      distinguished_value_2 D (S.w d) (S.δ d) b = S.w d (b 0 * b 1 * (is_term_binary_apply D b * eval_to_adjoin D (S.δ d) b / 4) ^ 4 / b 3 ^ 2))
def not_forall_rooted_valuation_thresholds : Prop := IterateGrowthBounds fun {K _} _ _ _ D u => four_integer_conditions K u (fun _ e => e = 0 ∨ 7 ≤ e) → ∀ B, valuation_domain_1 D u ⊆ B →
  ∀ (C : RootedValuationFamily D B fun δ _ => valuation_set D δ u) L Θ, ¬ ∀ x, valuation_pair_condition_1 u (C.S x) L Θ ∧ value_group_condition_1 u (C.S x) Θ ∧
    ∀ d, (∃ e', C.Edge ⟨x, d⟩ e') ∨ direction_threshold_condition u (C.S x) Θ d
def SeparatingFormFamily : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (u : Fin 4 → F) (v : Valuation F Γ), IsCurveFunctionField K F → RegularDerivation D → (∀ i, u i ≠ 0) → u 0 = 1 →
  four_integer_conditions K u (fun _ e => 8 ∣ e) → Place_1 K v → (∃ t, sum_109 (v t) ≠ 0) →
  ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (j : F →ₐ[K] L) (a : Fin 4 → L), IsCurveFunctionField K L ∧ prime_matrix_condition_of_siegel_geometry K L ≤ 1 ∧
    (∀ i, a i ^ 8 = j (u i)) ∧ ∃ O ∈ poi_100 K L, ∀ g, j g ∈ O ↔ v g ≤ 1

def integrality_condition_4 : Prop := rooted_direction_system_existence → intermediate_field_valuation_extension_condition → projective_family_bound → local_approximation_data_transfer
def valuation_field_condition_5 : Prop := padic_approximate_log_existence → ProjectiveImageCriterion → valuation_hypothesis_1 → invariant_pair_prime_valuation_condition → prime_valuation_bound_1 → local_approximation_data_transfer → valuation_extension_condition_202
def number_field_abs_comparison_condition : Prop := IsFiniteOrbitCover → local_section_bound → archimedean_bound
def field_valuation_condition_20 : Prop := invariant_family_valued_field_condition → directional_group_element_eq_analytic_jet → valuation_field_principle_1 → directional_valuation_identity → not_forall_rooted_valuation_thresholds
def valuation_field_condition_18 : Prop := IsFiniteOrbitCover → local_section_bound → archimedean_bound → directional_valuation_identity → not_forall_rooted_valuation_thresholds → valuation_field_condition_17
def valuation_extension_condition_6 : Prop := fueter_polya_condition → square_corner_absolute_value_condition → valuation_extension_condition_202 → valuation_field_condition_17 → SeparatingFormFamily → ValueGroupArithmetic.four_term_equation_condition_2 → field_tower_condition_for_lifted_quadruple

end w_arith.distance_configuration_condition
