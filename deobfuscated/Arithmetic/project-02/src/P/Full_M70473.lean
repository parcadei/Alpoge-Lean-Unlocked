import P.SubspaceDegree_M97927

noncomputable section

namespace w_arith.ValuativeSubspaces.dedekind_arithmetic_condition

open IntermediateFieldIndependence_2 IntermediateField Module Set
open scoped NNReal

def weighted_sum_condition : Prop := ∀ m : ℕ, ∃ q : Fin m → ℝ≥0, (∀ i, q i ≠ 0) ∧ ∀ β : Fin m → ℤ, ∏ i, q i ^ β i = 1 → β = 0

def Full_1 : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] [IsAlgClosed F] (m : ℕ) (x : Fin m → M)
  (v : Valuation M ℝ≥0), Algebra.IsAlgebraic (adjoin F (range x)) M → real_valuation_condition_2 F v → (∀ i, x i ≠ 0) →
    (∀ β : Fin m → ℤ, ∏ i, v (x i) ^ β i = 1 → β = 0) → (∀ u, v u = 1 → ∃ c, v (u - algebraMap F M c) < 1) ∧
      ∀ u, u ≠ 0 → ∃ (e : ℕ) (β : Fin m → ℤ), 0 < e ∧ v u ^ e = ∏ i, v (x i) ^ β i

def WeightedLevelRepresentation : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] (v : Valuation M ℝ≥0), real_valuation_condition_2 F v →
  (∀ u, v u = 1 → ∃ c, v (u - algebraMap F M c) < 1) → ∀ (d : ℕ) (f : Fin d → M), LinearIndependent F f →
    ∃ g : Fin d → M, (∀ i, g i ∈ Submodule.span F (range f)) ∧ (∀ i, g i ≠ 0) ∧ Function.Injective fun i => v (g i)

def residue_polynomial_condition : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] [IsAlgClosed F] (m : ℕ) (x : Fin m → M),
  Equ_100 F x → ∃ X : Finset M, projective_measure_condition F X ∧ finite_valuation_bound_condition F m X

def residue_lifting_property : Prop := ∀ m d α : ℕ, (∀ p₀ : ℕ, ∃ p ≥ p₀, d * p ^ m ≤ α * (p + m).choose m) → m.factorial * d ≤ α

def arbitrarily_large_binomial_inequality : Prop := ∀ (r c : ℕ) (α β θ : ℝ), 0 ≤ α → 0 ≤ β → θ < α - (r + 1) * β → ∀ n₀ : ℕ, ∃ n ≥ n₀,
  θ * (n + c : ℕ) ^ (r + 1) <
    (r + 1).factorial * (α * (n + (r + 1)).choose (r + 1) - (n + c : ℕ) * (β * (n + c + r).choose r))

def valuation_restriction_condition : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] (r : ℕ) (I : (Fin (r + 1) → Finset M) → ℕ),
  MixedIndexAxioms F I → ∀ A B, projective_measure_condition F A → projective_measure_condition F B → ∃ c : ℕ, ∀ n : ℕ, ∃ d : ℕ,
    BaseChangeCompatibility F (EquivariantPeriodMap F ((n + c) • (is_algebraic_of_mem_adjoin_1 id A - is_algebraic_of_mem_adjoin_1 id B))) d ∧ I (fun _ => A) * (n + (r + 1)).choose (r + 1) ≤
      d + (n + c) * (I (Fin.cons B fun _ => A) * (n + c + r).choose r)

def has_hilbert_growth : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] (r : ℕ) (I : (Fin (r + 1) → Finset M) → ℕ),
  MixedIndexAxioms F I → ∀ X A B, projective_measure_condition F X → finite_valuation_bound_condition F (r + 1) X → projective_measure_condition F A → projective_measure_condition F B → ∀ θ : ℝ, 0 ≤ θ →
    θ < I (fun _ => A) - (r + 1) * (I (Fin.cons B fun _ => A) : ℝ) → ∀ n₀ : ℕ, ∃ n ≥ n₀,
      n • (is_algebraic_of_mem_adjoin_1 id A - is_algebraic_of_mem_adjoin_1 id B) ∈ EffectiveForm_1 F ∧ ∃ A', projective_measure_condition F A' ∧ n • (is_algebraic_of_mem_adjoin_1 id A - is_algebraic_of_mem_adjoin_1 id B) + is_algebraic_of_mem_adjoin_1 id X - is_algebraic_of_mem_adjoin_1 id A' ∈ EffectiveForm_1 F ∧
        ∀ A'', projective_measure_condition F A'' → is_algebraic_of_mem_adjoin_1 id A'' = is_algebraic_of_mem_adjoin_1 id A' → θ * n ^ (r + 1) ≤ I fun _ => A''

def residue_comparison_condition : Prop := ∀ (G : Type) [AddCommGroup G] (C valuation_subring_tuple_condition : Set G) (r : ℕ) (I : (Fin (r + 1) → G) → ℝ),
  Inter C valuation_subring_tuple_condition I → MonotoneMultiadditive C valuation_subring_tuple_condition I

def pair_of_inter_by_repetition : Prop := ∀ (G : Type) [AddCommGroup G] (C valuation_subring_tuple_condition : Set G) (r : ℕ) (I : (Fin (r + 1) → G) → ℝ),
  Inter C valuation_subring_tuple_condition I → Pair C valuation_subring_tuple_condition r fun A B => I (Fin.cons B fun _ => A)

def meromorphic_continuity_condition_3 : Prop := ∀ (G : Type) [AddCommGroup G] (C valuation_subring_tuple_condition : Set G) (r : ℕ) (l : G → G → ℝ) (X : G), FlatUltrafilterModel C valuation_subring_tuple_condition r l X →
  ∀ P ∈ C, ∀ N ∈ C, ∀ c : ℕ, 0 < c → c • (P - N) - X ∈ valuation_subring_tuple_condition → ∃ ω : ℝ, 0 < ω ∧
    (∀ η > 0, ∃ A ∈ C, ∃ k : ℕ, 0 < k ∧ k • (P - N) - A ∈ valuation_subring_tuple_condition ∧ (ω - η) * k ^ (r + 1) ≤ l A A) ∧
      ∀ A ∈ C, ∀ B ∈ C, ∀ k : ℕ, 0 < k → k • (P - N) - (A - B) ∈ valuation_subring_tuple_condition → l A A - (r + 1) * l A B ≤ ω * k ^ (r + 1)

def OrthogonalCoordinateConditions : Prop := ∀ r : ℕ, ∃ κ : ℝ, 0 < κ ∧ ∀ (G : Type) [AddCommGroup G] (C valuation_subring_tuple_condition : Set G) (l : G → G → ℝ) (X : G),
  FlatUltrafilterModel C valuation_subring_tuple_condition r l X → ∀ P ∈ C, ∀ N ∈ C, ∀ c : ℕ, 0 < c → c • (P - N) - X ∈ valuation_subring_tuple_condition →
    ∃ A ∈ C, ∃ k : ℕ, 0 < k ∧ k • (P - N) - A ∈ valuation_subring_tuple_condition ∧ k * (l A P - l A N) ≤ κ * l A A

def LocalGeneratingSystemBounds : Prop := ∀ r : ℕ, ∃ τ : ℝ, 0 < τ ∧ ∀ (G : Type) [AddCommGroup G] (C valuation_subring_tuple_condition : Set G) (l : G → G → ℝ) (X : G),
  FlatUltrafilterModel C valuation_subring_tuple_condition r l X → ∀ P ∈ C, ∀ N ∈ C, ∀ H ∈ C, ∀ c : ℕ, 0 < c → c • (P - N) - X ∈ valuation_subring_tuple_condition →
    (∀ A ∈ C, τ * l A H ≤ l A P - l A N) → ∃ n : ℕ, 0 < n ∧ n • (P - N - H) ∈ valuation_subring_tuple_condition

def padic_subfield_valuation_condition : Prop := ∀ (G : Type) [AddCommGroup G] (C valuation_subring_tuple_condition : Set G) (r : ℕ) (l : G → G → ℝ) (X : G), FlatUltrafilterModel C valuation_subring_tuple_condition r l X →
  ∀ P ∈ C, ∀ N ∈ C, ∀ H ∈ C, ∀ ε : ℝ, 0 < ε → (∀ A ∈ C, ε * l A H ≤ l A P - l A N) → ∃ n : ℕ, n • (P - N) - H ∈ valuation_subring_tuple_condition

def valuation_extension_property_5 : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] [CharZero F] [IsAlgClosed F] (r : ℕ)
  (x : Fin (r + 1) → M), Equ_100 F x → ∃ l X, FlatUltrafilterModel (Cone F (M := M)) (EffectiveForm_1 F) r l X ∧ ∀ φ ∈ Cone F (M := M),
    ∃ (η : Finset M → ℝ) (γ : ℝ), finset_weight_condition F η ∧ 0 < γ ∧ ∀ B, projective_measure_condition F B → l φ (is_algebraic_of_mem_adjoin_1 id B) = γ * η B

def sub_100 : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] [CharZero F] [IsAlgClosed F],
  (⊤ : IntermediateField F M).FG → ∀ (P N H Z : Finset M) (ε : ℝ), 0 < ε → projective_measure_condition F H →
    (∀ η, finset_weight_condition F η → ε * η H ≤ η P - η N) → ∃ n : ℕ, n • (is_algebraic_of_mem_adjoin_1 id P - is_algebraic_of_mem_adjoin_1 id N) - is_algebraic_of_mem_adjoin_1 id Z ∈ EffectiveForm_1 F

def valued_extension_condition_39 : Prop := pair_family_condition
def weighted_submodule_condition : Prop := weighted_submodule_criterion
def valuation_extension_condition_46 : Prop := TranscendentalPlaceData.bounded_valuation_restriction_condition → weighted_submodule_criterion → local_field_comparison_condition
def valuation_restriction_condition_26 : Prop := EventualResidueModel
def valuation_ramification_condition_1 : Prop := BoundedArithmeticTheta
def valuation_residue_condition : Prop := ValuationNormMeanHypotheses → local_field_extension_condition_1
def local_scalar_congruence_of_growth_duality : Prop := weighted_submodule_criterion → local_scalar_congruence
def cone_tangent_specialization_condition : Prop := local_scalar_congruence → SiegelGeneratorStep
def valuation_adjoin_condition : Prop := SiegelGeneratorStep → place_uniformity_bound
def valuation_completion_condition : Prop := local_field_comparison_condition → place_compatibility_condition_1
def lift_of_valuation_and_nonresonance : Prop := Lift
def valuation_comparison_condition_42 : Prop := WittPolynomialWitness_1
def integral_matrix_condition_2 : Prop := WittPolynomialWitness_1 → Sub_100
def valuation_independence_of_coordinate_frame : Prop := is_valuation_independent
def valuation_field_extension_condition_1 : Prop := Lift → CompatibleScaleExtensions
def relation_witt_subring : Prop := WittPolynomialWitness_1 → is_valuation_independent → CompatibleScaleExtensions → IndependentTriple
def independence_of_projective_valuation_bounds : Prop := Sub_100 → is_valuation_independent → IndependentTriple → Indep
def valued_subfield_condition_2 : Prop := Lift → valuation_extension_hypothesis
def finite_span_bound_3 : Prop := dedekind_ideal_inequality_condition
def valuation_tower_condition_13 : Prop := intermediate_field_place_condition_2
def valued_extension_condition_10 : Prop := BoundedArithmeticTheta → dedekind_ideal_inequality_condition → intermediate_field_place_condition_2 → wit_100
def polynomial_valuation_condition_31 : Prop := TranscendentalPlaceData.bounded_valuation_restriction_condition → pair_family_condition → projective_valuation_matrix_condition
def valuation_embedding_condition_1 : Prop := WittPolynomialWitness_1 → place_normalization_property
def valuation_restriction_principle_1 : Prop := projective_valuation_matrix_condition → place_normalization_property → field_tower_coordinate_size_identity
def valuation_extension_condition_72 : Prop := ValuationNormMeanHypotheses → Bou_101 → weighted_log_sum_degree_identity
def valued_extension_condition_18 : Prop := relfinrank_eq_fixing_subgroup_relindex
def valuation_specialization_condition_8 : Prop := place_degree_bound_1
def matrix_row_condition_of_dedekind : Prop := matrix_row_condition
def standard_monomial_index_condition : Prop := relfinrank_eq_fixing_subgroup_relindex → place_degree_bound_1 → matrix_row_condition → sta_100
def intermediate_field_restriction_condition : Prop := weighted_log_sum_degree_identity → sta_100 → characteristic_radius_condition
def number_field_extension_condition_123 : Prop := Indep → field_tower_coordinate_size_identity → characteristic_radius_condition → FiberDegreeBounds
def subspace_degree_of_pairing_cone : Prop := place_uniformity_bound → place_compatibility_condition_1 → Lift → Indep → valuation_extension_hypothesis → wit_100 → FiberDegreeBounds → SubspaceDegree
def valuation_integrality_condition_10 : Prop := weighted_sum_condition
def full_of_binary_value_condition : Prop := pair_family_condition → Full_1
def field_parameter_condition_1 : Prop := pair_family_condition → WeightedLevelRepresentation
def residue_field_bound : Prop := pair_family_condition → local_field_comparison_condition → EventualResidueModel → weighted_sum_condition → Full_1 → WeightedLevelRepresentation → residue_polynomial_condition
def valuation_extension_principle_1 : Prop := residue_lifting_property
def valuation_uniformity_condition_1 : Prop := arbitrarily_large_binomial_inequality
def valuation_extension_property_16 : Prop := valuation_restriction_condition
def valuation_compatibility_condition_15 : Prop := EventualResidueModel → residue_lifting_property → arbitrarily_large_binomial_inequality → valuation_restriction_condition → has_hilbert_growth
def valued_intermediate_field_condition_3 : Prop := residue_comparison_condition
def valued_intermediate_field_of_residue_comparison : Prop := residue_comparison_condition → pair_of_inter_by_repetition
def meromorphic_continuity_of_radial_contraction : Prop := meromorphic_continuity_condition_3
def valuation_normalization_condition_7 : Prop := meromorphic_continuity_condition_3 → OrthogonalCoordinateConditions
def valued_subfield_hypothesis_1 : Prop := OrthogonalCoordinateConditions → LocalGeneratingSystemBounds
def valuation_condition_of_normal_level_subgroup : Prop := LocalGeneratingSystemBounds → padic_subfield_valuation_condition
def valuation_field_assumption : Prop := EventualResidueModel → BoundedArithmeticTheta → local_field_extension_condition_1 → SubspaceDegree → residue_polynomial_condition → has_hilbert_growth → pair_of_inter_by_repetition → valuation_extension_property_5
def ultrascale_ball_condition : Prop := pair_family_condition → EventualResidueModel → BoundedArithmeticTheta → local_field_extension_condition_1 → Sub_100 → padic_subfield_valuation_condition → valuation_extension_property_5 → sub_100
def valuation_comparison_principle : Prop := pair_family_condition → sub_100 → Dual

end w_arith.ValuativeSubspaces.dedekind_arithmetic_condition
