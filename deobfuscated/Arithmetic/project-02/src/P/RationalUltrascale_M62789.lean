import P.GrowthDualityHypotheses_M71104

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Loc

open Module IntermediateFieldIndependence_2 Val
open scoped NNReal Classical

set_option linter.unusedVariables false

def valued_matrix_condition : Prop := ∀ (k ι J : Type) [Field k] [Fintype ι] [DecidableEq ι] [Fintype J] (β : Valuation k ℝ≥0)
  (A : Matrix ι J k) (B : Matrix J ι k), (∀ i j, β (A i j) ≤ 1) → (A * B).det ≠ 0 →
    ∃ σ : ι → J, Function.Injective σ ∧ β (A * B).det ≤ β (B.submatrix σ id).det

def number_field_tower_condition : Prop := ∀ (k : Type) [Field k] (β : Valuation k ℝ≥0) (s r n : ℕ) (b : Fin s → k) (u : Fin r → Fin s → k)
  (Λ : Fin n → Fin s × Fin s → k) (θ : ℝ), 0 ≤ θ → (∀ j π, β (Λ j π) ≤ 1) →
  (∀ a j, β (∑ π, arithmetic_function_family_of_intertwining b (u a) π * Λ j π) ≤ Real.exp θ) → ∀ (q : ℕ) (σ : Fin q → Fin r) (τ : Fin q → Fin n),
    β (Matrix.of fun i j => ∑ π, arithmetic_function_family_of_intertwining b (u (σ i)) π * Λ (τ j) π).det ≤
      Real.exp (θ + coordinate_pow_mem_of_homogeneous_system (hom_100 β) b u r - coordinate_pow_mem_of_homogeneous_system (hom_100 β) b u 1)

def matrix_valuation_bound_1 : Prop := ∀ (Ω V ι : Type) [Field Ω] [AddCommGroup V] [Module Ω V] [Fintype ι] (b : Valuation Ω ℝ≥0)
  (ν : V → ℝ≥0) (W : Submodule Ω V) (ξ : ι → V →ₗ[Ω] Ω), PeriodPairCorrespondence b ν W →
    PeriodPairCorrespondence b (ν ⊔ fun v => Finset.univ.sup fun a => b (ξ a v)) W

def valued_matrix_condition_1 : Prop := ∀ (k : Type) [Field k] (β : Valuation k ℝ≥0) (q r : ℕ) (m : Fin r → Fin q → k),
  (∀ a j, β (m a j) ≤ 1) → (∀ c : Fin q → k, (∀ j, β (c j) ≤ 1) → (∀ a, β (∑ j, c j * m a j) < 1) → ∀ j, β (c j) < 1) →
    ∃ σ : Fin q → Fin r, β (Matrix.of fun i j => m (σ i) j).det = 1

def valued_matrix_criterion : Prop := ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0) (ν : V → ℝ≥0)
  (W : Submodule Ω V) (r : ℕ) (ξ : Fin r → V →ₗ[Ω] Ω) (y : ℝ), PeriodPairCorrespondence b ν W → (∀ (q : ℕ) (σ : Fin q → Fin r)
    (e : Fin q → V), (∀ j, e j ∈ W ∧ ν (e j) ≤ 1) → b (Matrix.of fun i j => ξ (σ i) (e j)).det ≤ Real.exp y) →
      drop ν (ν ⊔ fun v => Finset.univ.sup fun a => b (ξ a v)) W ≤ y

def root_relation_place_condition : Prop := ∀ (L ι : Type) [Field L] [Infinite L] [Fintype ι] (m : ι → ι → L), (∀ i, m i i ≠ 0) →
  ∃ l : ι → L, ∀ j, ∑ i, l i * m i j ≠ 0

def graded_expansion_absolute_value_independence : Prop := local_section_principle_1 fun L Ω F _ _ _ _ _ _ X b S M => ∀ n : ℕ,
  (∀ q, q ∈ exists_ball_differentiable_scaled_chart X b n ↔ ∀ β, q * M.gen X β ^ n ∈ M.Pol_101 β) ∧ PeriodPairCorrespondence b (frame_valuation X n b) (X.R n 0) ∧
  exists_simultaneous_valuation_witness (hom_100 b) (exists_ball_differentiable_scaled_chart X b n) ⊆ exists_ball_differentiable_scaled_chart X b n ∧ ∀ n', prods_1 (exists_ball_differentiable_scaled_chart X b n) (exists_ball_differentiable_scaled_chart X b n') ⊆ exists_ball_differentiable_scaled_chart X b (n + n')

def valuation_extension_condition : Prop := local_section_principle_1 fun L Ω F _ _ _ _ _ _ X b S M => ∀ β, (∀ a, comparison_condition_at M (S.adj_100 β) a ↔ comparison_condition_at M β a) ∧ comparison_condition_at M β 0 ∧
  (∀ a a', comparison_condition_at M β a → comparison_condition_at M β a' → comparison_condition_at M β (a + a')) ∧ (∀ a ∈ M.Pol_101 β, ∀ a', comparison_condition_at M β a' → comparison_condition_at M β (a * a')) ∧
  (∀ a, comparison_condition_at M β a → a ∈ M.Pol_101 β ∧ M.ev β a = 0) ∧ (∀ c : Ω, b c ≤ 1 → ∀ a ∈ M.Pol_101 β, c • a ∈ M.Pol_101 β) ∧
  (∀ a ∈ M.Pol_101 β, ∀ a' ∈ M.Pol_101 β, M.ev β (a + a') = M.ev β a + M.ev β a' ∧ M.ev β (a * a') = M.ev β a * M.ev β a') ∧
  (β ∈ S.filtration_data_of_injective_cast → ∀ a ∈ M.Pol_101 β, ∀ a' ∈ M.Pol_101 β, M.red β.1 (M.par β * a + M.par (S.adj_100 β) * a') =
    M.red β.1 (M.par β) * M.red β.1 a)

def PlaceAveragingData : Prop := local_section_principle_1 fun L Ω F _ _ _ _ _ _ X b S M => ∀ β ∈ S.filtration_data_of_injective_cast, ∃ l : F →ₗ[Ω] Ω, l 1 = 1 ∧ ∀ a ∈ M.Pol_101 β,
  b (l a - algebraMap L Ω (M.ev β a)) < 1 ∧ (comparison_condition_at M β a ↔ b (l a) ≤ M.v (S.adj_100 β).1 (M.par β))

def local_scalar_congruence : Prop := local_section_principle_1 fun L Ω F _ _ _ _ _ _ X b S M => ∀ β ∈ S.filtration_data_of_injective_cast, ∀ h ∈ M.Pol_101 β, ∀ μ : Ω,
  M.v (S.adj_100 β).1 h ≤ b μ → ∃ g ∈ M.Pol_101 β, ∃ a ∈ M.Pol_101 β, h = μ • g + M.par β * a

def residue_derivation_compatible : Prop := local_section_principle_1 fun L Ω F _ _ _ _ _ _ X b S M => ∀ β, ∀ a ∈ M.Pol_101 β, M.gen X β * X.D a ∈ M.Pol_101 β ∧
  (β ∈ S.filtration_data_of_injective_cast → comparison_condition_at M β (M.gen X β * X.D a))

def valued_matrix_hypothesis : Prop := local_section_principle_1 fun L Ω F _ _ _ _ _ _ X b S M => ∀ β, ∀ a ∈ M.Pol_101 β,
  (β.2.valuation_pow_degree_le_of_total_degree_le (M.red β.1 a) = 1 → weighted_order_bound β (M.red β.1 (M.gen X β * X.D a))) ∧
  (β ∈ S.filtration_data_of_injective_cast → β.2.finrank_le_sum_local_contributions 2 (M.red β.1 a) → β.2.finrank_le_sum_local_contributions 2 (M.red β.1 (M.gen X β * X.D a)))

def matrix_reduction_condition : Prop := local_section_principle_1 fun L Ω F _ _ _ _ _ _ X b S M =>
  (∀ φ ∈ exists_simultaneous_valuation_witness (hom_100 b) (valuation_bounded_set X b), φ ∈ exists_ball_differentiable_scaled_chart X b 15 ∧ ∀ β ∈ S.filtration_data_of_injective_cast, comparison_condition_at M β (φ * M.gen X β ^ 15)) ∧
  ∀ a ∈ exists_ball_differentiable_scaled_chart X b 7, ∀ a' ∈ exists_ball_differentiable_scaled_chart X b 7, ∀ β, (β.2.val (local_sections_eq_near_of_eq X M 7 β a) ≠ 0 → β.2.valuation_pow_degree_le_of_total_degree_le (local_sections_eq_near_of_eq X M 7 β a') = 1 →
    weighted_order_bound β (local_sections_eq_near_of_eq X M 15 β (a * X.D a' - a' * X.D a))) ∧
    (β ∈ S.filtration_data_of_injective_cast → β.2.finrank_le_sum_local_contributions 2 (local_sections_eq_near_of_eq X M 7 β a') → β.2.finrank_le_sum_local_contributions 2 (local_sections_eq_near_of_eq X M 15 β (a * X.D a' - a' * X.D a)))

def matrix_lift_condition_1 : Prop := ∀ (L : Type) [Field L] (S : FiniteFieldFamily L) (E : Finset S.monodromy_comparison_condition) (n : ℤ) (l : S.monodromy_comparison_condition → L), S.valuative_submodule_condition →
  E ⊆ S.level_seven_fiber_relations → (∀ β ∈ E, S.nonproportional_of_distinct_unit_residues β ∉ E) → 2 ≤ n → ∃ y ∈ S.FilteredRationalSection n 0, ∀ β ∈ E, β.2.val (y β.1 * S.gen β ^ n) = l β

def valued_matrix_integrality_condition : Prop := ∀ (L : Type) [Field L] (S : FiniteFieldFamily L) (γ : S.monodromy_comparison_condition) (n : ℤ), 0 < S.d γ.1 →
  (3 ≤ n → γ ∉ S.filtration_data_of_injective_cast → ∃ y ∈ S.FilteredRationalSection n 0, γ.2.val (y γ.1 * S.gen γ ^ n) ≠ 0) ∧
  (7 ≤ n → ∃ y ∈ S.FilteredRationalSection n 0, γ.2.valuation_pow_degree_le_of_total_degree_le (y γ.1 * S.gen γ ^ n) = 1 ∧ ∀ β ∈ S.filtration_data_of_injective_cast, β ≠ γ → β.2.finrank_le_sum_local_contributions 2 (y β.1 * S.gen β ^ n))

def valued_matrix_property : Prop := ∀ (L : Type) [Field L] (S : FiniteFieldFamily L) (γ : S.monodromy_comparison_condition) (n : ℤ), S.valuative_submodule_condition → 3 ≤ n →
  ∃ y ∈ S.FilteredRationalSection n 0, γ.2.val (y γ.1 * S.gen γ ^ n) ≠ 0

def CompatibleResidueCoordinates : Prop := local_section_principle fun L Ω F _ _ _ _ _ _ X b S M => S.valuative_submodule_condition → ∀ n : ℕ,
  (3 ≤ n → ∀ γ : S.monodromy_comparison_condition, ∃ s ∈ exists_ball_differentiable_scaled_chart X b n, γ.2.val (local_sections_eq_near_of_eq X M n γ s) ≠ 0) ∧
  (2 ≤ n → ∀ E ⊆ S.level_seven_fiber_relations, (∀ β ∈ E, S.nonproportional_of_distinct_unit_residues β ∉ E) → ∀ l : S.monodromy_comparison_condition → L, ∃ s ∈ exists_ball_differentiable_scaled_chart X b n,
    ∀ β ∈ E, β.2.val (local_sections_eq_near_of_eq X M n β s) = l β) ∧
  (7 ≤ n → ∀ γ : S.monodromy_comparison_condition, 0 < S.d γ.1 → ∃ s ∈ exists_ball_differentiable_scaled_chart X b n, γ.2.valuation_pow_degree_le_of_total_degree_le (local_sections_eq_near_of_eq X M n γ s) = 1 ∧
    ∀ β ∈ S.filtration_data_of_injective_cast, β ≠ γ → β.2.finrank_le_sum_local_contributions 2 (local_sections_eq_near_of_eq X M n β s))

def BlockNormalForm : Prop := local_section_principle fun L Ω F _ _ _ _ _ _ X b S M => S.valuative_submodule_condition → ∀ n ≥ 2, ∀ E, GradedOperatorExpansion S E → ∀ β ∈ E,
  ∃ g ∈ exists_ball_differentiable_scaled_chart X b n, ∀ β' ∈ E, comparison_condition_at M β' (g * M.gen X β' ^ n - if β' = β then 1 else 0)

def valued_matrix_law : Prop := local_section_principle_1 fun L Ω F _ _ _ _ _ _ X b S M => S.valuative_submodule_condition → ∀ μ : Ω, μ ≠ 0 → b μ < 1 →
  (∀ β ∈ S.filtration_data_of_injective_cast, eta_100 (b μ) < M.sum_nat_abs_coeff_le β) → ∃ (S' : FiniteFieldFamily L) (M' : AnalyticLocalSection Ω F S') (T : Set S'.ι),
    LocalSectionSlopeCondition b M' ∧ IndicatorDecomposition M' T (eta_100 (b μ))

def tagged_map_preserves_marked_fibers_and_degree : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra Ω F] (S S' : FiniteFieldFamily L) (M : AnalyticLocalSection Ω F S)
  (M' : AnalyticLocalSection Ω F S') (e : M'.TaggedMatrixPreservation M) (T : Set S.ι), (∀ i ∈ T, S.val i = 2) →
  (∀ β, e.up (S'.adj_100 β) = S.next T (e.up β)) → (∀ i', e.ι i' ∉ T) →
    (∀ β, β ∈ S'.filtration_data_of_injective_cast ↔ e.up β ∈ S.filtration_data_of_injective_cast) ∧ ∀ i, S'.d i = S.d (e.ι i)

def matrix_valuation_criterion : Prop := local_section_principle_1 fun L Ω F _ _ _ _ _ _ X b S M => ∀ T (μ : Ω), μ ≠ 0 → b μ < 1 → IndicatorDecomposition M T (eta_100 (b μ)) →
  ∃ (S' : FiniteFieldFamily L) (M' : AnalyticLocalSection Ω F S') (E : Finset S'.monodromy_comparison_condition), LocalSectionSlopeCondition b M' ∧ ContractingGradedExpansion b M' E μ

def bounded_embedding_set : Prop := uniform_frame_valuation_principle fun L Ω F _ _ _ _ _ _ X b => 2 ≤ prime_matrix_condition_of_siegel_geometry Ω F → ∀ η > (0 : ℝ),
  ∃ (S : FiniteFieldFamily L) (M : AnalyticLocalSection Ω F S) (E : Finset S.monodromy_comparison_condition) (μ : Ω), IntegralProjectiveFamily X b M ∧ ContractingGradedExpansion b M E μ ∧ eta_100 (b μ) ≤ η

def matrix_valuation_hypothesis : Prop := local_section_principle_1 fun L Ω F _ _ _ _ _ _ X b S M => ∀ (E : Finset S.monodromy_comparison_condition) (c : S.monodromy_comparison_condition → Ω) (C : E → CutOutInWeight_1 L Ω F)
  (I : S.FinitaryPlaceInvolution C) sp p, S.admissible_finite_set E → (∀ e : E, ValuedChartConditions b M e.1 (c e.1) (C e)) → PlacePreservationConditions M I sp p → LocalSectionSlopeCondition b (M.section_of_specialization I sp p) →
    (∀ β, (M.section_of_specialization I sp p).gen X (S.padic_complex_valuation_partial_deriv C β) = M.gen X β) ∧ ∀ e : E, ∀ a ∈ M.Pol_101 e.1,
      comparison_condition_at (M.section_of_specialization I sp p) (S.padic_complex_valuation_partial_deriv C e.1) a ↔ ∃ e₀, b e₀ ≤ b (c e.1) ∧ comparison_condition_at M e.1 (a - algebraMap Ω F e₀)

def section_nonvanishing_under_specialization : Prop := local_section_principle_1 fun L Ω F _ _ _ _ _ _ X b S M => ∀ (E : Finset S.monodromy_comparison_condition) (c : S.monodromy_comparison_condition → Ω) (C : E → CutOutInWeight_1 L Ω F)
  (I : S.FinitaryPlaceInvolution C) sp p, S.admissible_finite_set E → (∀ e : E, ValuedChartConditions b M e.1 (c e.1) (C e)) → PlacePreservationConditions M I sp p → ∀ (e : E) l (n : ℕ),
    ∀ s, s * M.gen X e.1 ^ n ∈ M.Pol_101 e.1 → e.1.2.val (local_sections_eq_near_of_eq X M n e.1 s) ≠ 0 →
      (S.field_ring_property_of_local_comparison C e l).2.val (local_sections_eq_near_of_eq X (M.section_of_specialization I sp p) n (S.field_ring_property_of_local_comparison C e l) s) ≠ 0

def matrix_valuation_comparison : Prop := local_section_principle_1 fun L Ω F _ _ _ _ _ _ X b S M => ∀ (P : Finset S.monodromy_comparison_condition) (c : S.monodromy_comparison_condition → Ω), IntegralModelGeneration X b M P →
  S.admissible_finite_set P → (∀ β ∈ P, M.AdjointInvariantProjector b β (c β)) → ∃ (S' : FiniteFieldFamily L) (M' : AnalyticLocalSection Ω F S') (P' : Finset S'.monodromy_comparison_condition),
    IntegralModelGeneration X b M' P' ∧ ∀ φ, φ ∈ valuation_locus_1 X b M' P' ↔ φ ∈ exists_ball_differentiable_scaled_chart X b 2 ∧
      ∀ β ∈ P, ∃ e, b e ≤ b (c β) ∧ comparison_condition_at M β (φ * M.gen X β ^ 2 - algebraMap Ω F e)

def matrix_valuation_law : Prop := local_section_principle_1 fun L Ω F _ _ _ _ _ _ X b S M => S.valuative_submodule_condition → ∀ β ∈ S.level_seven_fiber_relations, M.sum_nat_abs_coeff_le (S.nonproportional_of_distinct_unit_residues β) < M.sum_nat_abs_coeff_le β →
  ∀ k, ∀ t ∈ exists_ball_differentiable_scaled_chart X b k, comparison_condition_at M β (t * M.gen X β ^ k) → (S.nonproportional_of_distinct_unit_residues β).2.valuation_pow_degree_le_of_total_degree_le (local_sections_eq_near_of_eq X M k (S.nonproportional_of_distinct_unit_residues β) t) = 1 →
    ∀ γ : S.monodromy_comparison_condition, γ.1 = (S.adj_100 β).1 →
      M.height_estimate_of_quartic_duplication Ω γ (t * M.gen X γ ^ k) = if γ = S.adj_100 β then 1 else if γ = S.adj_100 (S.nonproportional_of_distinct_unit_residues β) then -1 else 0

def rational_approximation_region : Prop := local_section_principle_1 fun L Ω F _ _ _ _ _ _ X b S M => S.valuative_submodule_condition → ∀ β ∈ S.level_seven_fiber_relations, M.sum_nat_abs_coeff_le (S.nonproportional_of_distinct_unit_residues β) < M.sum_nat_abs_coeff_le β →
  ∀ k, ∀ t ∈ exists_ball_differentiable_scaled_chart X b k, comparison_condition_at M β (t * M.gen X β ^ k) → (S.nonproportional_of_distinct_unit_residues β).2.valuation_pow_degree_le_of_total_degree_le (local_sections_eq_near_of_eq X M k (S.nonproportional_of_distinct_unit_residues β) t) = 1 →
    ∀ μ : Ω, M.sum_nat_abs_coeff_le (S.nonproportional_of_distinct_unit_residues β) = eta_100 (b μ) →
      (∀ γ : S.monodromy_comparison_condition, γ.1 = (S.adj_100 β).1 → γ ≠ S.adj_100 β → ∃ u ∈ M.Pol_101 γ, algebraMap Ω F μ = t * M.gen X γ ^ k * u) ∧
      ∃ a ∈ M.Pol_101 β, ∃ g ∈ M.Pol_101 β, M.ev β g ≠ 0 ∧ t * M.gen X β ^ k = M.par β * a + M.par (S.adj_100 β) * μ • g

def exists_section_with_local_order_bounds : Prop := local_section_principle fun L Ω F _ _ _ _ _ _ X b S M => S.valuative_submodule_condition → ∀ Z : Finset S.monodromy_comparison_condition, (∀ γ ∈ Z, 0 < S.d γ.1) →
  ∃ s ∈ exists_simultaneous_valuation_witness (hom_100 b) (valuation_bounded_set X b), (∀ γ ∈ Z, weighted_order_bound γ (local_sections_eq_near_of_eq X M 15 γ s)) ∧ ∀ β ∈ S.filtration_data_of_injective_cast, β ∉ Z → β.2.finrank_le_sum_local_contributions 2 (local_sections_eq_near_of_eq X M 15 β s)

def local_coordinates_polynomial_valuation_bound : Prop := local_section_principle fun L Ω F _ _ _ _ _ _ X b S M => S.valuative_submodule_condition → ∀ E ⊆ S.level_seven_fiber_relations,
  ∃ s ∈ exists_simultaneous_valuation_witness (hom_100 b) (valuation_bounded_set X b), ∃ t ∈ exists_simultaneous_valuation_witness (hom_100 b) (valuation_bounded_set X b), MarkedNodePair X b M E 15 s t

def polynomial_elimination_principle : Prop := local_section_principle_1 fun L Ω F _ _ _ _ _ _ X b S M => ∀ E μ k s t, ContractingGradedExpansion b M E μ → MarkedNodePair X b M E k s t →
  ∀ γ, ∀ a ∈ M.Pol_101 γ, (γ ∈ E ∨ S.adj_100 γ ∈ E → comparison_condition_at M γ a) → pair_decomposition_compatible_1 X M γ k s t (μ • a)

def scaled_section_pair_decomposition : Prop := local_section_principle_1 fun L Ω F _ _ _ _ _ _ X b S M => S.valuative_submodule_condition → ∀ k n, k + 2 ≤ n → ∀ s ∈ exists_ball_differentiable_scaled_chart X b k,
  ∀ t ∈ exists_ball_differentiable_scaled_chart X b k, s ≠ 0 → ∀ μ : Ω, b μ ≤ 1 → (∀ γ ∉ S.filtration_data_of_injective_cast, pair_decomposition_compatible_1 X M γ k s t (algebraMap Ω F μ)) →
    ∀ f, (∀ γ, pair_decomposition_compatible_1 X M γ k s t (f * M.gen X γ ^ (k + n))) →
      ∃ u ∈ exists_ball_differentiable_scaled_chart X b n, ∃ v ∈ exists_ball_differentiable_scaled_chart X b n, μ • f = s * u + t * v

def Span : Prop := local_section_principle fun L Ω F _ _ _ _ _ _ X b S M => ∀ E μ, ContractingGradedExpansion b M E μ → ∀ f ∈ exists_ball_differentiable_scaled_chart X b 32,
  (∀ β ∈ E, comparison_condition_at M β (f * M.gen X β ^ 32)) → μ ^ 2 • f ∈ exists_simultaneous_valuation_witness (hom_100 b) (prods_1 (valuation_bounded_set X b) (exists_ball_differentiable_scaled_chart X b 17))

def graded_product_approximation : Prop := local_section_principle fun L Ω F _ _ _ _ _ _ X b S M => S.valuative_submodule_condition → ∀ E, GradedOperatorExpansion S E → ∀ A ⊆ exists_ball_differentiable_scaled_chart X b 2,
  ∀ φ ∈ exists_ball_differentiable_scaled_chart X b 2, (∀ β ∈ E, ∃ a ∈ exists_simultaneous_valuation_witness (hom_100 b) A, comparison_condition_at M β ((φ - a) * M.gen X β ^ 2)) → ∀ g ∈ exists_ball_differentiable_scaled_chart X b 30,
    ∃ f ∈ exists_ball_differentiable_scaled_chart X b 32, (∀ β ∈ E, comparison_condition_at M β (f * M.gen X β ^ 32)) ∧ φ * g - f ∈ exists_simultaneous_valuation_witness (hom_100 b) (prods_1 A (exists_ball_differentiable_scaled_chart X b 30))

def valued_intermediate_field_condition : Prop := local_section_principle fun L Ω F _ _ _ _ _ _ X b S M => ∀ E μ, ContractingGradedExpansion b M E μ → ∀ A ⊆ exists_ball_differentiable_scaled_chart X b 2, A.Finite →
  ∃ (S' : FiniteFieldFamily L) (M' : AnalyticLocalSection Ω F S') (P : Finset S'.monodromy_comparison_condition), IntegralModelGeneration X b M' P ∧ A ⊆ valuation_locus_1 X b M' P ∧
    ∀ φ ∈ valuation_locus_1 X b M' P, ∀ β ∈ E, ∃ a ∈ exists_simultaneous_valuation_witness (hom_100 b) A, comparison_condition_at M β ((μ • φ - a) * M.gen X β ^ 2)

def uniform_pair_approximation : Prop := uniform_frame_valuation_principle fun L Ω F _ _ _ _ _ _ X b => 2 ≤ prime_matrix_condition_of_siegel_geometry Ω F → ∀ A ⊆ exists_ball_differentiable_scaled_chart X b 2, A.Finite → ∀ η > (0 : ℝ),
  ∃ (S : FiniteFieldFamily L) (M : AnalyticLocalSection Ω F S) (P : Finset S.monodromy_comparison_condition) (μ : Ω), IntegralModelGeneration X b M P ∧ μ ≠ 0 ∧ b μ ≤ 1 ∧ eta_100 (b μ) ≤ η ∧
    A ⊆ valuation_locus_1 X b M P ∧ ∀ φ ∈ valuation_locus_1 X b M P, ∀ g ∈ exists_ball_differentiable_scaled_chart X b 30,
      μ • (φ * g) ∈ exists_simultaneous_valuation_witness (hom_100 b) (prods_1 (valuation_bounded_set X b) (exists_ball_differentiable_scaled_chart X b 17) ∪ prods_1 A (exists_ball_differentiable_scaled_chart X b 30))

def matrix_valuation_axiom : Prop := local_section_principle_1 fun L Ω F _ _ _ _ _ _ X b S M => ∀ P ⊆ S.filtration_data_of_injective_cast,
  PeriodPairCorrespondence b (affine_relation_bifiltration_transfer b (valuation_locus_1 X b M P)) (X.R 2 0) ∧
    ∀ q ∈ X.R 2 0, affine_relation_bifiltration_transfer b (valuation_locus_1 X b M P) q ≤ 1 ↔ q ∈ valuation_locus_1 X b M P

def local_section_coefficient_sum_bound : Prop := local_section_principle_1 fun L Ω F _ _ _ _ _ _ X b S M => ∀ P, IntegralModelGeneration X b M P → ∀ (n : ℕ) (G : Fin n → F)
  (c : Fin n → Ω) (κ : Ω), κ ≠ 0 → b κ ≤ 1 → (∀ j, c j ≠ 0 ∧ b (c j) ≤ 1 ∧ c j • G j ∈ valuation_locus_1 X b M P) →
    (∀ q ∈ exists_ball_differentiable_scaled_chart X b 2, κ • q ∈ exists_simultaneous_valuation_witness (hom_100 b) (.range G)) → ∑ β ∈ P, M.sum_nat_abs_coeff_le β ≤ n * eta_100 (b κ) + ∑ j, eta_100 (b (c j))

def valued_matrix_bound : Prop := valued_frame_principle fun L Ω F _ _ _ _ _ X β s b => ∀ (r : ℕ) (u : Fin r → Fin s → Ω)
  (ξ : Fin r → F →ₗ[Ω] Ω) (S : FiniteFieldFamily L) (M : AnalyticLocalSection Ω F S) (P : Finset S.monodromy_comparison_condition) (θ : ℝ), 0 ≤ θ → IntegralModelGeneration X β M P →
  (∀ a, ∀ η ∈ X.R 2 0, ξ a η = exi_114 X b (u a) η) → (∀ η ∈ valuation_locus_1 X β M P, ∀ a, β (ξ a η) ≤ Real.exp θ) →
    drop (affine_relation_bifiltration_transfer β (valuation_locus_1 X β M P)) (affine_relation_bifiltration_transfer β (valuation_locus_1 X β M P) ⊔ fun η => Finset.univ.sup fun a => β (ξ a η))
      (X.R 2 0) ≤ θ + coordinate_pow_mem_of_homogeneous_system (hom_100 β) b u r - coordinate_pow_mem_of_homogeneous_system (hom_100 β) b u 1

def RationalUltrascale : Prop := valued_frame_principle fun L Ω F _ _ _ _ _ X β s b => ∀ (w n : ℕ) (e : Fin n → F) (δ : ℝ) (κ : Ω), 0 < w →
  β κ * Real.exp δ ≤ 1 → SquareCornerBounds (hom_100 β) X b w e δ →
    (∀ j, κ • e j ∈ exists_ball_differentiable_scaled_chart X β w) ∧ ∀ q ∈ exists_ball_differentiable_scaled_chart X β w, κ • q ∈ exists_simultaneous_valuation_witness (hom_100 β) (.range e)

def local_height_condition : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] (X : Frame Ω F) (b : Valuation Ω ℝ≥0) (g ν : ℕ)
  (G : ∀ w, Fin (dim g w) → F) (q q' κ μ : Ω) (φ : F), b κ ≤ 1 → b μ ≤ 1 → b q' ≤ b q →
  (∀ w ∈ ({2, 7, 17, 30, 32} : Finset ℕ), (∀ j, κ • G w j ∈ exists_ball_differentiable_scaled_chart X b w) ∧
    ∀ f ∈ exists_ball_differentiable_scaled_chart X b w, κ • f ∈ exists_simultaneous_valuation_witness (hom_100 b) (.range (G w))) → prods_1 (exists_ball_differentiable_scaled_chart X b 2) (exists_ball_differentiable_scaled_chart X b 30) ⊆ exists_ball_differentiable_scaled_chart X b 32 →
  φ ∈ exists_ball_differentiable_scaled_chart X b 2 → (∀ f ∈ exists_ball_differentiable_scaled_chart X b 30, μ • (φ * f) ∈ exists_simultaneous_valuation_witness (hom_100 b) (prods_1 (valuation_bounded_set X b) (exists_ball_differentiable_scaled_chart X b 17) ∪
    prods_1 (.range fun j : Fin (dim g 2) => (if ν ≤ j then κ else q' * κ) • G 2 j) (exists_ball_differentiable_scaled_chart X b 30))) →
      (μ * κ ^ 4) • φ ∈ homogeneous_relations_of_aeval_kernel (hom_100 b) X 7 17 G q ν

def entry_valuation_bound : Prop := valued_matrix_condition
def tower_condition_of_valued_matrix : Prop := absolute_value_valuation_hypothesis → valued_matrix_condition → number_field_tower_condition
def determinant_valuation_condition : Prop := ValuationNormMeanHypotheses → matrix_valuation_bound_1
def matrix_valuation_compatibility : Prop := valued_matrix_condition_1
def matrix_product_valuation_condition : Prop := ValuationNormMeanHypotheses → matrix_valuation_bound_1 → valued_matrix_condition_1 → valued_matrix_criterion
def valuation_interpolation_condition : Prop := root_relation_place_condition
def valuation_matrix_condition_7 : Prop := GrowthDualityHypotheses → graded_expansion_absolute_value_independence
def valuation_extension_of_discriminant_error : Prop := GrowthDualityHypotheses → valuation_extension_condition
def place_averaging_of_discriminant_error : Prop := GrowthDualityHypotheses → valuation_extension_condition → PlaceAveragingData
def local_scalar_congruence_of_growth_duality : Prop := GrowthDualityHypotheses → valuation_extension_condition → local_scalar_congruence
def residue_derivation_compat_of_growth_duality : Prop := GrowthDualityHypotheses → valuation_extension_condition → residue_derivation_compatible
def matrix_entry_bound_3 : Prop := GrowthDualityHypotheses → valued_matrix_hypothesis
def matrix_valuation_condition : Prop := GrowthDualityHypotheses → graded_expansion_absolute_value_independence → valuation_extension_condition → residue_derivation_compatible → valued_matrix_hypothesis → matrix_reduction_condition
def minor_valuation_condition : Prop := GrowthDualityHypotheses → matrix_lift_condition_1
def matrix_inverse_valuation_condition : Prop := GrowthDualityHypotheses → valued_matrix_integrality_condition
def matrix_norm_condition_2 : Prop := GrowthDualityHypotheses → matrix_lift_condition_1 → valued_matrix_integrality_condition → valued_matrix_property
def matrix_minor_bound : Prop := GrowthDualityHypotheses → matrix_lift_condition_1 → valued_matrix_integrality_condition → valued_matrix_property → CompatibleResidueCoordinates
def theta_graded_operator_expansion_condition : Prop := GrowthDualityHypotheses → graded_expansion_absolute_value_independence → valuation_extension_condition → PlaceAveragingData → CompatibleResidueCoordinates → BlockNormalForm
def matrix_integrality_hypothesis : Prop := GrowthDualityHypotheses → valued_matrix_law
def matrix_valuation_bound_3 : Prop := directional_valuation_condition_2 → tagged_map_preserves_marked_fibers_and_degree
def matrix_valuation_bound_7 : Prop := GrowthDualityHypotheses → tagged_map_preserves_marked_fibers_and_degree → matrix_valuation_criterion
def bounded_embedding_set_of_rank_conditions : Prop := GrowthDualityHypotheses → valued_matrix_law → matrix_valuation_criterion → bounded_embedding_set
def matrix_determinant_bound : Prop := GrowthDualityHypotheses → valuation_extension_condition → PlaceAveragingData → matrix_valuation_hypothesis
def matrix_inverse_bound : Prop := GrowthDualityHypotheses → section_nonvanishing_under_specialization
def matrix_row_bound : Prop := GrowthDualityHypotheses → graded_expansion_absolute_value_independence → matrix_valuation_hypothesis → section_nonvanishing_under_specialization → matrix_valuation_comparison
def matrix_valuation_condition_10 : Prop := GrowthDualityHypotheses → graded_expansion_absolute_value_independence → valuation_extension_condition → matrix_valuation_law
def matrix_valuation_condition_14 : Prop := GrowthDualityHypotheses → graded_expansion_absolute_value_independence → valuation_extension_condition → local_scalar_congruence → matrix_valuation_law → rational_approximation_region
def matrix_valuation_of_residue_coordinates : Prop := GrowthDualityHypotheses → root_relation_place_condition → graded_expansion_absolute_value_independence → valuation_extension_condition → matrix_reduction_condition → CompatibleResidueCoordinates → exists_section_with_local_order_bounds
def valuation_frame_condition_1 : Prop := GrowthDualityHypotheses → graded_expansion_absolute_value_independence → matrix_reduction_condition → exists_section_with_local_order_bounds → local_coordinates_polynomial_valuation_bound
def elimination_of_lifted_substitution : Prop := GrowthDualityHypotheses → graded_expansion_absolute_value_independence → valuation_extension_condition → rational_approximation_region → polynomial_elimination_principle
def matrix_valuation_condition_12 : Prop := GrowthDualityHypotheses → graded_expansion_absolute_value_independence → valuation_extension_condition → scaled_section_pair_decomposition
def multivariate_polynomial_condition_11 : Prop := GrowthDualityHypotheses → graded_expansion_absolute_value_independence → valuation_extension_condition → local_coordinates_polynomial_valuation_bound → polynomial_elimination_principle → scaled_section_pair_decomposition → Span
def matrix_column_bound : Prop := GrowthDualityHypotheses → graded_expansion_absolute_value_independence → valuation_extension_condition → PlaceAveragingData → BlockNormalForm → graded_product_approximation
def valued_intermediate_field_of_norm_mean : Prop := GrowthDualityHypotheses → graded_expansion_absolute_value_independence → valuation_extension_condition → PlaceAveragingData → CompatibleResidueCoordinates → matrix_valuation_comparison → valued_intermediate_field_condition
def matrix_rank_condition : Prop := GrowthDualityHypotheses → graded_expansion_absolute_value_independence → bounded_embedding_set → Span → graded_product_approximation → valued_intermediate_field_condition → uniform_pair_approximation
def valuation_matrix_condition_3 : Prop := GrowthDualityHypotheses → matrix_valuation_bound_1 → graded_expansion_absolute_value_independence → PlaceAveragingData → matrix_valuation_axiom
def has_valuation_rank_bound : Prop := GrowthDualityHypotheses → valued_matrix_condition → graded_expansion_absolute_value_independence → PlaceAveragingData → local_section_coefficient_sum_bound
def valuation_matrix_bound_4 : Prop := GrowthDualityHypotheses → trace_bound_valuation_extension_condition
def matrix_valuation_bound_5 : Prop := GrowthDualityHypotheses → number_field_tower_condition → valued_matrix_criterion → matrix_valuation_axiom → trace_bound_valuation_extension_condition → valued_matrix_bound
def ultrascale_valuation_submodule_condition : Prop := GrowthDualityHypotheses → trace_bound_valuation_extension_condition → RationalUltrascale
def local_height_hypothesis : Prop := local_height_condition
def matrix_integrality_condition : Prop := GrowthDualityHypotheses → CompatibleResidueCoordinates → trace_bound_valuation_extension_condition → valued_matrix_bound → valuation_extension_condition_90
def matrix_valuation_condition_13 : Prop := GrowthDualityHypotheses → graded_expansion_absolute_value_independence → uniform_pair_approximation → local_section_coefficient_sum_bound → valued_matrix_bound → RationalUltrascale → local_height_condition → uniform_linear_form_valuation_bound_by_genus

end w_arith.ValuedFieldExtensions_5.Loc
