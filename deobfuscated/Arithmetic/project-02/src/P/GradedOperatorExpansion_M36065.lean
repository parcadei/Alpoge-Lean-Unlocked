import P.HomogeneousEliminationData_M14928

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights

open Module
open scoped NNReal Classical

def dedekind_height_condition_12 : Prop := local_section_principle_1 fun _ _ F _ _ _ _ _ _ _ _ S M => ∀ (β γ : S.monodromy_comparison_condition) (Z : Finset S.monodromy_comparison_condition), γ ≠ β →
  γ ≠ S.adj_100 β → ∃ a : F, (∀ i, M.v i a ≤ 1) ∧ (∀ δ, δ ∈ S.filtration_data_of_injective_cast ∨ δ ∈ Z ∨ δ = β ∨ δ = γ → a ∈ M.Pol_101 δ) ∧
    β.2.val (M.red β.1 a) = 0 ∧ γ.2.val (M.red γ.1 a) = 1

def finite_place_condition_23 : Prop := local_section_principle_1 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ (S' : FiniteFieldFamily L) (M' : AnalyticLocalSection Ω F S'), LocalSectionSlopeCondition b M' →
  ∀ π : S.ι ≃ S'.ι, (∀ i, M'.v (π i) = M.v i) → ∃ I : S.OrderedFamilyIso S', I.π = π ∧
    (∀ i f, M.v i f ≤ 1 → M'.red (I.π i) f = I.φ i (M.red i f)) ∧ ∃ e : S.monodromy_comparison_condition ≃ S'.monodromy_comparison_condition, ⇑e = I.exists_integral_commutator_expansion ∧ M.ValuedEmbeddingAgreement M' e

def arithmetic_chart_valuation_condition : Prop := local_section_principle_1 fun L Ω F _ _ _ _ _ _ _ b _ M => ∀ (S' : FiniteFieldFamily L) (M' : AnalyticLocalSection Ω F S'), LocalSectionSlopeCondition b M' →
  ∀ e, M.ValuedEmbeddingAgreement M' e → ∀ x, ∃ γ, M.Over x γ ∧ M'.Over x (e γ)

def rational_exponent_condition : Prop := local_section_principle_1 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ (S' : FiniteFieldFamily L) (M' : AnalyticLocalSection Ω F S'), LocalSectionSlopeCondition b M' →
  ∀ e, M.ValuedEmbeddingAgreement M' e → ∀ β, (∀ x, M'.Over x (e β) ↔ M.Over x β) ∧ e (S.adj_100 β) = S'.adj_100 (e β) ∧ M'.sum_nat_abs_coeff_le (e β) = M.sum_nat_abs_coeff_le β

def discriminant_error_bound : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [IsCurveFunctionField L K] (T : K),
  IntermediateField.adjoin L {T} = ⊤ → ∃ pt : Option L → Place_1 L K, CoordinateDerivationData T pt

def relative_valuation_condition_1 : Prop := local_section_principle_1 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ β c m, c ≠ 0 → M.AdjointInvariantProjector b β c → M.monodromy_valuation_condition_2 b β c m →
  (∀ a ∈ M.Pol_101 β, m (a - algebraMap Ω F (algebraMap L Ω (β.2.val (M.red β.1 a)))) < 1) ∧ (∀ i, m ≠ M.v i) ∧
  (∀ γ c', c' ≠ 0 → M.AdjointInvariantProjector b γ c' → M.monodromy_valuation_condition_2 b γ c' m → γ = β ∨ γ = S.adj_100 β) ∧
  (β ∈ S.filtration_data_of_injective_cast → eta_100 (m (M.par (S.adj_100 β))) = M.sum_nat_abs_coeff_le β - eta_100 (b c))

def valued_extension_hypothesis_5 : Prop := local_section_principle_1 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ β ∈ S.filtration_data_of_injective_cast, ∀ c, M.AdjointInvariantProjector b β c →
  ∃ C : CutOutInWeight_1 L Ω F, ValuedChartConditions b M β c C

def fiber_order_sum_eq_reduced_orders : Prop := local_section_principle_1 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ β ∈ S.filtration_data_of_injective_cast, ∀ c (C : CutOutInWeight_1 L Ω F),
  ValuedChartConditions b M β c C → ∀ l a (e e₁ e₂ : Ω), C.m (e • a) = 1 → M.v β.1 (e₁ • a) = 1 → M.v (S.adj_100 β).1 (e₂ • a) = 1 →
    ∑ᶠ (x) (_ : M.Over x β ∧ C.τ x = l), x.valuation_pow_degree_le_of_total_degree_le a = (C.pt l).valuation_pow_degree_le_of_total_degree_le (C.red (e • a)) +
      (if l = none then β.2.valuation_pow_degree_le_of_total_degree_le (M.red β.1 (e₁ • a)) else 0) +
      if l = some 0 then (S.adj_100 β).2.valuation_pow_degree_le_of_total_degree_le (M.red (S.adj_100 β).1 (e₂ • a)) else 0

def local_extension_condition : Prop := local_section_principle_1 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ β ∈ S.filtration_data_of_injective_cast, ∀ c (C : CutOutInWeight_1 L Ω F),
  ValuedChartConditions b M β c C → ∀ w : Valuation F ℝ≥0, (∀ e, w (algebraMap Ω F e) = b e) → (∀ a ∈ M.Pol_101 β, w a ≤ 1) →
    ∃ l, ∀ a, (∀ x, M.Over x β → C.τ x = l → x.finrank_le_sum_local_contributions 0 a) → C.m a ≤ 1 → (l = none → M.v β.1 a ≤ 1) →
      (l = some 0 → M.v (S.adj_100 β).1 a ≤ 1) → w a ≤ 1

def local_section_valuation_le_one : Prop := local_section_principle_1 fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ β ∈ S.filtration_data_of_injective_cast, ∀ c m, M.AdjointInvariantProjector b β c → M.monodromy_valuation_condition_2 b β c m →
  ∀ w : Valuation F ℝ≥0, (∀ e, w (algebraMap Ω F e) = b e) → (∀ a ∈ M.Pol_101 β, w a ≤ 1) → b c < w (M.par β) →
    ∀ a, (∀ x, M.Over x β → b c < b (x.val (M.par β)) → x.finrank_le_sum_local_contributions 0 a) → m a ≤ 1 → M.v β.1 a ≤ 1 → w a ≤ 1

def valued_extension_conclusion : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra Ω F] (S : FiniteFieldFamily L)
  (E : Finset S.monodromy_comparison_condition) (C : E → CutOutInWeight_1 L Ω F), S.admissible_finite_set E → Nonempty (S.FinitaryPlaceInvolution C)

def relative_field_condition_2 : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (S : FiniteFieldFamily L)
  (E : Finset S.monodromy_comparison_condition) (C : E → CutOutInWeight_1 L Ω F), S.admissible_finite_set E → ∀ (I : S.FinitaryPlaceInvolution C) (M : AnalyticLocalSection Ω F S), ∃ sp p, PlacePreservationConditions M I sp p

def analytic_section_property_2 (r : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
    (_ : Valuation Ω ℝ≥0) (S : FiniteFieldFamily L), AnalyticLocalSection Ω F S → Prop) : Prop :=
  local_section_principle_1 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ (E : Finset S.monodromy_comparison_condition) (c : S.monodromy_comparison_condition → Ω) (C : E → CutOutInWeight_1 L Ω F) (I : S.FinitaryPlaceInvolution C) sp p,
    S.admissible_finite_set E → (∀ e : E, ValuedChartConditions b M e.1 (c e.1) (C e)) → PlacePreservationConditions M I sp p → r L Ω F b I.induced_field_family (M.section_of_specialization I sp p)

def relative_place_hypothesis : Prop := analytic_section_property_2 fun _ _ _ _ _ _ _ _ b _ M => CompatibleValuationReductions b M.toResidueValuationFamily ∧ M.valuation_tuple_compatibility b
def relative_valuation_estimate : Prop := analytic_section_property_2 fun _ _ _ _ _ _ _ _ _ _ M => M.ApproximateInvariantBounds
def valued_field_comparison : Prop := analytic_section_property_2 fun _ _ _ _ _ _ _ _ b _ M => M.HomogeneousEliminationData b

def exists_tagged_extension_with_slope : Prop := local_section_principle_1 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ (E : Finset S.monodromy_comparison_condition) (c : S.monodromy_comparison_condition → Ω), S.admissible_finite_set E →
  (∀ β ∈ E, M.AdjointInvariantProjector b β (c β)) → ∃ (S' : FiniteFieldFamily L) (M' : AnalyticLocalSection Ω F S') (e : M.TaggedMatrixPreservation M') (new : S.monodromy_comparison_condition → S'.ι),
    LocalSectionSlopeCondition b M' ∧ TaggedIndexExtension e E new ∧ ∀ β ∈ E, M.monodromy_valuation_condition_2 b β (c β) (M'.v (new β))

def valued_extension_parameter_condition : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra Ω F] (S S' : FiniteFieldFamily L)
  (M : AnalyticLocalSection Ω F S) (M' : AnalyticLocalSection Ω F S') (e : M.TaggedMatrixPreservation M') E new, S.admissible_finite_set E → TaggedIndexExtension e E new →
    (∀ i, S'.d (e.ι i) = S.d i) ∧ S'.n = S.n + E.card ∧ ∀ β ∈ E, S'.d (new β) = 0 ∧
      ∀ γ ∈ S'.filtration_data_of_injective_cast, γ.1 = new β ↔ γ = S'.adj_100 (e.up β) ∨ γ = S'.adj_100 (e.up (S.adj_100 β))

def local_restriction_condition : Prop := local_section_principle_1 fun _ Ω _ _ _ _ _ _ _ _ _ S M => ∀ β ∈ S.filtration_data_of_injective_cast, S.val (S.adj_100 β).1 ≤ 2 →
  ∀ a (c c' : Ω), M.v β.1 (c • a) = 1 → M.v (S.nonproportional_of_distinct_unit_residues β).1 (c' • a) = 1 →
    ∑ᶠ (x) (_ : M.DirectionalValuationData (S.adj_100 β).1 x), x.valuation_pow_degree_le_of_total_degree_le a = β.2.valuation_pow_degree_le_of_total_degree_le (M.red β.1 (c • a)) +
      if S.nonproportional_of_distinct_unit_residues β ≠ β then (S.nonproportional_of_distinct_unit_residues β).2.valuation_pow_degree_le_of_total_degree_le (M.red (S.nonproportional_of_distinct_unit_residues β).1 (c' • a)) else 0

def infinite_place_condition_5 : Prop := local_section_principle_1 fun _ _ _ _ _ _ _ _ _ _ _ S M => ∀ β ∈ S.filtration_data_of_injective_cast, S.val (S.adj_100 β).1 ≤ 2 → ∀ a,
  (∀ x, M.DirectionalValuationData (S.adj_100 β).1 x → x.finrank_le_sum_local_contributions 0 a) → M.v β.1 a ≤ 1 → M.v (S.nonproportional_of_distinct_unit_residues β).1 a ≤ 1 →
    ∀ γ : S.monodromy_comparison_condition, γ.1 = (S.adj_100 β).1 → a ∈ M.Pol_101 γ

def local_lifting_condition : Prop := local_section_principle_1 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ β ∈ S.filtration_data_of_injective_cast,
  (prime_matrix_condition_of_siegel_geometry L (S.K (S.adj_100 β).1) = 0 → ∃ p, M.polynomial_direction_condition_1 β p) ∧
    ∀ s s' : Ω, s ≠ 0 → s' ≠ 0 → ∃ G : F, M.v β.1 G = b s ∧ M.v (S.adj_100 β).1 G = b s'

def regular_place_condition : Prop := local_section_principle_1 fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ β ∈ S.filtration_data_of_injective_cast, S.val (S.adj_100 β).1 = 2 →
  (S.nonproportional_of_distinct_unit_residues β).1 ≠ β.1 → ∃ (s : S.ι → Ω) (G : S.monodromy_comparison_condition → F), (∀ i, s i ≠ 0) ∧ s β.1 = 1 ∧
    eta_100 (b (s (S.nonproportional_of_distinct_unit_residues β).1)) = -M.value_direct_sum_ge_log_card β ∧ (∀ γ ∈ S.filtration_data_of_injective_cast, G (S.adj_100 γ) = G γ ∧ M.v γ.1 (G γ) = b (s γ.1)) ∧
    (∀ x, (M.Over x β → x.valuation_pow_degree_le_of_total_degree_le (G β) = 0) ∧ (M.Over x (S.nonproportional_of_distinct_unit_residues β) → x.valuation_pow_degree_le_of_total_degree_le (G (S.nonproportional_of_distinct_unit_residues β)) = 0)) ∧
    β.2.valuation_pow_degree_le_of_total_degree_le (M.disjoint_average_norm_dist_bounds s G β) = -1 ∧ (S.adj_100 β).2.valuation_pow_degree_le_of_total_degree_le (M.disjoint_average_norm_dist_bounds s G (S.adj_100 β)) = 1 ∧
    (S.adj_100 (S.nonproportional_of_distinct_unit_residues β)).2.valuation_pow_degree_le_of_total_degree_le (M.disjoint_average_norm_dist_bounds s G (S.adj_100 (S.nonproportional_of_distinct_unit_residues β))) = -1 ∧ (S.nonproportional_of_distinct_unit_residues β).2.valuation_pow_degree_le_of_total_degree_le (M.disjoint_average_norm_dist_bounds s G (S.nonproportional_of_distinct_unit_residues β)) = 1

def singular_place_condition : Prop := local_section_principle_1 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ β ∈ S.filtration_data_of_injective_cast, S.val (S.adj_100 β).1 = 2 →
  prime_matrix_condition_of_siegel_geometry L (S.K (S.adj_100 β).1) = 0 → (S.nonproportional_of_distinct_unit_residues β).1 ≠ β.1 → ∃ (p p' : F) (c : Ω), M.polynomial_direction_condition_1 β p ∧ M.polynomial_direction_condition_1 (S.nonproportional_of_distinct_unit_residues β) p' ∧
    c ≠ 0 ∧ eta_100 (b c) = M.value_direct_sum_ge_log_card β ∧ p * p' = algebraMap Ω F c

def rational_place_condition_1 : Prop := local_section_principle_1 fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ T, S.LowValenceSubset T → ∃ p : S.monodromy_comparison_condition → F,
  ∀ β ∈ S.filtration_data_of_injective_cast, (S.adj_100 β).1 ∈ T → M.polynomial_direction_condition_1 β (p β) ∧ (S.nonproportional_of_distinct_unit_residues β ≠ β → ∃ c, c ≠ 0 ∧ b c < 1 ∧ eta_100 (b c) = M.value_direct_sum_ge_log_card β ∧
    p β * p (S.nonproportional_of_distinct_unit_residues β) = algebraMap Ω F c)

def geometric_place_condition : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra Ω F] (S : FiniteFieldFamily L) (T : Set S.ι),
  S.LowValenceSubset T → ∃ D : S.FinitePlacePairing T, (∀ i ∈ T, ∃ β, (S.adj_100 (S.uniform_test_estimate T β)).1 = i) ∧ ∀ M : AnalyticLocalSection Ω F S, ∃ sp, ∀ p β x,
    (M.exists_real_invertible_intertwiner D sp p).Over x β ↔
      if (S.adj_100 (S.uniform_test_estimate T β)).1 ∈ T then M.DirectionalValuationData (S.adj_100 (S.uniform_test_estimate T β)).1 x else M.Over x (S.uniform_test_estimate T β)

def closed_place_condition : Prop := local_section_principle_1 fun _ _ _ _ _ _ _ _ _ _ b S M => ∀ T (D : S.FinitePlacePairing T) sp p, S.LowValenceSubset T →
  (∀ i ∈ T, ∃ β, (S.adj_100 (S.uniform_test_estimate T β)).1 = i) → (∀ β x, (M.exists_real_invertible_intertwiner D sp p).Over x β ↔
    if (S.adj_100 (S.uniform_test_estimate T β)).1 ∈ T then M.DirectionalValuationData (S.adj_100 (S.uniform_test_estimate T β)).1 x else M.Over x (S.uniform_test_estimate T β)) →
      (M.exists_real_invertible_intertwiner D sp p).ApproximateInvariantBounds ∧ (M.exists_real_invertible_intertwiner D sp p).valuation_tuple_compatibility b

def field_extension_and_tuple_algebraicity : Prop := local_section_principle_1 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ T, S.LowValenceSubset T →
  ∃ (S' : FiniteFieldFamily L) (M' : AnalyticLocalSection Ω F S') (e : M'.TaggedMatrixPreservation M), LocalSectionSlopeCondition b M' ∧ (∀ i, i ∉ T ↔ ∃ i', e.ι i' = i) ∧
    S'.n + T.ncard = S.n ∧ (∀ β, e.up (S'.adj_100 β) = S.next T (e.up β)) ∧
    ∀ β ∈ S'.filtration_data_of_injective_cast, M'.sum_nat_abs_coeff_le β = if (S.adj_100 (e.up β)).1 ∈ T then M.value_direct_sum_ge_log_card (e.up β) else M.sum_nat_abs_coeff_le (e.up β)

def GradedOperatorExpansion : Prop := local_section_principle_1 fun _ _ _ _ _ _ _ _ _ _ b S M => ∀ β ∈ S.filtration_data_of_injective_cast,
  (∃ c, c ≠ 0 ∧ 2 * eta_100 (b c) = M.sum_nat_abs_coeff_le β) ∧ (∀ c, c ≠ 0 → 2 * eta_100 (b c) = M.sum_nat_abs_coeff_le β → M.AdjointInvariantProjector b β c) ∧
  (∀ m m', M.monodromy_valuation_condition_1 b β m → M.monodromy_valuation_condition_1 b β m' → m = m') ∧ ∀ m, M.monodromy_valuation_condition_1 b β m → M.monodromy_valuation_condition_1 b (S.adj_100 β) m

def mem_valuation_relation_of_basis_power : Prop := local_section_principle_1 fun L _ _ _ _ _ _ _ _ _ b S M => ∀ j, SmallRangeSequence L b j → M.PositiveTraceInvolution j →
  ∃ (π : Equiv.Perm S.ι) (ρ : Equiv.Perm S.monodromy_comparison_condition), (∀ i, S.d (π i) = S.d i ∧ ∀ f, M.v (π i) (j.σ f) = M.v i f) ∧
    ∀ β, (ρ β).1 = π β.1 ∧ ρ (S.adj_100 β) = S.adj_100 (ρ β) ∧
      (β ∈ S.filtration_data_of_injective_cast → ∀ m m', M.monodromy_valuation_condition_1 b β m → M.monodromy_valuation_condition_1 b (ρ β) m' → ∀ f, m' (j.σ f) = m f)

def local_comparison_condition_2 : Prop := local_section_principle_1 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ q : ℤ → Prop,
  ∃ (E : Finset S.monodromy_comparison_condition) (S' : FiniteFieldFamily L) (M' : AnalyticLocalSection Ω F S') (e : M.TaggedMatrixPreservation M') (new : S.monodromy_comparison_condition → S'.ι), S.admissible_finite_set E ∧
    (∀ β ∈ S.filtration_data_of_injective_cast, β ∈ E ∨ S.adj_100 β ∈ E ↔ q (S.d β.1) ∧ q (S.d (S.adj_100 β).1)) ∧ LocalSectionSlopeCondition b M' ∧ TaggedIndexExtension e E new ∧
      ∀ j, SmallRangeSequence L b j → M.PositiveTraceInvolution j → M'.PositiveTraceInvolution j

def Count_1 : Prop := ∀ (L : Type) [Field L] (S : FiniteFieldFamily L) (E : Finset S.monodromy_comparison_condition), S.LocalSiegelChart → S.degree_nonneg_and_genus_zero_of_degree_zero → 0 < ∑ i, S.d i →
  S.admissible_finite_set E → E.Nonempty → (∀ β ∈ E, S.d β.1 = 0 ∧ S.d (S.adj_100 β).1 = 0) →
    E.card < {i | ∃ β : S.monodromy_comparison_condition, β.1 = i ∧ (β ∈ E ∨ S.adj_100 β ∈ E)}.ncard

def directional_order_condition : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra Ω F] (S S' : FiniteFieldFamily L)
  (M : AnalyticLocalSection Ω F S) (M' : AnalyticLocalSection Ω F S') (e : M.TaggedMatrixPreservation M') E new, S.admissible_finite_set E → TaggedIndexExtension e E new → S.degree_nonneg_and_genus_zero_of_degree_zero →
    (∀ β ∈ S.filtration_data_of_injective_cast, β ∈ E ∨ S.adj_100 β ∈ E ↔ S.d β.1 = 0 ∧ S.d (S.adj_100 β).1 = 0) →
      S'.LowValenceSubset (e.ι '' {i | ∃ β : S.monodromy_comparison_condition, β.1 = i ∧ (β ∈ E ∨ S.adj_100 β ∈ E)})

def unramified_place_condition : Prop := local_section_principle fun L Ω F _ _ _ _ _ _ _ b S M => ¬S.degree_nonneg_and_genus_zero_of_degree_zero →
  ∃ (S' : FiniteFieldFamily L) (M' : AnalyticLocalSection Ω F S'), LocalSectionSlopeCondition b M' ∧ S'.n < S.n ∧ ∀ j, SmallRangeSequence L b j → M.PositiveTraceInvolution j → M'.PositiveTraceInvolution j

def ramified_place_condition : Prop := local_section_principle fun L Ω F _ _ _ _ _ _ _ b S M => S.degree_nonneg_and_genus_zero_of_degree_zero →
  (∃ β ∈ S.filtration_data_of_injective_cast, S.d β.1 = 0 ∧ S.d (S.adj_100 β).1 = 0) →
  ∃ (S' : FiniteFieldFamily L) (M' : AnalyticLocalSection Ω F S'), LocalSectionSlopeCondition b M' ∧ S'.n < S.n ∧ ∀ j, SmallRangeSequence L b j → M.PositiveTraceInvolution j → M'.PositiveTraceInvolution j

def phase_polynomial_compatibility : Prop := local_section_principle_1 fun L Ω F _ _ _ _ _ _ _ b S M => S.valuative_submodule_condition → ∀ β ∈ S.level_seven_fiber_relations, ∀ η > 0,
  ∃ (S' : FiniteFieldFamily L) (M' : AnalyticLocalSection Ω F S'), LocalSectionSlopeCondition b M' ∧ ∃ β' ∈ S'.filtration_data_of_injective_cast, M'.v β'.1 = M.v β.1 ∧
    (∀ a, β'.2.valuation_pow_degree_le_of_total_degree_le (M'.red β'.1 a) = β.2.valuation_pow_degree_le_of_total_degree_le (M.red β.1 a)) ∧ M.value_direct_sum_ge_log_card β - η ≤ M'.sum_nat_abs_coeff_le β' ∧ M'.sum_nat_abs_coeff_le β' ≤ M.value_direct_sum_ge_log_card β

def dedekind_height_of_bounded_interpolation : Prop := Ground_1 → CoordinateFrameHypotheses → DifferentialExactnessHypotheses → dedekind_height_condition_12
def split_place_condition : Prop := Ground_1 → CoordinateFrameHypotheses → finite_place_condition_23
def binary_rational_region_reduction : Prop := Ground_1 → CoordinateFrameHypotheses → DifferentialExactnessHypotheses → arithmetic_chart_valuation_condition
def ring_structure_condition : Prop := Ground_1 → CoordinateFrameHypotheses → dedekind_height_condition_12 → arithmetic_chart_valuation_condition → rational_exponent_condition
def polynomial_field_hypothesis : Prop := Ground_1 → CoordinateFrameHypotheses → finite_place_condition_23 → rational_exponent_condition → witt_certificate_of_residue_basis_lifts
def archimedean_place_condition_1 : Prop := Bou_101 → discriminant_error_bound
def inert_place_condition : Prop := Ground_1 → CoordinateFrameHypotheses → dedekind_height_condition_12 → relative_valuation_condition_1
def local_place_condition_2 : Prop := Ground_1 → CoordinateFrameHypotheses → discriminant_error_bound → relative_valuation_condition_1 → valued_extension_hypothesis_5
def isolated_place_condition : Prop := Ground_1 → CoordinateFrameHypotheses → relative_valuation_condition_1 → fiber_order_sum_eq_reduced_orders
def marked_place_condition : Prop := Ground_1 → CoordinateFrameHypotheses → local_section_valuation_le_one
def exceptional_place_condition : Prop := Ground_1 → CoordinateFrameHypotheses → local_section_valuation_le_one → local_extension_condition
def generic_place_condition : Prop := valued_extension_conclusion
def local_place_condition : Prop := relative_field_condition_2
def global_place_condition_3 : Prop := Ground_1 → CoordinateFrameHypotheses → relative_valuation_condition_1 → local_extension_condition → relative_place_hypothesis
def valuation_restriction_condition_84 : Prop := Ground_1 → CoordinateFrameHypotheses → fiber_order_sum_eq_reduced_orders → relative_valuation_estimate
def place_extension_condition_1 : Prop := Ground_1 → CoordinateFrameHypotheses → valued_field_comparison
def base_place_condition : Prop := valued_extension_hypothesis_5 → valued_extension_conclusion → relative_field_condition_2 → relative_place_hypothesis → relative_valuation_estimate → valued_field_comparison → exists_tagged_extension_with_slope
def intermediate_field_valuation_condition_48 : Prop := directional_valuation_condition_2 → valued_extension_parameter_condition
def divisor_valuation_condition : Prop := Ground_1 → CoordinateFrameHypotheses → local_restriction_condition
def induced_place_condition : Prop := Ground_1 → CoordinateFrameHypotheses → infinite_place_condition_5
def extended_place_condition : Prop := Ground_1 → CoordinateFrameHypotheses → DifferentialExactnessHypotheses → local_lifting_condition
def restricted_place_condition : Prop := Ground_1 → CoordinateFrameHypotheses → local_lifting_condition → regular_place_condition
def compatible_place_condition : Prop := Ground_1 → CoordinateFrameHypotheses → DifferentialExactnessHypotheses → local_restriction_condition → regular_place_condition → singular_place_condition
def place_extension_condition_11 : Prop := Ground_1 → CoordinateFrameHypotheses → local_lifting_condition → singular_place_condition → rational_place_condition_1
def place_compatibility_condition : Prop := directional_valuation_condition_2 → geometric_place_condition
def normalized_place_condition_2 : Prop := Ground_1 → CoordinateFrameHypotheses → local_restriction_condition → infinite_place_condition_5 → closed_place_condition
def modular_independence_hypothesis : Prop := Ground_1 → CoordinateFrameHypotheses → rational_place_condition_1 → geometric_place_condition → closed_place_condition → field_extension_and_tuple_algebraicity
def principal_place_condition : Prop := Ground_1 → CoordinateFrameHypotheses → GradedOperatorExpansion
def effective_place_condition : Prop := Ground_1 → CoordinateFrameHypotheses → witt_certificate_of_residue_basis_lifts → relative_valuation_condition_1 → GradedOperatorExpansion → mem_valuation_relation_of_basis_power
def place_restriction_condition : Prop := exists_tagged_extension_with_slope → GradedOperatorExpansion → mem_valuation_relation_of_basis_power → local_comparison_condition_2
def intermediate_field_integrality_27 : Prop := directional_valuation_condition_2 → Count_1
def bounded_place_condition : Prop := directional_valuation_condition_2 → directional_order_condition
def residual_place_condition : Prop := CoordinateFrameHypotheses → presentation_parameter_condition → field_extension_and_tuple_algebraicity → mem_valuation_relation_of_basis_power → unramified_place_condition
def monodromy_valuation_condition : Prop := CoordinateFrameHypotheses → presentation_parameter_condition → valued_extension_parameter_condition → field_extension_and_tuple_algebraicity → mem_valuation_relation_of_basis_power → local_comparison_condition_2 → Count_1 → directional_order_condition → ramified_place_condition
def lang_silverman_bound_of_witt_and_ideal_data : Prop := CoordinateFrameHypotheses → simultaneous_model_existence_condition → valued_extension_parameter_condition → local_comparison_condition_2 → unramified_place_condition → ramified_place_condition → exists_integral_projective_local_section
def relative_place_condition : Prop := Ground_1 → CoordinateFrameHypotheses → relative_valuation_condition_1 → exists_tagged_extension_with_slope → valued_extension_parameter_condition → field_extension_and_tuple_algebraicity → phase_polynomial_compatibility
def valued_subfield_condition_4 : Prop := Ground_1 → CoordinateFrameHypotheses → DifferentialExactnessHypotheses → phase_polynomial_compatibility → binary_polynomial_rational_region

end w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights
