import P.HeightRatioLe_M34391

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.discriminant_error_bound

open Module IntermediateFieldIndependence_2 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false

def field_extension_element_predicate_principle (p : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω], Ω → Prop) : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t → p L Ω t

def DominatedFunctional : Prop := field_extension_element_predicate_principle fun L Ω _ _ _ t => ∀ (K : Type) [Field K] [Algebra Ω K] (V : ValuationSubring K),
  (Over L Ω V ↔ ∃ b : AbsoluteValueExtensionPoint L t, PolynomialTraceRealization b.1 V) ∧ ∀ b : AbsoluteValueExtensionPoint L t, PolynomialTraceRealization b.1 V →
    (∀ a, algebraMap Ω K a ∈ V) ∨ ∀ a, algebraMap Ω K a ∈ V ↔ b.1 a ≤ 1

def valuation_extension_condition_24 : Prop := universal_valuation_condition fun L Ω F _ _ _ _ _ b => ∀ V : ValuationSubring F,
  (∀ a, algebraMap Ω F a ∈ V ↔ b a ≤ 1) → (∀ f : F, ∃ c : Ω, c ≠ 0 ∧ c • f ∈ V) →
    ∃ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b c) ∧ ∀ f, (w f < 1 → f ∈ V) ∧ (f ∈ V → w f ≤ 1)

def ValuationRingParametrization : Prop := local_section_principle_1 fun L Ω F _ _ _ _ _ _ X b S M =>
  (∀ x : Place_1 Ω F, (∀ f, f ∈ induced_valuation_subring x b ↔ x.finrank_le_sum_local_contributions 0 f ∧ b (x.val f) ≤ 1) ∧ PolynomialTraceRealization b (induced_valuation_subring x b) ∧ PolynomialTraceRealization b x.R ∧
    ∀ β, M.Over x β → ∀ a ∈ M.Pol_101 β, a ∈ induced_valuation_subring x b ∧ a ∈ x.R) ∧
  ∀ β, (∀ f, f ∈ comparison_valuation_ring M β ↔ M.v β.1 f ≤ 1 ∧ β.2.finrank_le_sum_local_contributions 0 (M.red β.1 f)) ∧ PolynomialTraceRealization b (comparison_valuation_ring M β) ∧
    (∀ a, a ∈ M.Pol_101 β ↔ ∀ V, PolynomialTraceRealization b V → (∀ a' ∈ M.Pol_101 β, a' ∈ V) → a ∈ V) ∧
    ∀ a ∈ M.Pol_101 β, a ∈ comparison_valuation_ring M β ∧ M.ev (S.adj_100 β) a = M.ev β a ∧ (a⁻¹ ∈ comparison_valuation_ring M β → a⁻¹ ∈ M.Pol_101 β) ∧
      (M.ev β a ≠ 0 ↔ a ≠ 0 ∧ a⁻¹ ∈ M.Pol_101 β)

def valuation_tuple_compatibility : Prop := local_section_principle_1 fun L Ω F _ _ _ _ _ _ X b S M => ∀ V, PolynomialTraceRealization b V → ∃ β, ∀ a ∈ M.Pol_101 β, a ∈ V

def zero_set_valuation_restriction_condition : Prop := local_section_principle_1 fun L Ω F _ _ _ _ _ _ X b S M => ∀ G, CompatibleLocalFactors M G →
  (∀ x β, M.Over x β → height_ratio_le M G x = -x.valuation_pow_degree_le_of_total_degree_le (G β)) ∧ (∀ β : S.monodromy_comparison_condition, coordinate_divisor M G β.1 β.2 = -M.height_estimate_of_quartic_duplication Ω β (G β) ∧
    coordinate_divisor M G (S.adj_100 β).1 (S.adj_100 β).2 = -M.height_estimate_of_quartic_duplication Ω (S.adj_100 β) (G β) ∧
    coordinate_value_sup M G β.1 = M.v β.1 (G β) ∧ coordinate_value_sup M G (S.adj_100 β).1 = M.v (S.adj_100 β).1 (G β)) ∧ (∀ i, coordinate_value_sup M G i ≠ 0) ∧
  (∀ φ, φ ∈ valuation_admissible_set M G ↔ φ ∈ galois_double_theta_translate Ω (height_ratio_le M G) ∧ valuation_norm M G φ ≤ 1) ∧
  (∀ (c : Ω) φ, valuation_norm M G (c • φ) = b c * valuation_norm M G φ) ∧
  ∀ W : Submodule Ω F, Module.Finite Ω W → PeriodPairCorrespondence b (valuation_norm M G) W

def valuation_extension_hypothesis_2 : Prop := local_section_principle_1 fun L Ω F _ _ _ _ _ _ X b S M => ∀ G, CompatibleLocalFactors M G → (height_ratio_le M G).finrank_adjoin_le_card_of_galois_labels = ∑ i, valuation_exponent M G i ∧
  (∀ φ, φ ≠ 0 → ∀ i, {P | M.height_estimate_of_quartic_duplication Ω ⟨i, P⟩ (φ / G ⟨i, P⟩) ≠ 0}.Finite ∧ ∑ᶠ P, M.height_estimate_of_quartic_duplication Ω ⟨i, P⟩ (φ / G ⟨i, P⟩) = valuation_exponent M G i) ∧
  ∀ φ ∈ valuation_admissible_set M G, ∀ i, M.v i φ = coordinate_value_sup M G i → 0 ≤ valuation_exponent M G i

def valuation_restriction_hypothesis_1 : Prop := local_section_principle_1 fun L Ω F _ _ _ _ _ _ X b S M =>
  (∀ f, f ≠ 0 → CompatibleLocalFactors M (fun _ => f) ∧ height_ratio_le M (fun _ => f) = -hol_100 Ω f ∧ ∀ i, valuation_exponent M (fun _ => f) i = 0) ∧
  ∀ G, CompatibleLocalFactors M G → (∀ n : ℤ, CompatibleLocalFactors M (G ^ n) ∧ height_ratio_le M (G ^ n) = n • height_ratio_le M G ∧
      ∀ i, coordinate_divisor M (G ^ n) i = n • coordinate_divisor M G i ∧ valuation_exponent M (G ^ n) i = n * valuation_exponent M G i ∧ coordinate_value_sup M (G ^ n) i = coordinate_value_sup M G i ^ n) ∧
    (∀ G', CompatibleLocalFactors M G' → CompatibleLocalFactors M (G * G') ∧ height_ratio_le M (G * G') = height_ratio_le M G + height_ratio_le M G' ∧
      ∀ i, coordinate_divisor M (G * G') i = coordinate_divisor M G i + coordinate_divisor M G' i ∧ valuation_exponent M (G * G') i = valuation_exponent M G i + valuation_exponent M G' i ∧
        coordinate_value_sup M (G * G') i = coordinate_value_sup M G i * coordinate_value_sup M G' i) ∧
    ∀ G', (∀ β, G' β ≠ 0 ∧ G' β / G β ∈ M.Pol_101 β ∧ G β / G' β ∈ M.Pol_101 β) → CompatibleLocalFactors M G' ∧ height_ratio_le M G' = height_ratio_le M G ∧
      coordinate_divisor M G' = coordinate_divisor M G ∧ coordinate_value_sup M G' = coordinate_value_sup M G ∧ valuation_admissible_set M G' = valuation_admissible_set M G

def valuation_restriction_condition_1 : Prop := local_section_principle_1 fun L Ω F _ _ _ _ _ _ X b S M =>
  (CompatibleLocalFactors M (M.gen X)⁻¹ ∧ height_ratio_le M (M.gen X)⁻¹ = X.K ∧
    ∀ i, valuation_exponent M (M.gen X)⁻¹ i = S.d i ∧ coordinate_value_sup M (M.gen X)⁻¹ i = M.v i (X.D (M.z i))) ∧
  ∀ E : CartierDivisor Ω F, (∀ x, E x ≠ 0 → M.sp x ∉ S.filtration_data_of_injective_cast) → ∃ G, CompatibleLocalFactors M G ∧ height_ratio_le M G = E ∧ coordinate_divisor M G = M.push E ∧
    (∀ i, coordinate_value_sup M G i = 1) ∧ ∀ β ∈ S.filtration_data_of_injective_cast, G β = 1

def polynomial_direction_condition_2 : Prop := local_section_principle_1 fun L Ω F _ _ _ _ _ _ X b S M => ∀ (s : S.ι → Ω) (k : S.monodromy_comparison_condition → ℤ) (G : S.monodromy_comparison_condition → F),
  (∀ i, s i ≠ 0) → (∀ β ∈ S.filtration_data_of_injective_cast, eta_100 (b (s (S.adj_100 β).1)) - eta_100 (b (s β.1)) = k β * M.sum_nat_abs_coeff_le β) →
  (∀ β, G β = s β.1 • if β ∈ S.filtration_data_of_injective_cast then M.par β ^ k β else 1) → CompatibleLocalFactors M G ∧ height_ratio_le M G = 0 ∧
    ∀ i, coordinate_value_sup M G i = b (s i) ∧ valuation_exponent M G i = -∑ β ∈ S.filtration_data_of_injective_cast with β.1 = i, k β

def bounded_embedding_agreement : Prop := ∀ (L : Type) [Field L] (S : FiniteFieldFamily L) (w : S.monodromy_comparison_condition → ℚ) (e : S.ι → ℚ), S.LocalSiegelChart →
  (∀ β ∈ S.filtration_data_of_injective_cast, 0 < w β ∧ w (S.adj_100 β) = w β) → ∑ i, e i = 0 →
    ∃ h : S.ι → ℚ, ∀ i, ∑ β ∈ S.filtration_data_of_injective_cast with β.1 = i, w β * (h β.1 - h (S.adj_100 β).1) = e i

def local_factors_eventual_exponent_bound : Prop := local_section_principle_1 fun L Ω F _ _ _ _ _ _ X b S M =>
  (∀ e : S.ι → ℤ, ∑ i, e i = 0 → ∃ (n : ℕ) (G : _), 0 < n ∧ CompatibleLocalFactors M G ∧ height_ratio_le M G = 0 ∧ ∀ i, valuation_exponent M G i = n * e i) ∧
  ∀ (e : S.ι → ℤ) (c : ℤ), 0 ≤ e → e ≠ 0 → ∃ (n₀ : ℕ) (G : _), CompatibleLocalFactors M G ∧ height_ratio_le M G = 0 ∧
    ∀ n ≥ n₀, ∀ i, c ≤ n * e i + valuation_exponent M G i

def matrix_row_condition : Prop := local_section_principle_1 fun L Ω F _ _ _ _ _ _ X b S M => ∀ G T, CompatibleLocalFactors M G → CountingScaleBounds M G T →
  galois_double_theta_translate Ω (X.K - height_ratio_le M G) = ⊥ ∧ ∀ h : S.ι → F, (∀ β, h β.1 / G β ∈ comparison_valuation_ring M β) →
    (∀ β ∈ S.filtration_data_of_injective_cast, M.ev β (h β.1 / G β) = M.ev (S.adj_100 β) (h (S.adj_100 β).1 / G β)) →
      ∃ φ ∈ valuation_admissible_set M G, ∀ i, M.v i (φ - h i) < coordinate_value_sup M G i

def valued_subfield_condition_5 : Prop := local_section_principle_1 fun L Ω F _ _ _ _ _ _ X b S M => ∀ G T, CompatibleLocalFactors M G → CountingScaleBounds M G T →
  ∀ h : S.monodromy_comparison_condition → F, (∀ β, (h (S.adj_100 β) - h β) / G β ∈ M.Pol_101 β) →
    (∀ i P P', M.v i (h ⟨i, P⟩ - h ⟨i, P'⟩) ≤ coordinate_value_sup M G i) → {x : Place_1 Ω F | ¬x.finrank_le_sum_local_contributions 0 (h (M.sp x))}.Finite →
      ∃ φ, ∀ β, (φ - h β) / G β ∈ M.Pol_101 β

def NormalizedMomentBounds : Prop := local_section_principle_1 fun L Ω F _ _ _ _ _ _ X b S M => ∀ G (n : ∀ i, CartierDivisor L (S.K i)) (a : S.monodromy_comparison_condition → F),
  CompatibleLocalFactors M G → (∀ i, 0 ≤ n i ∧ S.d i + (n i).finrank_adjoin_le_card_of_galois_labels < valuation_exponent M G i) →
  (∀ β, a β / G β ∈ M.Pol_101 β ∧ a (S.adj_100 β) = a β) → ∃ φ ∈ valuation_admissible_set M G,
    ∀ β : S.monodromy_comparison_condition, β.2.finrank_le_sum_local_contributions (n β.1 β.2 + S.component_divisor β.1 β.2) (M.red β.1 ((φ - a β) / G β))

def intermediate_field_valuation_extension_1 : Prop := local_section_principle_1 fun L Ω F _ _ _ _ _ _ X b S M => ∀ G, CompatibleLocalFactors M G → ∀ β,
  ((∀ i, S.d i + 1 < valuation_exponent M G i) → ∃ φ ∈ valuation_admissible_set M G, M.ev β (φ / G β) = 1) ∧
  ((∀ i, S.d i + 2 < valuation_exponent M G i) → ∃ φ ∈ valuation_admissible_set M G, β.2.valuation_pow_degree_le_of_total_degree_le (M.red β.1 (φ / G β)) = 1 ∧
    (β ∈ S.filtration_data_of_injective_cast → (S.adj_100 β).2.finrank_le_sum_local_contributions 2 (M.red (S.adj_100 β).1 (φ / G β))))

def valuation_level_condition : Prop := field_extension_element_predicate_principle fun L Ω _ _ _ t => ∀ ψ : AbsoluteValueExtensionPoint L t → ℝ, Isn_100 ψ → 0 < mul_volume_ball_le_lintegral_of_circle_average ψ →
  ∃ a : Ω, a ≠ 0 ∧ ∀ b, 0 ≤ ψ b + eta_100 (b.1 a)

def valuation_field_restriction : Prop := field_extension_element_predicate_principle fun L Ω _ _ _ t => Isn_100 (fun b : AbsoluteValueExtensionPoint L t => eta_100 (max 1 (b.1 t))) ∧
  mul_volume_ball_le_lintegral_of_circle_average (fun b : AbsoluteValueExtensionPoint L t => eta_100 (max 1 (b.1 t))) = -1 ∧
  ∀ φ : AbsoluteValueExtensionPoint L t → ℝ≥0, (∀ b, ∃ c, c ≠ 0 ∧ φ b = b.1 c) → Isn_100 (fun b => eta_100 (φ b)) →
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ A : Finset Ω, ∀ b, A.sup b.1 = φ b * max 1 (b.1 t) ^ k

def eventual_finite_unit_coeff_spanning : Prop := field_extension_element_predicate_principle fun L Ω _ _ _ t => ∀ (V : Type) [AddCommGroup V] [Module Ω V]
  (ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0) (W : Submodule Ω V), is_bounded_subspace ν W → ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ A : Finset V, ∀ b,
    (∀ q ∈ A, q ∈ W ∧ ν b q ≤ max 1 (b.1 t) ^ k) ∧ ∀ v ∈ W, ν b v ≤ max 1 (b.1 t) ^ k →
      ∃ c : V → Ω, (∀ q, b.1 (c q) ≤ 1) ∧ v = ∑ q ∈ A, c q • q

def IntegralZeroSetBounds : Prop := ∀ (Ω K W : Type) [Field Ω] [Field K] [Algebra Ω K] [AddCommGroup W] [Module K W] (G : Finset W)
  (w : W), (∀ V : ValuationSubring K, (∀ a, algebraMap Ω K a ∈ V) → w ∈ exists_kernel_vector_or_bounded_multiplier G V) → ∃ A : Finset Ω,
    ∀ (V : ValuationSubring K) (c : K), c ∈ V → (∀ a ∈ A, c * algebraMap Ω K a ∈ V) → c • w ∈ exists_kernel_vector_or_bounded_multiplier G V

def smooth_homogeneous_presentation_in_tower : Prop := field_tower_predicate fun L Ω F _ _ _ _ _ t => ∀ (C : witt_homogeneous_certificate L F t) (Φ : Finset F),
  (∃ C' : witt_homogeneous_certificate L F t, C'.X = C.X ∧ C.N.1 ≤ C'.N.1 ∧ ∀ γ, ∀ u ∈ Φ, C'.ρ γ u = u) ∧
  ∀ (b : AbsoluteValueExtensionPoint L t) w z, IntegralValuationPresentation b.1 w z → ∃ N : IterateUpperBound L t, ∀ γ : Ω ≃ₐ[C.N.1] Ω, (∀ a ∈ N.1, γ a = a) →
    b.TranslatedFrame γ b → ∀ f, w (C.ρ γ f) = w f

def valuation_field_compatibility_3 : Prop := field_tower_predicate fun L Ω F _ _ _ _ _ t => ∀ (x : F) (r : ℕ) (e : Fin r → F),
  (∀ c, x ≠ algebraMap Ω F c) → LinearIndependent Ω e →
    uniform_extension_property fun b : AbsoluteValueExtensionPoint L t => ∀ w, IntegralValuationPresentation b.1 w x → valued_family_condition b.1 w e

def SeparatedCriticalValues : Prop := field_tower_predicate fun L Ω F _ _ _ _ _ t => ∀ (C : witt_homogeneous_certificate L F t) (N : IterateUpperBound L t) (ν : AbsoluteValueExtensionPoint L t → F → ℝ≥0)
  (W : Submodule Ω F), (∀ b, PeriodPairCorrespondence b.1 (ν b) W) → (∀ (γ : Ω ≃ₐ[C.N.1] Ω) b b', (∀ a ∈ N.1, γ a = a) → b.TranslatedFrame γ b' →
    ∀ φ ∈ W, C.ρ γ φ ∈ W → ν b' φ = ν b (C.ρ γ φ)) →
  uniform_extension_property (fun b => ∃ w, IntegralValuationPresentation b.1 w C.X.x ∧ ∀ φ ∈ W, ν b φ = w φ) → is_bounded_subspace ν W

def valuation_field_boundedness : Prop := local_section_principle_1 fun L Ω F _ _ _ _ _ _ X b S M => ∀ u, (∀ w, IntegralValuationPresentation b w u → ∃ i, M.v i = w) →
  ∀ β, u ∈ M.Pol_101 β ∨ u⁻¹ ∈ M.Pol_101 β

def valuation_tower_condition_1 : Prop := uniform_frame_valuation_principle fun L Ω F _ _ _ _ _ _ X b => ∀ Φ : Finset F, ∃ (S : FiniteFieldFamily L) (M : AnalyticLocalSection Ω F S),
  IntegralProjectiveFamily X b M ∧ AuxiliarySizeBounds M Φ ∧ ∀ u ∈ Φ, ∀ w, IntegralValuationPresentation b w u → ∃ i, M.v i = w

def intermediate_valuation_bound : Prop := field_tower_predicate fun L Ω F _ _ _ _ _ t => ∀ (X : Frame Ω F) (Φ : Finset F),
  uniform_extension_property fun b : AbsoluteValueExtensionPoint L t => ∃ (S : FiniteFieldFamily L) (M : AnalyticLocalSection Ω F S), IntegralProjectiveFamily X b.1 M ∧ AuxiliarySizeBounds M Φ ∧ Subsingleton S.ι ∧
    ∀ w, IntegralValuationPresentation b.1 w X.x ↔ ∃ i, M.v i = w

def number_field_valuation_hypothesis_5 : Prop := field_tower_predicate fun L Ω F _ _ _ _ _ t => ∀ (X : Frame Ω F) (Φ : Finset F),
  ∃ 𝒜 : PolynomialReconstructionConditions L F t, SmoothValuationAtlas 𝒜 X Φ

def SamePowerClasses : Prop := field_tower_predicate_condition fun L Ω K _ _ _ _ _ t x => ∀ B, SymmetricIntersectionLaws L t x B → ∀ D N : is_metric_interpolant K,
  (∀ (N' : is_metric_interpolant K) (s : K), s ≠ 0 → (∀ V, Over L Ω V → ∃ u, GeneralPosition_1 N V u ∧ GeneralPosition_1 N' V (s * u)) → B D N = B D N') ∧
  ∀ ψ : AbsoluteValueExtensionPoint L t → ℝ, Isn_100 ψ → (∀ b, ∃ c : Ω, eta_100 (b.1 c) = -ψ b ∧ ∀ V, PolynomialTraceRealization b.1 V → GeneralPosition_1 N V (algebraMap Ω K c)) →
    B D N = mul_volume_ball_le_lintegral_of_circle_average ψ * B D (exi_113 K t)

def valuation_descent_condition_15 : Prop := NormalLevelSubgroup → DominatedFunctional
def valuation_extension_condition_18 : Prop := NormalLevelSubgroup → valuation_extension_condition_24
def valuation_restriction_condition_17 : Prop := NormalLevelSubgroup → ValuationRingParametrization
def valuation_field_extension_1 : Prop := NormalLevelSubgroup → DominatedFunctional → valuation_extension_condition_24 → ValuationRingParametrization → valuation_tuple_compatibility
def valuation_compatibility_condition_16 : Prop := NormalLevelSubgroup → ValuationRingParametrization → zero_set_valuation_restriction_condition
def valuation_prolongation_condition : Prop := NormalLevelSubgroup → ValuationRingParametrization → zero_set_valuation_restriction_condition → valuation_extension_hypothesis_2
def valuation_ring_extension_condition : Prop := NormalLevelSubgroup → ValuationRingParametrization → zero_set_valuation_restriction_condition → valuation_restriction_hypothesis_1
def residue_field_extension_condition : Prop := NormalLevelSubgroup → ValuationRingParametrization → zero_set_valuation_restriction_condition → valuation_restriction_condition_1
def has_independent_columns : Prop := NormalLevelSubgroup → ValuationRingParametrization → zero_set_valuation_restriction_condition → polynomial_direction_condition_2
def bounded_embedding_agreement_condition : Prop := bounded_embedding_agreement
def ramification_index_condition : Prop := NormalLevelSubgroup → valuation_restriction_hypothesis_1 → polynomial_direction_condition_2 → bounded_embedding_agreement → local_factors_eventual_exponent_bound
def matrix_row_condition_of_dedekind : Prop := NormalLevelSubgroup → ValuationRingParametrization → zero_set_valuation_restriction_condition → valuation_extension_hypothesis_2 → valuation_restriction_hypothesis_1 → matrix_row_condition
def valuation_fiber_condition : Prop := NormalLevelSubgroup → ValuationRingParametrization → zero_set_valuation_restriction_condition → matrix_row_condition → valued_subfield_condition_5
def normalized_moments_of_invariant_spans : Prop := NormalLevelSubgroup → ValuationRingParametrization → zero_set_valuation_restriction_condition → valuation_extension_hypothesis_2 → matrix_row_condition → NormalizedMomentBounds
def valuation_specialization_condition_12 : Prop := NormalLevelSubgroup → ValuationRingParametrization → zero_set_valuation_restriction_condition → NormalizedMomentBounds → intermediate_field_valuation_extension_1
def valuation_level_of_normal_level_subgroup : Prop := NormalLevelSubgroup → valuation_level_condition
def valuation_uniformizer_condition : Prop := NormalLevelSubgroup → valuation_field_restriction
def valuation_integrality_condition_25 : Prop := NormalLevelSubgroup → valuation_field_restriction → eventual_finite_unit_coeff_spanning
def subobject_modular_independence_condition : Prop := IntegralZeroSetBounds
def valuation_degree_condition_2 : Prop := NormalLevelSubgroup → smooth_homogeneous_presentation_in_tower
def valuation_trace_condition : Prop := NormalLevelSubgroup → valuation_field_compatibility_3
def valuation_norm_condition_7 : Prop := NormalLevelSubgroup → valuation_field_compatibility_3 → SeparatedCriticalValues
def valuation_base_change_condition_5 : Prop := NormalLevelSubgroup → ValuationRingParametrization → valuation_field_boundedness
def valuation_descent_condition_7 : Prop := NormalLevelSubgroup → valuation_field_boundedness → valuation_tower_condition_1
def valuation_lifting_condition_8 : Prop := NormalLevelSubgroup → valuation_field_compatibility_3 → valuation_field_boundedness → intermediate_valuation_bound
def arithmetic_valuation_condition_1 : Prop := NormalLevelSubgroup → smooth_homogeneous_presentation_in_tower → valuation_tower_condition_1 → intermediate_valuation_bound → number_field_valuation_hypothesis_5
def valuation_intermediate_field_condition : Prop := NormalLevelSubgroup → DominatedFunctional → valuation_level_condition → valuation_field_restriction → SamePowerClasses

end discriminant_error_bound

structure DiscriminantErrorHypotheses : Prop where
  under : discriminant_error_bound.DominatedFunctional
  rings : discriminant_error_bound.ValuationRingParametrization
  centre : discriminant_error_bound.valuation_tuple_compatibility
  one : discriminant_error_bound.zero_set_valuation_restriction_condition
  deg : discriminant_error_bound.valuation_extension_hypothesis_2
  mul : discriminant_error_bound.valuation_restriction_hypothesis_1
  discriminant_error_control : discriminant_error_bound.valuation_restriction_condition_1
  vertical : discriminant_error_bound.polynomial_direction_condition_2
  complex_transform_1 : discriminant_error_bound.local_factors_eventual_exponent_bound
  exists_theta_mem_mul_with_smul_identity : discriminant_error_bound.matrix_row_condition
  monodromy_comparison_of_scale_bounds : discriminant_error_bound.valued_subfield_condition_5
  exists_nonsingular_derivative_matrix : discriminant_error_bound.NormalizedMomentBounds
  relative_function_field_iff_valuation_patch_cover : discriminant_error_bound.intermediate_field_valuation_extension_1
  exists_etale_factorization_1 : discriminant_error_bound.valuation_level_condition
  discriminant_error_condition : discriminant_error_bound.valuation_field_restriction
  submodule_bound : discriminant_error_bound.eventual_finite_unit_coeff_spanning
  eventually_transfer_to_alg_closed_fields : discriminant_error_bound.IntegralZeroSetBounds
  rational_box_approximation_of_orthonormal : discriminant_error_bound.smooth_homogeneous_presentation_in_tower
  family_independence : discriminant_error_bound.valuation_field_compatibility_3
  trace_minimizer_condition : discriminant_error_bound.SeparatedCriticalValues
  intermediate_valuation_bound_19 : discriminant_error_bound.valuation_field_boundedness
  finite_discriminant_bound : discriminant_error_bound.valuation_tower_condition_1
  discriminant_sum_bound : discriminant_error_bound.intermediate_valuation_bound
  atlas : discriminant_error_bound.number_field_valuation_hypothesis_5
  sta_101 : discriminant_error_bound.SamePowerClasses

end w_arith.ValuedFieldExtensions_5
