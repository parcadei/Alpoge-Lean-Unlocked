import P.IntegralZeroSetBounds_M73250

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Inter

open Module IntermediateFieldIndependence_2 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false

section CMFieldProperties_1

variable {L Ω F ι κ : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [Fintype ι] [Fintype κ]

def field_coordinate_relations (Φ : Finset F) (s : ι → F) : Prop := s ≠ 0 ∧ ∀ i j, s i / s j ∈ Φ

def local_section_value {S : FiniteFieldFamily L} (M : AnalyticLocalSection Ω F S) (s : ι → F) (β : S.monodromy_comparison_condition) : F :=
  Classical.epsilon fun g => g ≠ 0 ∧ g ∈ Set.range s ∧ ∀ j, s j / g ∈ M.Pol_101 β

variable (Ω) in
def homogeneous_pullback_vanishing (s : ι → F) (σ : F) : CartierDivisor Ω F := hol_100 Ω σ + exists_linear_derivation_matrix Ω s

variable (L) in
def Num_100 (t : Ω) (Φ : Finset F) (s : ι → F) (σ : F) : Prop := σ ≠ 0 ∧ σ ∈ galois_double_theta_translate Ω (exists_linear_derivation_matrix Ω s) ∧ ∀ b : AbsoluteValueExtensionPoint L t,
  ∃ (S : FiniteFieldFamily L) (M : AnalyticLocalSection Ω F S) (r : ℝ≥0), LocalSectionSlopeCondition b.1 M ∧ AuxiliarySizeBounds M Φ ∧
    ∀ i, M.v i σ = r * Finset.univ.sup fun e => M.v i (s e)

variable (L) in
def exists_exponential_counting_parameters (t : Ω) (s' : κ → F) (s : ι → F) (σ : F) : ℝ := (homogeneous_pullback_vanishing Ω s σ).sum (fun P k => k * affineHeight_1 L s' t P) +
  bivariate_polynomial_size (fun b : AbsoluteValueExtensionPoint L t => valuation_at_level s 1 b.1) σ * (exists_linear_derivation_matrix Ω s').finrank_adjoin_le_card_of_galois_labels

variable (Ω) in
def filtered_span_power_bound (s : ι → F) (l : ι → L) : F := ∑ i, algebraic_relation_of_cofinite_specializations Ω (l i) * s i

section
variable {S : FiniteFieldFamily L} (M : AnalyticLocalSection Ω F S) (b : Valuation Ω ℝ≥0)

def log_derivative_identity (β : S.monodromy_comparison_condition) (f f' : F) : ℝ := (∑ᶠ (x) (_ : M.Over x β), x.valuation_pow_degree_le_of_total_degree_le f * eta_100 (b (x.val f'))) -
  eta_100 (M.v β.1 f') * M.height_estimate_of_quartic_duplication Ω β f - if β ∈ S.filtration_data_of_injective_cast then eta_100 (M.v (S.adj_100 β).1 f') * M.height_estimate_of_quartic_duplication Ω (S.adj_100 β) f else 0

def product_expansion_of_local_factors (G G' : S.monodromy_comparison_condition → F) (σ σ' : F) : ℝ :=
  (hol_100 Ω σ + height_ratio_le M G).sum (fun x k => k * eta_100 (b (x.val (σ' / G' (M.sp x))))) +
    ∑ i, eta_100 (M.v i σ / coordinate_value_sup M G i) * valuation_exponent M G' i

end

structure Sub (Ω : Type) {K : Type} [Field Ω] [Field K] [Algebra Ω K] (x : K) where
  F : Type
  [field : Field F]
  [alg : Algebra Ω F]
  [is_algebraic_of_integral_generators : Algebra F K]
  [tower_1 : IsScalarTower Ω F K]
  [has_100 : IsCurveFunctionField Ω F]
  y : F
  hy : algebraMap F K y = x

attribute [instance] Sub.field Sub.alg Sub.is_algebraic_of_integral_generators Sub.tower_1 Sub.has_100

variable {K : Type} [Field K] [Algebra Ω K]

variable (L) in
def finite_set_approximation (t : Ω) (x : K) (T' T : Finset K) (r : ℝ) : Prop := ∀ (C : Sub Ω x) (ι κ : Type) [Fintype ι] [Fintype κ]
  (s : ι → C.F) (s' : κ → C.F) (Φ : Finset C.F) (σ : C.F), Finset.univ.image (algebraMap C.F K ∘ s) = T →
  Finset.univ.image (algebraMap C.F K ∘ s') = T' → field_coordinate_relations Φ s → field_coordinate_relations Φ s' → Num_100 L t Φ s σ →
    finrank Ω⟮C.y⟯ C.F * r = exists_exponential_counting_parameters L t s' s σ

variable (L) in
def IsForm_1 (t : Ω) (x : K) (B : is_metric_interpolant K →ₗ[ℚ] is_metric_interpolant K →ₗ[ℚ] ℝ) : Prop :=
  ∀ T' T : DerivationEmbeddingInvariance K, finite_set_approximation L t x T'.1 T.1 (B (Finsupp.single T' 1) (Finsupp.single T 1))

end CMFieldProperties_1

def valuation_tower_criterion (p : ∀ (L Ω F ι : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [Fintype ι],
    Ω → (ι → F) → Prop) : Prop :=
  field_tower_predicate fun L Ω F _ _ _ _ _ t => ∀ (ι : Type) [Fintype ι] (s : ι → F), s ≠ 0 → p L Ω F ι t s

def Inv_100 : Prop := valuation_tower_criterion fun L Ω F ι _ _ _ _ _ _ t s => (∀ P : Place_1 Ω F, exists_linear_derivation_matrix Ω s P = -low s P ∧
    (∀ i, P.finrank_le_sum_local_contributions (low s P) (s i)) ∧ (∃ i, s i ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le (s i) = low s P) ∧ (∀ b : AbsoluteValueExtensionPoint L t, exists_column_choice_for_det_product s P b.1 ≠ 0) ∧
    Isn_100 (fun b : AbsoluteValueExtensionPoint L t => eta_100 (exists_column_choice_for_det_product s P b.1)) ∧ 0 ≤ affineHeight_1 L s t P) ∧ 0 ≤ (exists_linear_derivation_matrix Ω s).finrank_adjoin_le_card_of_galois_labels ∧
  (∀ l : ι → L, filtered_span_power_bound Ω s l ∈ galois_double_theta_translate Ω (exists_linear_derivation_matrix Ω s)) ∧
  (∀ σ, σ ≠ 0 → (homogeneous_pullback_vanishing Ω s σ).finrank_adjoin_le_card_of_galois_labels = (exists_linear_derivation_matrix Ω s).finrank_adjoin_le_card_of_galois_labels ∧ (σ ∈ galois_double_theta_translate Ω (exists_linear_derivation_matrix Ω s) ↔ 0 ≤ homogeneous_pullback_vanishing Ω s σ)) ∧
  ∀ (κ : Type) [Fintype κ] (s' : κ → F), Set.range s' = Set.range s → exists_linear_derivation_matrix Ω s' = exists_linear_derivation_matrix Ω s ∧
    affineHeight_1 L s' t = affineHeight_1 L s t ∧ (∀ n (b : Valuation Ω ℝ≥0), valuation_at_level s' n b = valuation_at_level s n b) ∧
    ∀ Φ, (field_coordinate_relations Φ s → field_coordinate_relations Φ s') ∧ ∀ σ, Num_100 L t Φ s σ → Num_100 L t Φ s' σ

def local_section_factor_and_value_formulas : Prop := local_section_principle_1 fun L Ω F _ _ _ _ _ _ X b S M => ∀ (ι : Type) [Fintype ι] (s : ι → F) Φ,
  field_coordinate_relations Φ s → AuxiliarySizeBounds M Φ → CompatibleLocalFactors M (local_section_value M s) ∧ height_ratio_le M (local_section_value M s) = exists_linear_derivation_matrix Ω s ∧
    (∀ β, local_section_value M s β ∈ Set.range s ∧ ∀ j, s j / local_section_value M s β ∈ M.Pol_101 β) ∧
    (∀ i, 0 ≤ valuation_exponent M (local_section_value M s) i ∧ coordinate_value_sup M (local_section_value M s) i = Finset.univ.sup fun e => M.v i (s e)) ∧
    ∀ x, exists_column_choice_for_det_product s x b = b (x.val (local_section_value M s (M.sp x) / x.exists_bounded_homogeneous_reduction ^ low s x))

def level_valuation_norm_and_section_factorization : Prop := local_section_principle_1 fun L Ω F _ _ _ _ _ _ X b S M => ∀ (ι : Type) [Fintype ι] (s : ι → F) Φ,
  field_coordinate_relations Φ s → AuxiliarySizeBounds M Φ → ∀ n : ℕ, ∀ φ ∈ galois_double_theta_translate Ω (n • exists_linear_derivation_matrix Ω s), valuation_at_level s n b φ = valuation_norm M (local_section_value M s ^ (n : ℤ)) φ ∧
    (φ ≠ 0 → ∃ c : Ω, c ≠ 0 ∧ b c = valuation_at_level s n b φ ∧ ∀ V, PolynomialTraceRealization b V → ∃ i, ∃ a ∈ V, φ = c • (a * s i ^ n))

def valuation_at_level_mul_law : Prop := valuation_tower_criterion fun L Ω F ι _ _ _ _ _ _ t s => ∀ b : AbsoluteValueExtensionPoint L t,
  (∀ l : ι → L, valuation_at_level s 1 b.1 (filtered_span_power_bound Ω s l) ≤ 1) ∧ ∀ n : ℕ, PeriodPairCorrespondence b.1 (valuation_at_level s n b.1) (galois_double_theta_translate Ω (n • exists_linear_derivation_matrix Ω s)) ∧
    ∀ φ ∈ galois_double_theta_translate Ω (n • exists_linear_derivation_matrix Ω s),
    (φ ≠ 0 → ∃ c : Ω, c ≠ 0 ∧ b.1 c = valuation_at_level s n b.1 φ ∧ ∀ V, PolynomialTraceRealization b.1 V → ∃ i, ∃ a ∈ V, φ = c • (a * s i ^ n)) ∧
    (∀ x : Place_1 Ω F, b.1 (x.val (φ / x.exists_bounded_homogeneous_reduction ^ (n * low s x))) ≤ valuation_at_level s n b.1 φ * exists_column_choice_for_det_product s x b.1 ^ n) ∧
    ∀ Φ σ, field_coordinate_relations Φ s → Num_100 L t Φ s σ → valuation_at_level s (n + 1) b.1 (σ * φ) = valuation_at_level s 1 b.1 σ * valuation_at_level s n b.1 φ

def derivation_iterate_bound : Prop := valuation_tower_criterion fun L Ω F ι _ _ _ _ _ _ t s => ∀ n : ℕ,
  is_bounded_subspace (fun b : AbsoluteValueExtensionPoint L t => valuation_at_level s n b.1) (galois_double_theta_translate Ω (n • exists_linear_derivation_matrix Ω s))

def TensorDensityOperator : Prop := local_section_principle_1 fun L Ω F _ _ _ _ _ _ X b S M => ∀ β f f', f ≠ 0 → f' ≠ 0 →
  (∀ x, M.Over x β → x.valuation_pow_degree_le_of_total_degree_le f = 0 ∨ x.valuation_pow_degree_le_of_total_degree_le f' = 0) → log_derivative_identity M b β f f' = log_derivative_identity M b β f' f

def two_operator_vanishing_principle : Prop := local_section_principle_1 fun L Ω F _ _ _ _ _ _ X b S M => ∀ G G' σ σ', CompatibleLocalFactors M G → CompatibleLocalFactors M G' → σ ≠ 0 → σ' ≠ 0 →
  (∀ x, (hol_100 Ω σ + height_ratio_le M G) x = 0 ∨ (hol_100 Ω σ' + height_ratio_le M G') x = 0) → product_expansion_of_local_factors M b G G' σ σ' = product_expansion_of_local_factors M b G' G σ' σ

def valued_tower_condition (p : ∀ (L Ω F ι J : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [Fintype ι] [Fintype J]
    (κ : J → Type) [∀ j, Fintype (κ j)] (t : Ω) (s : ι → F) (σ : F) (s' : ∀ j, κ j → F) (m : J → ℤ) (φ : F)
    (E : CartierDivisor Ω F) (c : AbsoluteValueExtensionPoint L t → Ω), Prop) : Prop :=
  valuation_tower_criterion fun L Ω F ι _ _ _ _ _ _ t s => ∀ (J : Type) [Fintype J] (κ : J → Type) [∀ j, Fintype (κ j)]
    (s' : ∀ j, κ j → F) (m : J → ℤ) (φ σ : F) (Φ : Finset F) (E : CartierDivisor Ω F) (c : AbsoluteValueExtensionPoint L t → Ω),
    field_coordinate_relations Φ s → (∀ j, field_coordinate_relations Φ (s' j)) → Num_100 L t Φ s σ → φ ≠ 0 → E = hol_100 Ω φ + ∑ j, m j • exists_linear_derivation_matrix Ω (s' j) →
    (∀ x, E x = 0 ∨ homogeneous_pullback_vanishing Ω s σ x = 0) → (∀ b, c b ≠ 0 ∧ ∀ V, PolynomialTraceRealization b.1 V → ∀ a : ∀ j, κ j,
      (∀ j, s' j (a j) ≠ 0 ∧ ∀ e, s' j e / s' j (a j) ∈ V) → (c b)⁻¹ • φ / ∏ j, s' j (a j) ^ m j ∈ V) →
      p L Ω F ι J κ t s σ s' m φ E c

def subfield_valuation_bound_2 : Prop := valued_tower_condition fun L Ω F ι J _ _ _ _ _ _ _ κ _ t s σ s' m φ E c => 0 ≤ E ∧ ∀ b : AbsoluteValueExtensionPoint L t,
  E.sum (fun x k => k * (eta_100 (b.1 (x.val (σ / x.exists_bounded_homogeneous_reduction ^ x.valuation_pow_degree_le_of_total_degree_le σ))) - eta_100 (exists_column_choice_for_det_product s x b.1))) +
      eta_100 (b.1 (c b)) * (exists_linear_derivation_matrix Ω s).finrank_adjoin_le_card_of_galois_labels ≤
    (homogeneous_pullback_vanishing Ω s σ).sum (fun x k => k * (eta_100 (b.1 (x.val (φ / x.exists_bounded_homogeneous_reduction ^ x.valuation_pow_degree_le_of_total_degree_le φ))) - ∑ j, m j * eta_100 (exists_column_choice_for_det_product (s' j) x b.1))) +
      eta_100 (valuation_at_level s 1 b.1 σ) * ∑ j, m j * (exists_linear_derivation_matrix Ω (s' j)).finrank_adjoin_le_card_of_galois_labels

def Quantitative_1 : Prop := valued_tower_condition fun L Ω F ι J _ _ _ _ _ _ _ κ _ t s σ s' m φ E c => Isn_100 (fun b => eta_100 (b.1 (c b))) →
  0 ≤ E ∧ E.sum (fun x k => k * affineHeight_1 L s t x) + mul_volume_ball_le_lintegral_of_circle_average (fun b => eta_100 (b.1 (c b))) * (exists_linear_derivation_matrix Ω s).finrank_adjoin_le_card_of_galois_labels ≤
    ∑ j, m j * exists_exponential_counting_parameters L t (s' j) s σ

def local_coordinates_polynomial_valuation_bound : Prop := ∀ (L ι : Type) [Field L] [Infinite L] [Fintype ι] (Z : Finset (ι → L)), 0 ∉ Z →
  ∃ l : ι → L, ∀ z ∈ Z, l ⬝ᵥ z ≠ 0

def projective_valuation_matrix_condition : Prop := valuation_tower_criterion fun L Ω F ι _ _ _ _ _ _ t s => ∀ (Φ : Finset F) (Y : Finset (Place_1 Ω F)), field_coordinate_relations Φ s →
  ∃ Z : Finset (ι → L), 0 ∉ Z ∧ ∀ l, (∀ z ∈ Z, l ⬝ᵥ z ≠ 0) → Num_100 L t Φ s (filtered_span_power_bound Ω s l) ∧
    ∀ y ∈ Y, homogeneous_pullback_vanishing Ω s (filtered_span_power_bound Ω s l) y = 0

def Med_100 : Prop := valuation_tower_criterion fun L Ω F ι _ _ _ _ _ _ t s => ∀ Z : Finset (ι → L), 0 ∉ Z →
  ∃ l, (∀ z ∈ Z, l ⬝ᵥ z ≠ 0) ∧ filtered_span_power_bound Ω s l ≠ 0 ∧ ∀ y, homogeneous_pullback_vanishing Ω s (filtered_span_power_bound Ω s l) y ≤ 1

def Indep : Prop := valuation_tower_criterion fun L Ω F ι _ _ _ _ _ _ t s => ∀ (κ : Type) [Fintype κ] (s' : κ → F) Φ Φ' σ σ',
  field_coordinate_relations Φ s → field_coordinate_relations Φ s' → field_coordinate_relations Φ' s → field_coordinate_relations Φ' s' → Num_100 L t Φ s σ →
    (Num_100 L t Φ' s' σ' → exists_exponential_counting_parameters L t s' s σ = exists_exponential_counting_parameters L t s s' σ') ∧ (Num_100 L t Φ' s σ' → exists_exponential_counting_parameters L t s' s σ = exists_exponential_counting_parameters L t s' s σ')

def weighted_subspace_height_le_affine_sum_add : Prop := valuation_tower_criterion fun L Ω F ι _ _ _ _ _ _ t s => ∀ (n : ℕ) (Y : Finset (Place_1 Ω F)),
  weighted_subspace_height (fun b : AbsoluteValueExtensionPoint L t => valuation_at_level s n b.1) (galois_double_theta_translate Ω (n • exists_linear_derivation_matrix Ω s)) ≤ n * ∑ y ∈ Y, affineHeight_1 L s t y +
    weighted_subspace_height (fun b : AbsoluteValueExtensionPoint L t => valuation_at_level s n b.1) (galois_double_theta_translate Ω (n • exists_linear_derivation_matrix Ω s - ∑ y ∈ Y, Finsupp.single y 1))

def valued_extension_condition_1 : Prop := valuation_tower_criterion fun L Ω F ι _ _ _ _ _ _ t s => ∀ Φ σ, field_coordinate_relations Φ s → Num_100 L t Φ s σ → 0 < (exists_linear_derivation_matrix Ω s).finrank_adjoin_le_card_of_galois_labels →
  ∃ c : ℝ, ∀ n : ℕ, weighted_subspace_height (fun b : AbsoluteValueExtensionPoint L t => valuation_at_level s n b.1) (galois_double_theta_translate Ω (n • exists_linear_derivation_matrix Ω s)) ≤
    n ^ 2 / 2 * exists_exponential_counting_parameters L t s s σ + c * (n + 1)

def valuation_subring_extension_along_embedding : Prop := ∀ (F K : Type) [Field F] [Field K] (j : F →+* K) (V : ValuationSubring F),
  ∃ V' : ValuationSubring K, ∀ a, j a ∈ V' ↔ a ∈ V

def bombieri_lang_height_hypothesis : Prop := field_tower_predicate fun L Ω F _ _ _ _ _ t => ∀ (F' : Type) [Field F'] [Algebra Ω F'] [IsCurveFunctionField Ω F']
  (j : F →ₐ[Ω] F') (y : F), Transcendental Ω y → ∃ d : ℕ, 0 < d ∧ finrank Ω⟮j y⟯ F' = d * finrank Ω⟮y⟯ F ∧
    ∀ (ι : Type) [Fintype ι] (s : ι → F), s ≠ 0 → (∀ Q, ∃ P, affineHeight_1 L (j ∘ s) t Q = affineHeight_1 L s t P) ∧
      ∀ (κ : Type) [Fintype κ] (s' : κ → F) σ, s' ≠ 0 → σ ≠ 0 →
        exists_exponential_counting_parameters L t (j ∘ s') (j ∘ s) (j σ) = d * exists_exponential_counting_parameters L t s' s σ

def siegel_family_valued_extension_condition : Prop := ∀ (Ω K : Type) [Field Ω] [Field K] [Algebra Ω K] (x : K), TrivialPolynomialReduction Ω x → Nonempty (Sub Ω x) ∧
  (∀ C : Sub Ω x, Transcendental Ω C.y ∧ 0 < finrank Ω⟮C.y⟯ C.F) ∧ ∀ (C₁ C₂ : Sub Ω x) (T : Finset K),
    ∃ (C : Sub Ω x) (j₁ : C₁.F →ₐ[Ω] C.F) (j₂ : C₂.F →ₐ[Ω] C.F), (∀ a ∈ T, ∃ a', algebraMap C.F K a' = a) ∧
      (∀ a, algebraMap C.F K (j₁ a) = algebraMap C₁.F K a) ∧ ∀ a, algebraMap C.F K (j₂ a) = algebraMap C₂.F K a

def valued_extension_condition : Prop := field_tower_predicate_condition fun L Ω K _ _ _ _ _ t x => ∀ T' T : DerivationEmbeddingInvariance K, ∃ r, finite_set_approximation L t x T'.1 T.1 r

def exists_integral_multiple_and_local_quotient : Prop := field_tower_predicate_condition fun L Ω K _ _ _ _ _ t x => ∀ D : is_metric_interpolant K, EffectiveForm_1 L Ω D → ∃ (n : ℕ) (m : DerivationEmbeddingInvariance K → ℤ) (φ : K),
  0 < n ∧ (∀ T, (m T : ℚ) = n * D T) ∧ φ ≠ 0 ∧ ∀ V, Over L Ω V → ∀ a : D.support → K,
    (∀ T, a T ∈ T.1.1 ∧ a T ≠ 0 ∧ ∀ e ∈ T.1.1, e / a T ∈ V) → φ / ∏ T, a T ^ m T ∈ V

def bilinear_interpolation_principle (p : ∀ (L Ω K : Type) [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] (t : Ω) (x : K),
    (is_metric_interpolant K →ₗ[ℚ] is_metric_interpolant K →ₗ[ℚ] ℝ) → Prop) : Prop :=
  field_tower_predicate_condition fun L Ω K _ _ _ _ _ t x => ∀ B, IsForm_1 L t x B → p L Ω K t x B

def valuation_extension_condition_15 : Prop := bilinear_interpolation_principle fun L Ω K _ _ _ _ _ t x B => ∀ D D', B D D' = B D' D

def valuation_restriction_condition_10 : Prop := bilinear_interpolation_principle fun L Ω K _ _ _ _ _ t x B => ∀ (C : Sub Ω x) (ι : Type) [Fintype ι] (s : ι → C.F),
  s ≠ 0 → finrank Ω⟮C.y⟯ C.F * B (exi_113 K t) (exists_multiple_of_eigenvalue_mem (algebraMap C.F K ∘ s)) = (exists_linear_derivation_matrix Ω s).finrank_adjoin_le_card_of_galois_labels

def effective_form_pairing_lower_bound : Prop := bilinear_interpolation_principle fun L Ω K _ _ _ _ _ t x B => ∀ (C : Sub Ω x) (ι : Type) [Fintype ι] (s : ι → C.F),
  s ≠ 0 → ∀ a : ℝ, (∀ P, a ≤ affineHeight_1 L s t P) → ∀ D, EffectiveForm_1 L Ω D → a * B (exi_113 K t) D ≤ B (exists_multiple_of_eigenvalue_mem (algebraMap C.F K ∘ s)) D

def PadicPointProximity : Prop := bilinear_interpolation_principle fun L Ω K _ _ _ _ _ t x B => SymmetricIntersectionLaws L t x B

def evaluation_derivative_linear_combination : Prop := NormalLevelSubgroup → Inv_100
def valuation_specialization_of_siegel_family : Prop := NormalLevelSubgroup → DiscriminantErrorHypotheses → Inv_100 → local_section_factor_and_value_formulas
def intermediate_valuation_approximation : Prop := NormalLevelSubgroup → DiscriminantErrorHypotheses → local_section_factor_and_value_formulas → level_valuation_norm_and_section_factorization
def intermediate_valuation_density : Prop := NormalLevelSubgroup → DiscriminantErrorHypotheses → Inv_100 → local_section_factor_and_value_formulas → level_valuation_norm_and_section_factorization → valuation_at_level_mul_law
def derivation_iterate_bound_of_ideal_conditions : Prop := NormalLevelSubgroup → DiscriminantErrorHypotheses → local_section_factor_and_value_formulas → level_valuation_norm_and_section_factorization → valuation_at_level_mul_law → derivation_iterate_bound
def intermediate_valuation_separation : Prop := NormalLevelSubgroup → TensorDensityOperator
def two_operator_vanishing_of_tensor_density : Prop := NormalLevelSubgroup → DiscriminantErrorHypotheses → TensorDensityOperator → two_operator_vanishing_principle
def intermediate_valuation_extension_1 : Prop := NormalLevelSubgroup → DiscriminantErrorHypotheses → Inv_100 → local_section_factor_and_value_formulas → level_valuation_norm_and_section_factorization → two_operator_vanishing_principle → subfield_valuation_bound_2
def quantitative_condition_of_siegel_family : Prop := NormalLevelSubgroup → Inv_100 → derivation_iterate_bound → subfield_valuation_bound_2 → Quantitative_1
def valuation_frame_condition_1 : Prop := local_coordinates_polynomial_valuation_bound
def polynomial_valuation_condition_31 : Prop := NormalLevelSubgroup → DiscriminantErrorHypotheses → Inv_100 → local_section_factor_and_value_formulas → projective_valuation_matrix_condition
def intermediate_valuation_restriction_1 : Prop := NormalLevelSubgroup → Inv_100 → local_coordinates_polynomial_valuation_bound → projective_valuation_matrix_condition → Med_100
def independence_of_projective_valuation_bounds : Prop := NormalLevelSubgroup → Inv_100 → valuation_at_level_mul_law → derivation_iterate_bound → Quantitative_1 → local_coordinates_polynomial_valuation_bound → projective_valuation_matrix_condition → Indep
def valuation_base_change_criterion : Prop := NormalLevelSubgroup → Inv_100 → valuation_at_level_mul_law → derivation_iterate_bound → weighted_subspace_height_le_affine_sum_add
def valuation_extension_comparison_1 : Prop := NormalLevelSubgroup → Inv_100 → valuation_at_level_mul_law → derivation_iterate_bound → projective_valuation_matrix_condition → Med_100 → Indep → weighted_subspace_height_le_affine_sum_add → valued_extension_condition_1
def intermediate_valuation_normalization : Prop := valuation_subring_extension_along_embedding
def intermediate_field_condition_12 : Prop := NormalLevelSubgroup → Inv_100 → valuation_subring_extension_along_embedding → bombieri_lang_height_hypothesis
def valued_extension_of_normal_level_subgroup : Prop := NormalLevelSubgroup → siegel_family_valued_extension_condition
def intermediate_valuation_interpolation : Prop := Inv_100 → local_coordinates_polynomial_valuation_bound → projective_valuation_matrix_condition → Indep → bombieri_lang_height_hypothesis → siegel_family_valued_extension_condition → valued_extension_condition
def intermediate_valuation_boundedness : Prop := exists_integral_multiple_and_local_quotient
def intermediate_valuation_descent_1 : Prop := local_coordinates_polynomial_valuation_bound → projective_valuation_matrix_condition → Indep → siegel_family_valued_extension_condition → valuation_extension_condition_15
def intermediate_valuation_lifting : Prop := NormalLevelSubgroup → DiscriminantErrorHypotheses → Inv_100 → local_coordinates_polynomial_valuation_bound → projective_valuation_matrix_condition → valuation_restriction_condition_10
def valuation_field_condition_of_siegel_bounds : Prop := NormalLevelSubgroup → DiscriminantErrorHypotheses → Inv_100 → Quantitative_1 → local_coordinates_polynomial_valuation_bound → projective_valuation_matrix_condition → valuation_subring_extension_along_embedding → bombieri_lang_height_hypothesis → siegel_family_valued_extension_condition → exists_integral_multiple_and_local_quotient → valuation_extension_condition_15 →
  valuation_restriction_condition_10 → effective_form_pairing_lower_bound
def padic_proximity_of_siegel_hypotheses : Prop := NormalLevelSubgroup → Inv_100 → derivation_iterate_bound → local_coordinates_polynomial_valuation_bound → projective_valuation_matrix_condition → valued_extension_condition_1 → siegel_family_valued_extension_condition → valuation_extension_condition_15 → valuation_restriction_condition_10 → effective_form_pairing_lower_bound → PadicPointProximity

end w_arith.ValuedFieldExtensions_5.Inter
