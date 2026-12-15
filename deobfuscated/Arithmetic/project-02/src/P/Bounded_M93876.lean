import P.AlgebraicRelationOfCofiniteSpecializat_M88429

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData

open Module Polynomial IntermediateField
open scoped NNReal Classical

set_option linter.unusedVariables false

def valuation_extension_compatibility_4 : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (b : Valuation Ω ℝ≥0), AlgebraicallyClosedValuedExtension L b → GaussNormLaws L b

def valuation_absolute_value_compatibility : Prop := valuation_extension_compatibility_4

def valuation_subring_condition_8 : Prop := universal_valuation_condition fun L Ω F _ _ _ _ _ b =>
  ∀ (w : Valuation F ℝ≥0) (z : F),
  ((∀ c, w (algebraMap Ω F c) = b c) → (IntegralValuationPresentation b w z ↔ w z ≤ 1 ∧ ∀ l : L, ¬w (z - algebraic_relation_of_cofinite_specializations Ω l) < 1)) ∧
  (IntegralValuationPresentation b w z → w z = 1 ∧ IntegralValuationPresentation b w z⁻¹ ∧ (∀ c : Ω, z ≠ algebraMap Ω F c) ∧
    ∀ u e : Ω, b u = 1 → b e ≤ 1 → IntegralValuationPresentation b w (algebraMap Ω F u * z + algebraMap Ω F e))

def valuation_field_condition_4 : Prop := valuation_subring_condition_8

def bounded_valuation_tower_condition : Prop := universal_valuation_condition fun L Ω F _ _ _ _ _ b =>
  ∀ (w : Valuation F ℝ≥0) (z : F), IntegralValuationPresentation b w z →
  (∀ p, w (aeval z p) = adjoin_image_eq_top_of_base_change b p) ∧ Transcendental Ω z ∧
  ∀ (J : Type) [Finite J] (r : J → Ω⟮z⟯), ∃ (p : J → Polynomial Ω) (q : Polynomial Ω), adjoin_image_eq_top_of_base_change b q = 1 ∧
    ∀ j, w (r j) = adjoin_image_eq_top_of_base_change b (p j) ∧ (r j : F) * aeval z q = aeval z (p j)

def valuation_extension_condition_206 : Prop := valuation_extension_compatibility_4 → bounded_valuation_tower_condition

def extension_valuation_comparison : Prop := universal_valuation_condition fun L Ω F _ _ _ _ _ b =>
  ∀ z : F, Transcendental Ω z →
  ∃ w : Valuation Ω⟮z⟯ ℝ≥0, IntegralValuationPresentation b w (AdjoinSimple.gen Ω z)

def place_restriction_condition_2 : Prop := valuation_extension_compatibility_4 → extension_valuation_comparison

def bounded_valuation_restriction_condition : Prop :=
  ∀ (K E : Type) [Field K] [Field E] [Algebra K E] [Algebra.IsAlgebraic K E]
  (v : Valuation K ℝ≥0), ∃ w : Valuation E ℝ≥0, ∀ a, w (algebraMap K E a) = v a

def place_extension_condition_4 : Prop := bounded_valuation_restriction_condition

def valuation_comparison_condition : Prop := universal_valuation_condition fun L Ω F _ _ _ _ _ b =>
  ∀ (K : Type) [Field K] [Algebra Ω K] [Algebra K F] [IsScalarTower Ω K F] [Algebra.IsAlgebraic K F]
  (w₀ : Valuation K ℝ≥0) (w : Valuation F ℝ≥0), edge_embedding_compatible b w₀ → (∀ r, w (algebraMap K F r) = w₀ r) → edge_embedding_compatible b w

def valuation_extension_condition_43 : Prop := valuation_comparison_condition

def integral_valuation_presentation_iff_restriction : Prop := universal_valuation_condition fun L Ω F _ _ _ _ _ b =>
  ∀ (w : Valuation F ℝ≥0) (z : F), IntegralValuationPresentation b w z → edge_embedding_compatible b (w.comap (algebraMap Ω⟮z⟯ F)) ∧
  (∀ w', IntegralValuationPresentation b w' z ↔ ∀ r : Ω⟮z⟯, w' r = w r) ∧ (Algebra.IsAlgebraic Ω⟮z⟯ F → edge_embedding_compatible b w)

def valuation_subfield_condition_4 : Prop := valuation_extension_compatibility_4 → bounded_valuation_tower_condition → valuation_comparison_condition → integral_valuation_presentation_iff_restriction

def WeightedFiberEstimate : Prop := universal_valuation_condition fun L Ω F _ _ _ _ _ b =>
  ∀ (ι : Type) [Finite ι] (v : ι → Valuation F ℝ≥0), Function.Injective v →
  (∀ i, edge_embedding_compatible b (v i)) → ∀ (a : ι → F) (s : ℝ≥0), 0 < s → ∃ f, ∀ i, v i (f - a i) < s

def absolute_height_hypothesis_1 : Prop := valuation_extension_compatibility_4 → WeightedFiberEstimate

def valuation_extension_criterion_1 : Prop := universal_valuation_condition fun L Ω F _ _ _ _ _ b =>
  ∀ (K : Type) [Field K] [Algebra Ω K] [Algebra K F] [IsScalarTower Ω K F] [FiniteDimensional K F]
  (w₀ : Valuation K ℝ≥0), edge_embedding_compatible b w₀ → ∃ (n : ℕ) (v : Fin (n + 1) → Valuation F ℝ≥0), Function.Injective v ∧
    ∀ w, (∀ r, w (algebraMap K F r) = w₀ r) ↔ ∃ i, v i = w

def valued_extension_condition_40 : Prop := bounded_valuation_restriction_condition → valuation_comparison_condition → WeightedFiberEstimate → valuation_extension_criterion_1

def exists_finite_injective_valuation_family : Prop := universal_valuation_condition fun L Ω F _ _ _ _ _ b =>
  ∀ z : F, Transcendental Ω z → FiniteDimensional Ω⟮z⟯ F →
  ∃ (n : ℕ) (v : Fin (n + 1) → Valuation F ℝ≥0), Function.Injective v ∧ is_valid_search_procedure b v z

def place_normalization_condition_2 : Prop := extension_valuation_comparison → bounded_valuation_restriction_condition → integral_valuation_presentation_iff_restriction → valuation_extension_criterion_1 → exists_finite_injective_valuation_family

def GradedCoefficientSystem : Prop := universal_valuation_condition fun L Ω F _ _ _ _ _ b =>
  ∀ [IsCurveFunctionField Ω F] (ι : Type) [Fintype ι] [Nonempty ι] (v : ι → Valuation F ℝ≥0)
  (z : ι → F), Function.Injective v → (∀ i, IntegralValuationPresentation b (v i) (z i)) →
    ∃ (S : FiniteFieldFamily L) (V : ResidueValuationFamily F S) (e : S.ι ≃ ι), CompatibleValuationReductions b V ∧ ∀ i, V.v i = v (e i) ∧ V.z i = z (e i)

def modular_independence_condition_2 : Prop := Bou_101 → valuation_extension_compatibility_4 → valuation_subring_condition_8 → bounded_valuation_tower_condition → GradedCoefficientSystem

def extension_valuation_normalization : Prop := universal_valuation_condition fun L Ω F _ _ _ _ _ b =>
  ∀ (ι : Type) [Finite ι] (v : ι → Valuation F ℝ≥0), Function.Injective v →
  (∀ i, edge_embedding_compatible b (v i)) → ∀ σ : F ≃ₐ[Ω] F, IsOfFinOrder σ → σ ≠ 1 → ∀ i, (∃ j, ∀ a, v j a = v i (σ a)) →
    ∃ a, (∀ j, v j a ≤ 1) ∧ v i (σ a - a) = 1

def valuation_comparison_condition_63 : Prop := WeightedFiberEstimate → extension_valuation_normalization

def extension_valuation_control : Prop := universal_valuation_condition fun L Ω F _ _ _ _ _ b =>
  ∀ (K : Type) [Field K] [Algebra Ω K] [Algebra K F] [IsScalarTower Ω K F] [FiniteDimensional K F] [IsGalois K F]
  (ι : Type) [Fintype ι] [Nonempty ι] (v : ι → Valuation F ℝ≥0) (w₀ : Valuation K ℝ≥0), Function.Injective v →
  (∀ i, edge_embedding_compatible b (v i)) → (∀ w, (∀ r, w (algebraMap K F r) = w₀ r) ↔ ∃ i, v i = w) →
    PeriodPairCorrespondence w₀ (valuation_aggregate v) (⊤ : Submodule K F)

def valuation_restriction_condition_64 : Prop := extension_valuation_normalization → extension_valuation_control

def extension_valuation_restriction : Prop := universal_valuation_condition fun L Ω F _ _ _ _ _ b =>
  ∀ (K : Type) [Field K] [Algebra Ω K] [Algebra K F] [IsScalarTower Ω K F] [FiniteDimensional K F]
  (ι : Type) [Fintype ι] (v : ι → Valuation F ℝ≥0) (w₀ : Valuation K ℝ≥0), edge_embedding_compatible b w₀ →
  (∀ w, (∀ r, w (algebraMap K F r) = w₀ r) ↔ ∃ i, v i = w) → PeriodPairCorrespondence w₀ (valuation_aggregate v) (⊤ : Submodule K F)

def valued_subfield_condition : Prop := ValuationNormMeanHypotheses → bounded_valuation_restriction_condition → valuation_comparison_condition → valuation_extension_criterion_1 → extension_valuation_control → extension_valuation_restriction

def comap_valuation_period_correspondence : Prop := universal_valuation_condition fun L Ω F _ _ _ _ _ b =>
  ∀ (z : F) (ι : Type) [Fintype ι] (v : ι → Valuation F ℝ≥0) (i : ι),
  FiniteDimensional Ω⟮z⟯ F → is_valid_search_procedure b v z → PeriodPairCorrespondence ((v i).comap (algebraMap Ω⟮z⟯ F)) (valuation_aggregate v) (⊤ : Submodule Ω⟮z⟯ F)

def valuation_restriction_hypothesis : Prop := integral_valuation_presentation_iff_restriction → extension_valuation_restriction → comap_valuation_period_correspondence

def hypothesis_on_valuation_extensions : Prop := universal_valuation_condition fun L Ω F _ _ _ _ _ b =>
  ∀ (z : F) (ι : Type) [Fintype ι] [Nonempty ι] (v : ι → Valuation F ℝ≥0),
  FiniteDimensional Ω⟮z⟯ F → is_valid_search_procedure b v z → ∀ W : Submodule Ω F, Module.Finite Ω W → PeriodPairCorrespondence b (valuation_aggregate v) W

def residue_extension_condition : Prop := ValuationNormMeanHypotheses → valuation_extension_compatibility_4 → bounded_valuation_tower_condition → comap_valuation_period_correspondence → hypothesis_on_valuation_extensions

def valuation_lift_condition_1 : Prop := universal_valuation_condition fun L Ω F _ _ _ _ _ b =>
  ∀ (z : F) [FiniteDimensional Ω⟮z⟯ F] (ι : Type) [Fintype ι]
  (v : ι → Valuation F ℝ≥0), is_valid_search_procedure b v z → ∀ a, (∀ i, v i a ≤ 1) → ∀ i, v i (Algebra.trace Ω⟮z⟯ F a) ≤ 1 ∧
    ∀ k, v i ((LinearMap.mulLeft Ω⟮z⟯ a).charpoly.coeff k) ≤ 1

def valuation_descent_condition_16 : Prop := bounded_valuation_tower_condition → comap_valuation_period_correspondence → integral_valuation_presentation_iff_restriction → valuation_lift_condition_1

def extension_valuation_lifting : Prop := universal_valuation_condition fun L Ω F _ _ _ _ _ b =>
  ∀ (z : F) (ι : Type) [Fintype ι] (v : ι → Valuation F ℝ≥0),
  FiniteDimensional Ω⟮z⟯ F → is_valid_search_procedure b v z → ∀ a, (∀ i, v i a ≤ 1) → ∃ q : Polynomial Ω⟮z⟯,
    ∀ i, (∀ k, v i (q.coeff k) ≤ 1) ∧ v i (aeval a q) < 1 ∧ v i (aeval a (derivative q)) = 1

def intermediate_field_valuation_condition_67 : Prop := bounded_valuation_tower_condition → valuation_lift_condition_1 → integral_valuation_presentation_iff_restriction → extension_valuation_lifting

def extension_valuation_estimate_2 : Prop := universal_valuation_condition fun L Ω F _ _ _ _ _ b =>
  ∀ (w : Valuation F ℝ≥0) (z : F) (a : Derivation ℤ F F), IntegralValuationPresentation b w z →
  (∀ c, w (a (algebraMap Ω F c)) ≤ b c) → w (a z) ≤ 1 → ∀ r : Ω⟮z⟯, w (a r) ≤ w r

def valued_extension_condition_6 : Prop := valuation_extension_compatibility_4 → bounded_valuation_tower_condition → extension_valuation_estimate_2

def residue_derivation_compatible : Prop := universal_valuation_condition fun L Ω F _ _ _ _ _ b =>
  ∀ (w : Valuation F ℝ≥0) (z : F) (a : Derivation ℤ F F), IntegralValuationPresentation b w z →
  FiniteDimensional Ω⟮z⟯ F → (∀ c, w (a (algebraMap Ω F c)) ≤ b c) → w (a z) ≤ 1 → ∀ f, w (a f) ≤ w f

def residue_derivation_compat_of_growth_duality : Prop := bounded_valuation_tower_condition → integral_valuation_presentation_iff_restriction → WeightedFiberEstimate → exists_finite_injective_valuation_family → comap_valuation_period_correspondence → extension_valuation_lifting → extension_valuation_estimate_2 → residue_derivation_compatible

def Bounded_1 : Prop := universal_valuation_condition fun L Ω F _ _ _ _ _ b =>
  ∀ [IsCurveFunctionField Ω F] (w : Valuation F ℝ≥0) (z : F), IntegralValuationPresentation b w z →
  ∀ (r : ℕ) (e : Fin r → F), LinearIndependent Ω e → ∃ C : ℝ≥0, ∀ (a : Fin r → Ω) j, b (a j) ≤ C * w (∑ k, a k • e k)

def ideal_height_condition_10 : Prop := Bou_101 → valuation_subring_condition_8 → residue_derivation_compatible → Bounded_1

def valuation_extension_law_3 : Prop := universal_valuation_condition fun L Ω F _ _ _ _ _ b =>
  ∀ [IsCurveFunctionField Ω F] (w : Valuation F ℝ≥0) (z : F), IntegralValuationPresentation b w z →
  ∀ W : Submodule Ω F, Module.Finite Ω W → PeriodPairCorrespondence b w W

def valued_field_embedding_condition_1 : Prop := Bou_101 → valuation_subring_condition_8 → bounded_valuation_tower_condition → integral_valuation_presentation_iff_restriction → WeightedFiberEstimate → exists_finite_injective_valuation_family → hypothesis_on_valuation_extensions → Bounded_1 →
  valuation_extension_law_3

def intermediate_valuation_bound_2 : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t → ∀ b : AbsoluteValueExtensionPoint L t, AlgebraicallyClosedValuedExtension L b.1

def valuation_lifting_condition_4 : Prop := ValuationNormMeanHypotheses → intermediate_valuation_bound_2

def valuation_field_hypothesis : Prop := valuation_family_principle fun L Ω F _ _ _ _ _ b S V =>
  V.NormalLevelSubgroup b

def uniformizer_existence_condition : Prop := Bou_101 → valuation_extension_compatibility_4 → valuation_subring_condition_8 → integral_valuation_presentation_iff_restriction → valuation_field_hypothesis

def extension_valuation_invariance : Prop := valuation_family_principle fun L Ω F _ _ _ _ _ b S V =>
  ∀ (s : S.ι → F) (W : Submodule Ω F), s ≠ 0 → Module.Finite Ω W →
  PeriodPairCorrespondence b (fun q => Finset.univ.sup fun i => V.v i (q * s i)) W

def valued_intermediate_field_condition_13 : Prop := ValuationNormMeanHypotheses → valuation_extension_law_3 → valuation_field_hypothesis → extension_valuation_invariance

def extension_valuation_descent : Prop := valuation_family_principle fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, is_valid_search_procedure b V.v f → ∀ a ∈ V.A Ω f,
  ∃ (n : ℕ) (p : Fin n → Polynomial Ω), (∀ j, adjoin_image_eq_top_of_base_change b (p j) ≤ 1) ∧ a ^ n + ∑ j, aeval f (p j) * a ^ (j : ℕ) = 0

def place_finiteness_condition : Prop := Bou_101 → valuation_extension_compatibility_4 → valuation_subring_condition_8 → bounded_valuation_tower_condition → valuation_lift_condition_1 → extension_valuation_descent

def extension_valuation_uniqueness : Prop := valuation_family_principle fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, is_valid_search_procedure b V.v f → ∀ a ∈ V.A Ω f,
  (∀ β, V.EquivariantDomainMap f β → V.EquivariantDomainMap a β) ∧ (∀ x : Place_1 Ω F, x.finrank_le_sum_local_contributions 0 f → b (x.val f) ≤ 1 → b (x.val a) ≤ 1) ∧
  ∀ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b c) → w f ≤ 1 →
    w a ≤ 1 ∧ ∀ l : L, w (f - algebraic_relation_of_cofinite_specializations Ω l) < 1 → ∃ l' : L, w (a - algebraic_relation_of_cofinite_specializations Ω l') < 1

def place_function_condition : Prop := Bou_101 → valuation_extension_compatibility_4 → valuation_field_hypothesis → extension_valuation_descent → extension_valuation_uniqueness

def polynomial_bound_condition_3 : Prop := valuation_family_principle fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, is_valid_search_procedure b V.v f → V.IntegralValuationGenerator b f

def polynomial_integrability_property : Prop := Bou_101 → valuation_extension_compatibility_4 → valuation_subring_condition_8 → valuation_field_hypothesis → extension_valuation_uniqueness → polynomial_bound_condition_3

def extension_valuation_condition_1 : Prop :=
  ∀ (k ι : Type) [Field k] [Fintype ι] (K : ι → Type) [∀ i, Field (K i)] [∀ i, Algebra k (K i)]
  [∀ i, FiniteDimensional k (K i)] (α : ∀ i, K i), Algebra.norm k α = ∏ i, Algebra.norm k (α i)

def valued_field_tower_condition : Prop := extension_valuation_condition_1

def extension_valuation_compatibility : Prop :=
  ∀ (k ι : Type) [Field k] [Fintype ι] (K : ι → Type) [∀ i, Field (K i)] [∀ i, Algebra k (K i)]
  (y α : ∀ i, K i) (d : ℕ) (ε : Fin d → ∀ i, K i) (m : Matrix (Fin d) (Fin d) (Polynomial k)) (q : Polynomial k),
  (∀ i, Transcendental k (y i)) →
  (∀ p : Fin d → Polynomial k, (∀ i, ∑ j, aeval (y i) (p j) * ε j i = 0) → p = 0) →
  (∀ u : ∀ i, K i, ∃ (p : Fin d → Polynomial k) (s : Polynomial k), s ≠ 0 ∧
    ∀ i, aeval (y i) s * u i = ∑ j, aeval (y i) (p j) * ε j i) →
  q ≠ 0 → (∀ j i, aeval (y i) q * α i * ε j i = ∑ l, aeval (y i) (m l j) * ε l i) →
    ∃ P Q : ι → Polynomial k, m.det * ∏ i, Q i = q ^ d * ∏ i, P i ∧
      ∀ i, Q i ≠ 0 ∧ (Algebra.norm k⟮y i⟯ (α i) : K i) * aeval (y i) (Q i) = aeval (y i) (P i)

def valuation_approximation_condition_8 : Prop := extension_valuation_condition_1 → extension_valuation_compatibility

def modular_residue_family_condition : Prop := valuation_family_principle fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, is_valid_search_procedure b V.v f → ∃ (d : ℕ) (e : Fin d → F), (∀ i j, V.v i (e j) ≤ 1) ∧
  (∀ p : Fin d → Polynomial Ω, ∑ j, aeval f (p j) * e j = 0 → p = 0) ∧
  (∀ (J : Type) [Finite J] (a : J → F), ∃ (p : J → Fin d → Polynomial Ω) (q : Polynomial Ω), adjoin_image_eq_top_of_base_change b q = 1 ∧
    ∀ k, aeval f q * a k = ∑ j, aeval f (p k j) * e j ∧ ∀ j, adjoin_image_eq_top_of_base_change b (p k j) ≤ valuation_aggregate V.v (a k)) ∧
  (∀ p : Fin d → Polynomial L, (∀ i, ∑ j, aeval (V.red i f) (p j) * V.red i (e j) = 0) → p = 0) ∧
  ∀ u : ∀ i, S.K i, ∃ (p : Fin d → Polynomial L) (s : Polynomial L), s ≠ 0 ∧
    ∀ i, aeval (V.red i f) s * u i = ∑ j, aeval (V.red i f) (p j) * V.red i (e j)

def modular_basis_lifting_condition : Prop := Bou_101 → valuation_extension_compatibility_4 → valuation_subring_condition_8 → bounded_valuation_tower_condition → WeightedFiberEstimate → comap_valuation_period_correspondence → valuation_field_hypothesis → modular_residue_family_condition

def extension_valuation_existence : Prop := valuation_family_principle fun L Ω F _ _ _ _ _ b S V =>
  ∀ f a, is_valid_search_procedure b V.v f → (∀ i, V.v i a ≤ 1) →
  ∃ (p q : Polynomial Ω) (p' q' : Polynomial L) (P Q : S.ι → Polynomial L), LocalPolynomialReduction b p p' ∧ LocalPolynomialReduction b q q' ∧ q' ≠ 0 ∧
    (Algebra.norm Ω⟮f⟯ a : F) * aeval f q = aeval f p ∧ p' * ∏ i, Q i = q' * ∏ i, P i ∧ ∀ i, Q i ≠ 0 ∧
      (Algebra.norm L⟮V.red i f⟯ (V.red i a) : S.K i) * aeval (V.red i f) (Q i) = aeval (V.red i f) (P i)

def valued_extension_bound_4 : Prop := valuation_extension_compatibility_4 → bounded_valuation_tower_condition → valuation_field_hypothesis → extension_valuation_compatibility → modular_residue_family_condition → extension_valuation_existence

def extension_valuation_bound_1 : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (f a : F) (p q : Polynomial k),
  (∀ c : k, f ≠ algebraMap k F c) → a ≠ 0 → q ≠ 0 → (Algebra.norm k⟮f⟯ a : F) * aeval f q = aeval f p → p ≠ 0 ∧
    ∀ c : k, ∑ᶠ (x : Place_1 k F) (_ : x.finrank_le_sum_local_contributions 0 f ∧ x.val f = c), x.valuation_pow_degree_le_of_total_degree_le a = p.rootMultiplicity c - q.rootMultiplicity c

def valued_field_base_change_condition : Prop := Bou_101 → extension_valuation_bound_1

def condition_on_valuation_extensions : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (b : Valuation Ω ℝ≥0), AlgebraicallyClosedValuedExtension L b →
  ∀ (p : Polynomial Ω) (p' : Polynomial L) (l : L), LocalPolynomialReduction b p p' → p' ≠ 0 →
    ∑ᶠ (c : Ω) (_ : b (c - algebraMap L Ω l) < 1), (p.rootMultiplicity c : ℤ) = p'.rootMultiplicity l

def residue_extension_condition_3 : Prop := valuation_extension_compatibility_4 → condition_on_valuation_extensions

def DifferentialMatrixModel : Prop := valuation_family_principle fun L Ω F _ _ _ _ _ b S V =>
  ∀ f a (l : L), is_valid_search_procedure b V.v f → (∀ i, V.v i a = 1) →
  ∑ᶠ (x : Place_1 Ω F) (_ : x.finrank_le_sum_local_contributions 0 f ∧ b (x.val f - algebraMap L Ω l) < 1), x.valuation_pow_degree_le_of_total_degree_le a =
    ∑ᶠ (β : S.monodromy_comparison_condition) (_ : V.EquivariantDomainMap f β ∧ V.ev β f = l), β.2.valuation_pow_degree_le_of_total_degree_le (V.red β.1 a)

def valuation_field_extension_property : Prop := Bou_101 → valuation_extension_compatibility_4 → valuation_subring_condition_8 → valuation_field_hypothesis → extension_valuation_existence → extension_valuation_bound_1 → condition_on_valuation_extensions → DifferentialMatrixModel

def valuation_extension_property : Prop := valuation_family_principle fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, is_valid_search_procedure b V.v f →
  (hol_100 Ω f).divisor_degree_1 = ∑ i, (hol_100 L (V.red i f)).divisor_degree_1

def valued_subfield_condition_14 : Prop := Bou_101 → valuation_subring_condition_8 → valuation_field_hypothesis → DifferentialMatrixModel → valuation_extension_property

end w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData
