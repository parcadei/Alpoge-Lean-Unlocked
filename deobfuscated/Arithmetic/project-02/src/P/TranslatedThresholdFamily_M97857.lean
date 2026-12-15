import P.CompactChartDensityGluing_M43991

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Data_1

open Module IntermediateFieldIndependence_2 IntermediateField RingExpr IntegralZeroSetBounds Filter DynamicalSetting_1 Val
open scoped Classical NNReal

set_option linter.unusedVariables false

def polynomial_fiber_hypothesis : Prop := ∀ (k : Type) [Field k] (β : Valuation k ℝ≥0) (L : ℕ) (Λ : Finset ℕ) (p : Polynomial k) (c e : k)
  (t : ℝ), β (L.factorial : k) = 1 → (∀ l ∈ Λ, l ≤ L) → p.natDegree < Λ.card → e ≠ 0 →
    (∀ l ∈ Λ, hom_100 β (p.eval (c + l * e)) ≤ t) → pow_dvd_of_mem_sup_span (hom_100 β) p c (β e) ≤ t

def Regular_1 : Prop := frame_uniformity fun k K _ _ _ X _ b => ∀ w : ℕ, ∀ φ ∈ X.R w 0,
  (∀ w' : ℕ, ∀ ψ ∈ X.R w' 0, φ * ψ ∈ X.R (w + w' : ℕ) 0) ∧
  (∀ ψ ∈ X.R w 0, φ * X.D ψ - ψ * X.D φ ∈ X.R (2 * w + 1 : ℕ) 0) ∧
  (∀ y : Place_1 k K, y.finrank_le_sum_local_contributions 0 X.x → y.finrank_le_sum_local_contributions 0 (φ * exists_real_invertible_intertwiner X b ^ w)) ∧
  ∀ y : Place_1 k K, y.finrank_le_sum_local_contributions 0 X.x → y.val X.x ∉ Set.range b → y.finrank_le_sum_local_contributions 0 φ ∧ y.finrank_le_sum_local_contributions 0 (X.D φ)

def absolute_value_coordinate_condition : Prop := frame_uniformity fun k K _ _ _ X _ b => ∀ (β : Valuation k ℝ≥0) (N w : ℕ), finrank_adjoin_le_card_of_galois_labels X ≤ N →
  β (N.factorial : k) = 1 → ∀ φ ∈ X.R w 0, (φ ≠ 0 → 0 < first_factor_relation_of_product (hom_100 β) X b w φ) ∧ ∀ y : Place_1 k K, y.finrank_le_sum_local_contributions 0 X.x →
    y.val X.x ∉ Set.range b → hom_100 β (y.val φ) * (⨅ l, hom_100 β (y.val X.x - b l)) ^ w ≤ first_factor_relation_of_product (hom_100 β) X b w φ

def polynomial_variable_bound_1 : Prop := frame_uniformity fun k K _ _ _ X s b => ∀ (β : Valuation k ℝ≥0) (L w : ℕ), 0 < w → InvariantPairApproximation X s w L →
  β (L.factorial : k) = 1 → ∀ φ ∈ X.R w 0, ∀ t : ℝ, 0 ≤ t →
    (∀ y ∈ eq_zero_of_grid_vanishing X b L, hom_100 β (y.val φ) * (⨅ l, hom_100 β (y.val X.x - b l)) ^ w ≤ t) → first_factor_relation_of_product (hom_100 β) X b w φ ≤ t

def uniform_place_condition_1 (p : ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (_ : Frame k K) (s : ℕ) (_ : Fin s → k)
    (_ _ M : ℕ) (_ : Fin M → Place_1 k K) (r : ℕ), (Fin r → K) → Prop) : Prop :=
  frame_uniformity fun k K _ _ _ X s b => ∀ (L w M : ℕ) (Q : Fin M → Place_1 k K) (r : ℕ) (f : Fin r → K), 0 < w →
    InvariantPairApproximation X s w L → Set.range Q = eq_zero_of_grid_vanishing X b L → (∀ i, f i ∈ X.R w 0) → p k K X s b L w M Q r f

def FieldPointFunctor : Prop := uniform_place_condition_1 fun k K _ _ _ X s b L w M Q r f =>
  (LinearIndependent k f → LinearIndependent k (derivation_bound_of_polynomial_system Q f)) ∧
  (∀ (r' : ℕ) (g : Matrix (Fin r') (Fin r) k), derivation_bound_of_polynomial_system Q (fun i => ∑ j, g i j • f j) = g * derivation_bound_of_polynomial_system Q f ∧
    derivation_bound_of_polynomial_system Q (fun i => X.D (∑ j, g i j • f j)) = g * derivation_bound_of_polynomial_system Q fun j => X.D (f j)) ∧
  ∀ v : AbsoluteValue k ℝ, (∀ j, ∃ c, c ≠ 0 ∧ wt v b (fun j => (Q j).val X.x) w j = v c) ∧
    (IsNonarchimedean v → v (L.factorial : k) = 1 → ∀ a,
      first_factor_relation_of_product v X b w (∑ i, a i • f i) = isi_100 v (derivation_bound_of_polynomial_system Q f) (wt v b (fun j => (Q j).val X.x) w) a)

def FinsetEnumeration : Prop := frame_uniformity fun k K _ _ _ X _ b => ∀ L, ∃ (M : ℕ) (Q : Fin M → Place_1 k K), Set.range Q = eq_zero_of_grid_vanishing X b L

def RelatedMatrixImages : Prop := uniform_place_condition_1 fun k K _ _ _ X s b L w M Q r f => Dua_100 X w f →
  (∃ (σ : Fin r → Fin M) (f' : Fin r → K), Dua_100 X w f' ∧ (derivation_bound_of_polynomial_system Q f').submatrix id σ = 1) ∧
  ∀ (σ : Fin r → Fin M) (f' : Fin r → K), Dua_100 X w f' → (derivation_bound_of_polynomial_system Q f').submatrix id σ = 1 →
    ((derivation_bound_of_polynomial_system Q f).submatrix id σ).det ≠ 0 ∧ derivation_bound_of_polynomial_system Q f = (derivation_bound_of_polynomial_system Q f).submatrix id σ * derivation_bound_of_polynomial_system Q f' ∧
      ∀ T : Subfield k, (∀ i j, derivation_bound_of_polynomial_system Q f i j ∈ T) → ∀ i j, derivation_bound_of_polynomial_system Q f' i j ∈ T

def monodromy_multiplicity_criterion (p : ∀ (S : ValuativeRankOneBounds) (k K : Type) [Field k] [Field K] [Algebra k K], ApproximateRootTranslations k K S → Prop) : Prop :=
  ∀ (S : ValuativeRankOneBounds) (k K : Type) [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] (D : ApproximateRootTranslations k K S), D.PolynomialBranchConditions → p S k K D

def local_height_condition : Prop := monodromy_multiplicity_criterion fun S k K _ _ _ D => ∀ v : AbsoluteValue k ℝ, IsNonarchimedean v → ∀ ν : Fin S.g,
  (∀ t, ∃ c, (D.one_le_valuation_of_integral_ratios ν).polynomial_parameter_weight v ν t = v c) ∧ 0 < valuation_constant v ((D.one_le_valuation_of_integral_ratios ν).enumerate_value_tests ν) ((D.one_le_valuation_of_integral_ratios ν).polynomial_parameter_weight v ν) ∧
    ∀ η, η ∈ homogeneous_relations_of_aeval_kernel v D.X S.n₀ S.n₁ (D.G ν) (D.q ν) ν ↔
      ∃ a, isi_100 v ((D.one_le_valuation_of_integral_ratios ν).enumerate_value_tests ν) ((D.one_le_valuation_of_integral_ratios ν).polynomial_parameter_weight v ν) a ≤ 1 ∧ η = ∑ i, a i • D.G ν 2 i

def prime_power_window_absolute_value_bound : Prop := monodromy_multiplicity_criterion fun S k K _ _ _ D => ∀ v : AbsoluteValue k ℝ, IsNonarchimedean v →
  v (S.L.factorial : k) = 1 → ∀ ν : Fin S.g, 0 ≤ (D.one_le_valuation_of_integral_ratios ν).delta v (wt v D.b D.exists_exponential_counting_parameters.ξ) ∧ 0 ≤ (D.one_le_valuation_of_integral_ratios ν).exists_aeval_compatible_specialization v ν ∧
    ValuationOperatorBounds v D.X D.b S.n₀ S.n₁ (D.G ν) (D.q ν) ν D.u ((D.one_le_valuation_of_integral_ratios ν).delta v (wt v D.b D.exists_exponential_counting_parameters.ξ)) ((D.one_le_valuation_of_integral_ratios ν).exists_aeval_compatible_specialization v ν) ∧
    ∀ θ, 0 ≤ θ → ValuationOperatorBounds v D.X D.b S.n₀ S.n₁ (D.G ν) (D.q ν) ν D.u 0 θ →
      (D.one_le_valuation_of_integral_ratios ν).delta v (wt v D.b D.exists_exponential_counting_parameters.ξ) = 0 ∧ (D.one_le_valuation_of_integral_ratios ν).exists_aeval_compatible_specialization v ν ≤ θ

def absolute_value_comparison_2 : Prop := ∀ (S : ValuativeRankOneBounds) (K : Type) [Field K] (A : Subfield K) (z : OppositeUnipotentFactorization K S) (ν : ℕ)
  (ω : supported_on K → ℕ → Fin S.M → ℝ), z.point_lies_in_open A → (∀ w j, Mat_100 A fun τ => ω τ w j) →
    EvenFourPointInequality A (fun τ => (z.map τ.φ).exists_aeval_compatible_specialization τ.v ν) ∧ EvenFourPointInequality A fun τ => (z.map τ.φ).delta τ.v (ω τ)

def adjoint_span_and_even_four_point_bounds : Prop := ∀ (K : Type) [Field K] (A : Subfield K),
  (∀ (s M w : ℕ) (b : Fin s → K) (ξ : Fin M → K), (∀ i, b i ∈ A) → (∀ j, ξ j ∈ A) → ∀ j,
    Mat_100 A fun τ => wt τ.v (fun i => τ.φ (b i)) (fun j => τ.φ (ξ j)) w j) ∧
  ∀ (S : ValuativeRankOneBounds) (z : FiniteScaleParameters K S), z.point_lies_in_open A → EvenFourPointInequality A (fun τ => (z.map τ.φ).submodule_dimension_bound_of_span τ.v) ∧ EvenFourPointInequality A fun τ => (z.map τ.φ).local_exponent_sum_sub_correction τ.v

def Tangent_1 : Prop := ∀ (k : Type) [Field k] (s r n' : ℕ) (p : Fin n' → MvPolynomial (Fin s) ℤ) (b : Fin s → k)
  (u : Fin r → Fin s → k), (polynomial_direction_condition p b u → ∀ d : Derivation ℤ k k, ∃ c : Fin r → k, ∀ i, d (b i) = ∑ a, c a * u a i) ∧
  ∀ (I k' : Type) [Field k'] (U : Filter I) (φ : I → k → k'), EventuallyFieldHom U (B := fun _ => k') φ →
    ∀ᶠ i in U, polynomial_direction_condition p (fun j => φ i (b j)) (fun a j => φ i (u a j)) ↔ polynomial_direction_condition p b u

def local_height_bound_1 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t →
  ∃ d : Derivation ℤ Ω Ω, d t = 1 ∧ ∀ c, d (algebraMap L Ω c) = 0

def valued_extension_condition_1 : Prop := universal_witt_condition fun L Ω F _ _ _ _ _ _ t C => ∀ (s N w M r : ℕ) (b : Fin s → Ω) (Q : Fin M → Place_1 Ω F)
  (f : Fin r → F), PolynomialIdentityWitness C.X b → 0 < w → InvariantPairApproximation C.X s w N → Set.range Q = eq_zero_of_grid_vanishing C.X b N → Dua_100 C.X w f →
  is_bounded_subspace (C.ν w) (C.X.R w 0) → ∀ ψ : AbsoluteValueExtensionPoint L t → ℝ,
    (∀ β, ψ β = Real.log (valuation_constant (measure_estimate_of_continuous_graph β.1) (derivation_bound_of_polynomial_system Q f) (wt (measure_estimate_of_continuous_graph β.1) b (fun j => (Q j).val C.X.x) w))) →
      Isn_100 ψ ∧ mul_volume_ball_le_lintegral_of_circle_average ψ = -weighted_subspace_height (C.ν w) (C.X.R w 0)

def TranslatedThresholdFamily : Prop := monodromy_multiplicity_criterion fun S Ω F _ _ _ D => ∀ (L : Type) [Field L] [Algebra L Ω] (t : Ω) (n' : ℕ)
  (p : Fin n' → MvPolynomial (Fin S.s) ℤ), TrivialPolynomialReduction L t → polynomial_degree_bound_6 S.g S.n₀ S.n₁ S.A → polynomial_direction_condition p D.b D.u →
    Isn_100 (fun β : AbsoluteValueExtensionPoint L t => D.exists_exponential_counting_parameters.submodule_dimension_bound_of_span (measure_estimate_of_continuous_graph β.1)) → 0 ≤ mul_volume_ball_le_lintegral_of_circle_average fun β : AbsoluteValueExtensionPoint L t => D.exists_exponential_counting_parameters.local_exponent_sum_sub_correction (measure_estimate_of_continuous_graph β.1)

def local_absolute_value_bound_2 : Prop := frame_extension_condition fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ X₀ X sp => ∀ (S : ValuativeRankOneBounds) (D : ApproximateRootTranslations k₀ F₀ S), D.X = X₀ →
  D.PolynomialBranchConditions → ∀ᶠ i in U, (D.push (X i) (φ i) (Φ i) (sp i)).PolynomialBranchConditions ∧ (D.push (X i) (φ i) (Φ i) (sp i)).exists_exponential_counting_parameters = D.exists_exponential_counting_parameters.map (φ i)

def absolute_value_profile_condition {E : Type} [Field E] [NumberField E] [Algebra E base_field] (T : Ext E) (y : AbsoluteValue base_field ℝ → ℝ) : Prop :=
  (Function.support fun v => y (T.fin v)).Finite

def sub_100 : Prop := finite_tuple_predicate fun I U K _ φ κ _ a => ∀ (S : ValuativeRankOneBounds) (F : Type) [Field F] [Algebra K F] [IsCurveFunctionField K F]
  (D : ApproximateRootTranslations K F S) (n' : ℕ) (p : Fin n' → MvPolynomial (Fin S.s) ℤ) (A : Subfield K), D.PolynomialBranchConditions →
  polynomial_degree_bound_6 S.g S.n₀ S.n₁ S.A → polynomial_direction_condition p D.b D.u → D.exists_exponential_counting_parameters.point_lies_in_open A → ∀ ε > (0 : ℝ), ∃ (C : ℝ) (Z : Finset K), (Z : Set K) ⊆ A ∧
    ∀ᶠ i in U, valued_extension_condition.number_field_descent fun E _ _ _ => ∀ T : Ext E, (∀ c ∈ Z, GeneratedFunctionAlgebra E (φ i c)) →
      absolute_value_profile_condition T (fun v => (D.exists_exponential_counting_parameters.map (φ i)).local_exponent_sum_sub_correction v) ∧
        -(finrank ℚ E * (ε * ht (fun t => φ i (a t)) + C)) ≤ T.lie_word_functional_of_graph_condition fun v => (D.exists_exponential_counting_parameters.map (φ i)).local_exponent_sum_sub_correction v

def translated_threshold_height_condition : Prop := valued_extension_condition.number_field_descent fun E _ _ _ => ∀ T : Ext E, (∀ v, IsNonarchimedean (T.fin v)) ∧
  (∀ y y', absolute_value_profile_condition T y → absolute_value_profile_condition T y' → absolute_value_profile_condition T (fun v => y v + y' v) ∧ T.lie_word_functional_of_graph_condition (fun v => y v + y' v) = T.lie_word_functional_of_graph_condition y + T.lie_word_functional_of_graph_condition y' ∧
    ∀ c : ℝ, (∀ v, y (T.inf v) ≤ y' (T.inf v) + c) → (∀ v, y (T.fin v) ≤ y' (T.fin v)) →
      T.lie_word_functional_of_graph_condition y ≤ T.lie_word_functional_of_graph_condition y' + finrank ℚ E * c) ∧
  (∀ y (c : ℝ), absolute_value_profile_condition T y → absolute_value_profile_condition T (fun v => c * y v) ∧ T.lie_word_functional_of_graph_condition (fun v => c * y v) = c * T.lie_word_functional_of_graph_condition y) ∧
  (∀ (ι : Type) [Fintype ι] (y : ι → AbsoluteValue base_field ℝ → ℝ), (∀ i, absolute_value_profile_condition T (y i)) →
    absolute_value_profile_condition T (fun v => ∑ i, y i v) ∧ T.lie_word_functional_of_graph_condition (fun v => ∑ i, y i v) = ∑ i, T.lie_word_functional_of_graph_condition (y i)) ∧
  ∀ a, GeneratedFunctionAlgebra E a → absolute_value_profile_condition T (fun v => Real.log (v a)) ∧ T.lie_word_functional_of_graph_condition (fun v => Real.log (v a)) = 0

def siegel_family_valued_extension_condition : Prop := ∀ (κ : Type) [Fintype κ] (a : κ → base_field) (h : ℝ), (∀ t, ht ![a t] ≤ h) → ht a ≤ Fintype.card κ * h

def measure_regular_on : Prop := ∀ N : ℕ, ∃ A : ℝ, 0 ≤ A ∧ valued_extension_condition.number_field_descent fun E _ _ _ => ∀ (T : Ext E) (s : ℕ) (b : Fin s → base_field)
  (i j : Fin s) (l : ℕ) (ξ : base_field), s ≤ N → l ≤ N → (∀ i, GeneratedFunctionAlgebra E (b i)) → ξ = b i + l * (b j - b i) → ξ ∉ Set.range b →
    absolute_value_profile_condition T (fun v => -Real.log (⨅ l, v (ξ - b l))) ∧
      T.lie_word_functional_of_graph_condition (fun v => -Real.log (⨅ l, v (ξ - b l))) ≤ finrank ℚ E * (A * (ht b + 1))

structure RootTranslationBounds {E K : Type} [Field E] [NumberField E] [Algebra E base_field] [Field K] [Algebra base_field K] (T : Ext E)
    {S : ValuativeRankOneBounds} (D : ApproximateRootTranslations base_field K S) (N : ℕ) (f : Fin (dim S.g S.m) → K) (y l : AbsoluteValue base_field ℝ → ℝ) : Prop where
  fs : absolute_value_profile_condition T y ∧ absolute_value_profile_condition T l
  compact_chart_density_gluing : ∀ v ∈ Set.range T.inf ∪ Set.range T.fin, ∀ Q : Fin (dim S.g S.m) → Place_1 base_field K, (∀ j, (Q j).finrank_le_sum_local_contributions 0 D.X.x) →
    Real.exp (l v) * frame_local_height v D.X D.b S.m f Q ≤ 1
  inf : ∀ v, (2 * S.g - 2) * coordinate_pow_mem_of_homogeneous_system (T.inf v) D.b D.u S.r ≤ y (T.inf v)
  fin : ∀ v, (2 * S.g - 2) * coordinate_pow_mem_of_homogeneous_system (T.fin v) D.b D.u S.r ≤ y (T.fin v) ∨ T.fin v (N.factorial : base_field) = 1 ∧
    ∃ (ν : Fin S.g) (θ : ℝ), 0 ≤ θ ∧ ValuationOperatorBounds (T.fin v) D.X D.b S.n₀ S.n₁ (D.G ν) (D.q ν) ν D.u 0 θ ∧ (2 * S.g - 2) *
      (θ + coordinate_pow_mem_of_homogeneous_system (T.fin v) D.b D.u S.r - coordinate_pow_mem_of_homogeneous_system (T.fin v) D.b D.u 1) + 3 * ν * local_component_lifting (T.fin v) (D.q ν) ≤ y (T.fin v)

def weighted_coordinate_height_formula : Prop := uniform_place_condition_1 fun k K _ _ _ X s b L w M Q r f => ∀ v : AbsoluteValue k ℝ,
  weighted_coordinate_height v X b L w f = valuation_constant v (derivation_bound_of_polynomial_system Q f) (wt v b (fun j => (Q j).val X.x) w)

def frame_approximation_condition {K : Type} [Field K] [Algebra base_field K] (X : Frame base_field K) {s g : ℕ} (b : Fin s → base_field) (L : ℕ) (f : Fin g → K)
    (Z : Finset base_field) (V : ℝ) : Prop := Dua_100 X 1 f ∧ valued_extension_condition.number_field_descent fun E _ _ _ => ∀ T : Ext E, (∀ a ∈ Z, GeneratedFunctionAlgebra E a) →
  absolute_value_profile_condition T (fun v => -Real.log (weighted_coordinate_height v X b L 1 f)) ∧ T.lie_word_functional_of_graph_condition (fun v => -Real.log (weighted_coordinate_height v X b L 1 f)) = finrank ℚ E * V

def IterateUpperBound : Prop := ∀ (K : Type) [Field K] [Algebra base_field K] [IsCurveFunctionField base_field K] (X : Frame base_field K) (s g L : ℕ)
  (b : Fin s → base_field), PolynomialIdentityWitness X b → InvariantPairApproximation X s 1 L → (prime_matrix_condition_of_siegel_geometry base_field K = g → 2 ≤ g → ∃ f : Fin g → K, Dua_100 X 1 f) ∧
    ∀ f : Fin g → K, Dua_100 X 1 f → ∃ Z V, frame_approximation_condition X b L f Z V

def cone_system_linear_height_bound : Prop := ∀ g L : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ (K : Type) [Field K] [Algebra base_field K] [IsCurveFunctionField base_field K]
  (X : Frame base_field K) (s : ℕ) (b : Fin s → base_field) (V : ℝ), PolynomialIdentityWitness X b → InvariantPairApproximation X s 1 L → ConePolynomialSystem X b g L V →
    V ≤ A * (ht b + 1)

def arithmetic_growth_condition : Prop := valued_extension_condition.number_field_descent fun E _ _ _ => ∀ (T : Ext E) (S : ValuativeRankOneBounds) (K : Type) [Field K] [Algebra base_field K]
  [IsCurveFunctionField base_field K] (D : ApproximateRootTranslations base_field K S) (N : ℕ) (f : Fin (dim S.g S.m) → K) (f₁ : Fin S.g → K) Z V y l, D.PolynomialBranchConditions →
  S.L ≤ N → Dua_100 D.X S.m f → frame_approximation_condition D.X D.b S.L₁ f₁ Z V → (∀ a ∈ Z, GeneratedFunctionAlgebra E a) → (∀ i j, GeneratedFunctionAlgebra E (derivation_bound_of_polynomial_system D.Q' f i j)) →
  (∀ i j, GeneratedFunctionAlgebra E (derivation_bound_of_polynomial_system D.Q₁ f₁ i j)) → RootTranslationBounds T D N f y l → absolute_value_profile_condition T (fun v => D.exists_exponential_counting_parameters.local_exponent_sum_sub_correction v) →
    T.lie_word_functional_of_graph_condition (fun v => D.exists_exponential_counting_parameters.local_exponent_sum_sub_correction v) + T.lie_word_functional_of_graph_condition l ≤ S.m * (S.m - 1) / 2 * T.lie_word_functional_of_graph_condition y + finrank ℚ E * V

def valued_intermediate_field_condition : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] (z : Fin 2 → K),
  adjoin k (Set.range z) = ⊤ → ∃ (j : Fin 2) (l l' : ℕ) (X : Frame k K) (s : ℕ) (b : Fin s → k),
    X.x = l' + (z j - l)⁻¹ ∧ PolynomialIdentityWitness X b ∧ BlockNormalForm X b ∧ ∀ i, b i ≠ 0

def global_height_bound_1 : Prop := frame_uniformity fun k K _ _ _ X _ b => ∀ (z : Fin 2 → K) (J : ℕ × ℕ × ℕ) (w : ℕ),
  (J.1 : k) ∉ Set.range b → ∃ μ : K →ₗ[k] k, ∀ φ ∈ X.R w 0, μ φ = exists_eq_of_mixed_moments X z J φ

def dedekind_height_condition_12 : Prop := frame_uniformity fun k K _ _ _ X _ b => ∀ (z : Fin 2 → K) (w : ℕ), adjoin k (Set.range z) = ⊤ →
  ∀ φ ∈ X.R w 0, (∀ J : ℕ × ℕ × ℕ, (J.1 : k) ∉ Set.range b → exists_eq_of_mixed_moments X z J φ = 0) → φ = 0

def weighted_sum_condition_1 : Prop := frame_uniformity fun k K _ _ _ X _ b => ∀ (z : Fin 2 → K) (w r : ℕ) (f : Fin r → K), Dua_100 X w f →
  (adjoin k (Set.range z) = ⊤ → ∃ J : Fin r → ℕ × ℕ × ℕ, (∀ j, ((J j).1 : k) ∉ Set.range b) ∧
    (Matrix.of fun i j => exists_eq_of_mixed_moments X z (J j) (f i)).det ≠ 0) ∧
  ∀ J : Fin r → ℕ × ℕ × ℕ, (∀ j, ((J j).1 : k) ∉ Set.range b) → (Matrix.of fun i j => exists_eq_of_mixed_moments X z (J j) (f i)).det ≠ 0 →
    (∃ e : Fin r → K, Dua_100 X w e ∧ ∀ i j, exists_eq_of_mixed_moments X z (J j) (e i) = if i = j then 1 else 0) ∧
    (∀ f' : Fin r → K, Dua_100 X w f' → (Matrix.of fun i j => exists_eq_of_mixed_moments X z (J j) (f' i)).det ≠ 0) ∧
    ∀ φ ∈ X.R w 0, ∀ ψ ∈ X.R w 0, (∀ j, exists_eq_of_mixed_moments X z (J j) φ = exists_eq_of_mixed_moments X z (J j) ψ) → φ = ψ

def submodule_group_condition_8 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] (z : Fin 2 → K) (g n₀ n₁ : ℕ),
  adjoin k (Set.range z) = ⊤ → (Frame k K → prime_matrix_condition_of_siegel_geometry k K = g) → 2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → ∃ (N L : ℕ) (X : Frame k K)
    (s : ℕ) (b : Fin s → k) (e : ∀ w, Fin (dim g w) → K), BlockNormalForm X b ∧ FunctionFieldFrameBounds g n₀ n₁ N L z X b e

def padic_subfield_valuation_condition : Prop := frame_extension_condition fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ X₀ X sp => ∀ (g n₀ n₁ N L : ℕ) (z : Fin 2 → F₀) (s : ℕ)
  (b : Fin s → k₀) (e : ∀ w, Fin (dim g w) → F₀), FunctionFieldFrameBounds g n₀ n₁ N L z X₀ b e →
    ∀ᶠ i in U, FunctionFieldFrameBounds g n₀ n₁ N L (fun j => Φ i (z j)) (X i) (fun j => φ i (b j)) fun w j => Φ i (e w j)

def bounded_lattice_pairs_of_mem : Prop := ultrafilter_extension_principle fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ (g n₀ n₁ N L : ℕ) (z : Fin 2 → F₀) (s : ℕ)
  (b : Fin s → k₀) (X : ∀ i, Frame k (F i)) (e : ∀ i w, Fin (dim g w) → F i),
  (∀ᶠ i in U, FunctionFieldFrameBounds g n₀ n₁ N L (fun j => Φ i (z j)) (X i) (fun j => φ i (b j)) (e i)) →
    ∃ (X₀ : Frame k₀ F₀) (e₀ : ∀ w, Fin (dim g w) → F₀), FunctionFieldFrameBounds g n₀ n₁ N L z X₀ b e₀ ∧
      ∀ᶠ i in U, (X i).x = Φ i X₀.x ∧ ∀ w ∈ homogeneous_elimination_estimate n₀ n₁, ∀ j, e i w j = Φ i (e₀ w j)

def uniform_galois_plane_property (n : ℕ) (p : ∀ (F K : Type) [Field F] [NumberField F] [Algebra F base_field] [Field K] [Algebra base_field K],
    GaloisEquivariantPlaneData F K n → Prop) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Algebra F base_field] [Field K] [Algebra base_field K]
  [IsCurveFunctionField base_field K] (C : GaloisEquivariantPlaneData F K n), p F K C

def is_adapted_family : Prop := ∀ n, uniform_galois_plane_property n fun F K _ _ _ _ _ C => ∀ (g n₀ n₁ N L : ℕ) (X : Frame base_field K) (s : ℕ)
  (b : Fin s → base_field) (e : ∀ w, Fin (dim g w) → K), FunctionFieldFrameBounds g n₀ n₁ N L C.z X b e → BlockNormalForm X b →
    (∀ (γ : base_field ≃ₐ[F] base_field) i, ∃ j, γ (b i) = b j) ∧ C.cartier_image_condition F X.x ∧ ∀ w ∈ homogeneous_elimination_estimate n₀ n₁, ∀ j, C.cartier_image_condition F (e w j)

def PadicPointProximity : Prop := finite_tuple_predicate fun I U' k₀ _ φ κ _ a => ∀ (U : Ultrafilter I) (F₀ : Type) (K : I → Type) [Field F₀]
  [Algebra k₀ F₀] [∀ i, Field (K i)] [∀ i, Algebra base_field (K i)] [IsCurveFunctionField k₀ F₀] [∀ i, IsCurveFunctionField base_field (K i)]
  (Φ : ∀ i, F₀ → K i) (X₀ : Frame k₀ F₀) (X : ∀ i, Frame base_field (K i)) (g n₀ n₁ N L : ℕ) (z : Fin 2 → F₀) (s : ℕ)
  (b : Fin s → k₀) (e : ∀ w, Fin (dim g w) → F₀), U' = U → TwoPointTestFunction U φ Φ → (∀ᶠ i in U, (X i).x = Φ i X₀.x) →
  FunctionFieldFrameBounds g n₀ n₁ N L z X₀ b e → ∃ C : ℝ, ∀ᶠ i in U, valued_extension_condition.number_field_descent fun F _ _ _ => (∀ t, GeneratedFunctionAlgebra F (φ i (a t))) →
    ∃ M : ℕ, M ≠ 0 ∧ Real.log M ≤ finrank ℚ F * (C * (ht (fun t => φ i (a t)) + 1)) ∧ ∀ v : AbsoluteValue base_field ℝ,
      IsNonarchimedean v → v (L.factorial : base_field) = 1 → ∀ w ∈ homogeneous_elimination_estimate n₀ n₁,
        SquareCornerBounds v (X i) (fun j => φ i (b j)) w (fun j => Φ i (e w j)) (-Real.log (v M))

def zmod_finset_condition : Prop := ∀ g n n₀ n₁ : ℕ, 2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → ∃ (N : ℕ) (A : ℝ), 0 ≤ A ∧
  uniform_galois_plane_property n fun F K _ _ _ _ _ C => prime_matrix_condition_of_siegel_geometry base_field K = g → ∃ (L : ℕ) (X : Frame base_field K) (s : ℕ) (b : Fin s → base_field)
    (e : ∀ w, Fin (dim g w) → K), FunctionFieldFrameBounds g n₀ n₁ N L C.z X b e ∧ projective_point_field_condition C g n₀ n₁ N X b e A

def parameterized_matrix_condition (p : ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (g _ _ _ s r _ _ _ : ℕ) (_ : Frame k K)
    (_ : Fin s → k) (_ : ∀ w, Fin (dim g w) → K), (Fin r → Fin s → k) → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] (g n₀ n₁ m s r N L L' L₁ : ℕ) (z : Fin 2 → K)
    (X : Frame k K) (b : Fin s → k) (e : ∀ w, Fin (dim g w) → K) (u : Fin r → Fin s → k),
    FunctionFieldFrameBounds g n₀ n₁ N L z X b e → 2 ≤ m → InvariantPairApproximation X s m L' → InvariantPairApproximation X s 1 L₁ → p k K g n₀ n₁ m s r L L' L₁ X b e u

def valuation_extension_property_5 : Prop := parameterized_matrix_condition fun k K _ _ _ g n₀ n₁ m s r L L' L₁ X b e u => ∀ (A : ℕ) (q : Fin g → k)
  (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) k), (∀ ν, q ν ≠ 0 ∧ ∀ w ∈ homogeneous_elimination_estimate n₀ n₁, (c ν w).det ≠ 0) →
    ∃ M M' M₁ σ σ' σ₁ f f₁ Q Q' Q₁, ApproximateRootTranslations.PolynomialBranchConditions (S := ⟨g, n₀, n₁, A, m, s, r, M, M', M₁, L, L', L₁, σ, σ', σ₁⟩)
      ⟨X, b, u, q, fun ν w i => ∑ j, c ν w i j • e w j, f, f₁, Q, Q', Q₁⟩

def FinitePrefixPermutation : Prop := parameterized_matrix_condition fun k K _ _ _ g n₀ n₁ m s r L L' L₁ X b e u => ∀ (f' : Fin (dim g m) → K)
  (f₁' : Fin g → K), Dua_100 X m f' → Dua_100 X 1 f₁' → ∃ Z : Finset k, ∀ T : Subfield k, (∀ a ∈ Z, a ∈ T) →
    ∀ (A : ℕ) (q : Fin g → k) (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) k) M M' M₁ σ σ' σ₁ f f₁ Q Q' Q₁,
    (∀ ν, q ν ∈ T) → (∀ ν w i j, c ν w i j ∈ T) →
    ∀ D : ApproximateRootTranslations k K ⟨g, n₀, n₁, A, m, s, r, M, M', M₁, L, L', L₁, σ, σ', σ₁⟩,
      D = ⟨X, b, u, q, fun ν w i => ∑ j, c ν w i j • e w j, f, f₁, Q, Q', Q₁⟩ → D.PolynomialBranchConditions →
        D.exists_exponential_counting_parameters.point_lies_in_open T ∧ (∀ i j, derivation_bound_of_polynomial_system Q' f' i j ∈ T) ∧ ∀ i j, derivation_bound_of_polynomial_system Q₁ f₁' i j ∈ T

def prime_decomposition_condition : Prop := ∀ (g n n₀ n₁ A N L₁ m s n' : ℕ) (A₀ ε : ℝ) (p : Fin n' → MvPolynomial (Fin s) ℤ), 0 ≤ A₀ →
  polynomial_degree_bound_6 g n₀ n₁ A → 2 ≤ m → 0 < ε → ∃ A₂ : ℝ, uniform_galois_plane_property n fun F K _ _ _ _ _ C => ∀ (L : ℕ) (X : Frame base_field K)
    (b : Fin s → base_field) (e : ∀ w, Fin (dim g w) → K) (r : ℕ) (u : Fin r → Fin s → base_field) (f₁ : Fin g → K) Z V,
      FunctionFieldFrameBounds g n₀ n₁ N L C.z X b e → (N + 1) ^ 2 ≤ L₁ → frame_approximation_condition X b L₁ f₁ Z V → ht b ≤ A₀ * (C.H + 1) → polynomial_direction_condition_1 p b u →
        approximation_condition g n₀ n₁ N m X b e u ε (V + ε * (C.H + 1) + A₂)

def valuation_matches_extension : Prop := approximation_bound_of_polynomial_direction

def number_field_absolute_value_condition_95 : Prop := valuation_extension_compatibility_4 → polynomial_fiber_hypothesis
def polynomial_relation_principle : Prop := Bou_101 → ideal_growth_bound → Regular_1
def archimedean_bound_condition_6 : Prop := Bou_101 → Val.EquivariantRadialContraction → Regular_1 → absolute_value_coordinate_condition
def nonarchimedean_bound_condition_3 : Prop := Bou_101 → Val.EquivariantRadialContraction → comap_polynomial_eval_place_sum → polynomial_fiber_hypothesis → Regular_1 → polynomial_variable_bound_1
def hypersurface_chart_condition : Prop := Bou_101 → exists_valuation_of_abs_nat_le_one → Regular_1 → absolute_value_coordinate_condition → polynomial_variable_bound_1 → FieldPointFunctor
def local_height_condition_17 : Prop := Bou_101 → ideal_growth_bound → FinsetEnumeration
def arithmetic_elimination_condition_1 : Prop := ObservableFiltrationHypotheses → FieldPointFunctor → RelatedMatrixImages
def local_height_hypothesis : Prop := Bou_101 → RingExpr.EquivariantRadialContraction → Regular_1 → FieldPointFunctor → local_height_condition
def absolute_value_bound_of_uniform_height_bound : Prop := translated_coordinate_eq_neg_trace_term → RingExpr.EquivariantRadialContraction → FieldPointFunctor → local_height_condition → prime_power_window_absolute_value_bound
def global_height_condition_4 : Prop := RingExpr.EquivariantRadialContraction → absolute_value_comparison_2
def absolute_value_extension_condition_23 : Prop := RingExpr.EquivariantRadialContraction → absolute_value_comparison_2 → adjoint_span_and_even_four_point_bounds
def tangent_of_valuation_chain : Prop := ObservableFiltrationHypotheses → Tangent_1
def absolute_value_comparison_condition_7 : Prop := Bou_101 → local_height_bound_1
def valuation_extension_comparison_1 : Prop := ValuationNormMeanHypotheses → trace_bound_valuation_extension_condition → RingExpr.EquivariantRadialContraction → FieldPointFunctor → valued_extension_condition_1
def place_bound_condition : Prop := NormalLevelSubgroup → finite_support_field_condition → translated_coordinate_eq_neg_trace_term → valuation_extension_condition_90 → PointSubgroupData → prime_power_window_absolute_value_bound → Tangent_1 → local_height_bound_1 → valued_extension_condition_1 → TranslatedThresholdFamily
def height_product_condition_1 : Prop := IntegralZeroSetBounds.EquivariantRadialContraction → local_absolute_value_bound_2
def ultrascale_ball_condition : Prop := RingExpr.EquivariantRadialContraction → IntegralZeroSetBounds.EquivariantRadialContraction → adjoint_span_and_even_four_point_bounds → Tangent_1 → TranslatedThresholdFamily → local_absolute_value_bound_2 → sub_100
def height_sum_condition_1 : Prop := exists_valuation_of_abs_nat_le_one → valued_extension_condition.AbsoluteValueExtensionLaws → translated_threshold_height_condition
def valued_extension_of_normal_level_subgroup : Prop := valued_extension_condition.AbsoluteValueExtensionLaws → translated_threshold_height_condition → siegel_family_valued_extension_condition
def height_growth_condition_8 : Prop := valued_extension_condition.AbsoluteValueExtensionLaws → translated_threshold_height_condition → measure_regular_on
def uniform_height_condition_1 : Prop := Bou_101 → ideal_growth_bound → ObservableFiltrationHypotheses → weighted_coordinate_height_formula
def finite_log_condition_2 : Prop := RingExpr.EquivariantRadialContraction → IntegralZeroSetBounds.EquivariantRadialContraction → FinsetEnumeration → adjoint_span_and_even_four_point_bounds → weighted_coordinate_height_formula → IterateUpperBound
def global_absolute_value_criterion : Prop := valued_extension_condition.AbsoluteValueExtensionLaws → ObservableFiltrationHypotheses → FieldPointFunctor → FinsetEnumeration → translated_threshold_height_condition → measure_regular_on → weighted_coordinate_height_formula → IterateUpperBound → cone_system_linear_height_bound
def arithmetic_growth_of_local_bounds : Prop := ObservableFiltrationHypotheses → FieldPointFunctor → RelatedMatrixImages → prime_power_window_absolute_value_bound → translated_threshold_height_condition → weighted_coordinate_height_formula → arithmetic_growth_condition
def valued_intermediate_field_of_norm_mean : Prop := Bou_101 → TranscendentalPlaceData.valuation_extension_compatibility_1 → valued_intermediate_field_condition
def effective_height_condition_2 : Prop := Bou_101 → ideal_growth_bound → Regular_1 → global_height_bound_1
def dedekind_height_of_bounded_interpolation : Prop := Bou_101 → Val.EquivariantRadialContraction → comap_polynomial_eval_place_sum → Regular_1 → dedekind_height_condition_12
def height_comparison_condition_2 : Prop := ObservableFiltrationHypotheses → global_height_bound_1 → dedekind_height_condition_12 → weighted_sum_condition_1
def field_degree_condition_of_degree_two : Prop := IntegralZeroSetBounds.EquivariantRadialContraction → valued_intermediate_field_condition → weighted_sum_condition_1 → submodule_group_condition_8
def valuation_condition_of_normal_level_subgroup : Prop := IntegralZeroSetBounds.EquivariantRadialContraction → padic_subfield_valuation_condition
def valuation_height_condition : Prop := Bou_101 → IntegralZeroSetBounds.EquivariantRadialContraction → weighted_sum_condition_1 → bounded_lattice_pairs_of_mem
def intermediate_field_integrality_condition_1 : Prop := IntegralZeroSetBounds.EquivariantRadialContraction → weighted_sum_condition_1 → padic_subfield_valuation_condition → is_adapted_family
def padic_proximity_of_siegel_hypotheses : Prop := RingExpr.EquivariantRadialContraction → IntegralZeroSetBounds.EquivariantRadialContraction → FieldPointFunctor → FinsetEnumeration → adjoint_span_and_even_four_point_bounds → padic_subfield_valuation_condition → PadicPointProximity
def residue_set_of_interpolation_and_comparison : Prop := valued_extension_condition.AbsoluteValueExtensionLaws → RingExpr.EquivariantRadialContraction → IntegralZeroSetBounds.EquivariantRadialContraction → submodule_group_condition_8 → padic_subfield_valuation_condition → is_adapted_family → PadicPointProximity → zmod_finset_condition
def valuation_field_assumption : Prop := IntegralZeroSetBounds.EquivariantRadialContraction → FinsetEnumeration → RelatedMatrixImages → valuation_extension_property_5
def modular_rank_bound_1 : Prop := translated_coordinate_eq_neg_trace_term → IntegralZeroSetBounds.EquivariantRadialContraction → FieldPointFunctor → FinsetEnumeration → RelatedMatrixImages → FinitePrefixPermutation
def disjoint_blocks_core_extension_condition : Prop := valued_extension_condition.AbsoluteValueExtensionLaws → IntegralZeroSetBounds.EquivariantRadialContraction → Tangent_1 → local_absolute_value_bound_2 → sub_100 → siegel_family_valued_extension_condition → arithmetic_growth_condition → bounded_lattice_pairs_of_mem → valuation_extension_property_5 → FinitePrefixPermutation →
  prime_decomposition_condition
def reconstruction_hypothesis : Prop := uniform_linear_form_valuation_bound_by_genus → IterateUpperBound → zmod_finset_condition → prime_decomposition_condition → valuation_matches_extension
def absolute_value_bound_24 : Prop := valued_extension_condition.AbsoluteValueExtensionLaws → cone_system_linear_height_bound → valuation_matches_extension → is_arithmetic_subgroup

end w_arith.ValuedFieldExtensions_5.Data_1
