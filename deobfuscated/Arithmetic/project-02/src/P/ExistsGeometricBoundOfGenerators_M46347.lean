import P.TranslatedThresholdFamily_M97857
import P.WronskianProductBounds_M99564

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Data_1

open Module IntermediateFieldIndependence_2 IntermediateField RingExpr IntegralZeroSetBounds Filter DynamicalSetting_1 Val
open scoped Classical NNReal

set_option linter.unusedVariables false

variable {k K : Type} [Field k] [Field K] [Algebra k K] {S : ValuativeRankOneBounds}

namespace OppositeUnipotentFactorization

variable (z : OppositeUnipotentFactorization k S) (v : k → ℝ) (ν : ℕ) (m : ℕ → ℕ)

def exists_geometric_bound_of_generators (t : CompatiblePairingCone S) (j : Fin (dim S.g (2 * S.n₀ + S.n₁ + 1))) : k :=
  ((z.E.submatrix id S.σ).updateRow j fun l => z.exists_finite_bihomogeneous_relations ν l t).det / (z.E.submatrix id S.σ).det

def log_terms_le_fractional_powers (j : ℕ) : CompatiblePairingCone S → ℝ := Sum.elim (fun _ => (v z.q ^ m j)⁻¹) (Sum.elim (fun _ => (v z.q)⁻¹) fun _ => 0)

def wronskian_bounds_of_group_data : ℝ := Real.log (max 1 (⨆ x : CompatiblePairingCone S × {j : Fin (dim S.g (2 * S.n₀ + S.n₁ + 1)) // j.1 < ν},
  v (z.exists_geometric_bound_of_generators ν x.1 x.2) * z.log_terms_le_fractional_powers v m x.2.1 x.1))

end OppositeUnipotentFactorization

namespace FiniteScaleParameters

variable (z : FiniteScaleParameters k S) (J : ℕ) (v : k → ℝ)

def exponent_coordinate_weight (x : Fin S.g × exponent_vector_bound S.g J) : ℝ :=
  (2 * S.g - 2) * (max ((z.c x.1).exists_aeval_compatible_specialization v x.2.ν) (coordinate_pow_mem_of_homogeneous_system v z.b z.u 1 - x.2.α * local_component_lifting v (z.c x.1).q) +
    coordinate_pow_mem_of_homogeneous_system v z.b z.u S.r - coordinate_pow_mem_of_homogeneous_system v z.b z.u 1) + 3 * x.2.z * local_component_lifting v (z.c x.1).q +
      S.A * ((z.c x.1).delta v (wt v z.b z.ξ) + (z.c x.1).wronskian_bounds_of_group_data v x.2.ν x.2.m)

def height_constant : ℝ := min ((2 * S.g - 2) * coordinate_pow_mem_of_homogeneous_system v z.b z.u S.r) (⨅ x, z.exponent_coordinate_weight J v x)

def absolute_height_constant : ℝ := S.m * (S.m - 1) / 2 * z.height_constant J v + z.compact_chart_density_gluing v - z.coefficient_bound_1 v

end FiniteScaleParameters

def ApproximateRootTranslations.gen (D : ApproximateRootTranslations k K S) (ν : Fin S.g) (n : ℕ) : CompatiblePairingCone S → K :=
  Sum.elim (fun t => (D.G ν _ t.1 * D.X.D (D.G ν _ t.2.1) - D.G ν _ t.2.1 * D.X.D (D.G ν _ t.1)) * D.G ν _ t.2.2)
    (Sum.elim (fun t => if n ≤ t.1.1 then D.G ν _ t.1 * D.G ν _ t.2 else 0) fun t => D.q ν • D.G ν _ t)

namespace AdmissibleScale

def IsFractionFieldImage {K : Type} [Field K] (A : Subfield K) (f : supported_on K → ℝ) : Prop := ∃ n : ℕ, n ≠ 0 ∧ EvenFourPointInequality A fun τ => n * f τ

def polynomial_degree_bound_6 (g n₀ n₁ A : ℕ) : Prop := valued_frame_principle fun L Ω F _ _ _ _ _ X β s b => prime_matrix_condition_of_siegel_geometry Ω F = g →
  ∀ (r J : ℕ) (κ : exponent_vector_bound g J) (u : Fin r → Fin s → Ω) (ξ : Fin r → F →ₗ[Ω] Ω) (G : ∀ w, Fin (dim g w) → F) (q : Ω)
    (δ θ : ℝ), 0 ≤ δ → 0 ≤ θ → (∀ a, ∀ η ∈ X.R 2 0, ξ a η = exi_114 X b (u a) η) →
    ValuationOperatorBounds (fun a => β a) X b n₀ n₁ G q κ.ν u δ θ → WronskianValuationBounds (fun a => β a) X n₀ n₁ G q κ.ν κ.m δ →
      linear_form_bound L X β ξ ((2 * g - 2) * (max θ (coordinate_pow_mem_of_homogeneous_system (fun a => β a) b u 1 - κ.α * local_component_lifting (fun a => β a) q) +
        coordinate_pow_mem_of_homogeneous_system (fun a => β a) b u r - coordinate_pow_mem_of_homogeneous_system (fun a => β a) b u 1) + 3 * κ.z * local_component_lifting (fun a => β a) q + A * δ)

def local_height_condition : Prop := monodromy_multiplicity_criterion fun S k K _ _ _ D => ∀ v : AbsoluteValue k ℝ, IsNonarchimedean v → ∀ (ν : Fin S.g) (n : ℕ),
  (∀ t, ∃ c, (D.one_le_valuation_of_integral_ratios ν).polynomial_parameter_weight v n t = v c) ∧ 0 < valuation_constant v ((D.one_le_valuation_of_integral_ratios ν).enumerate_value_tests n) ((D.one_le_valuation_of_integral_ratios ν).polynomial_parameter_weight v n) ∧
    ∀ η, η ∈ homogeneous_relations_of_aeval_kernel v D.X S.n₀ S.n₁ (D.G ν) (D.q ν) n ↔
      ∃ a, isi_100 v ((D.one_le_valuation_of_integral_ratios ν).enumerate_value_tests n) ((D.one_le_valuation_of_integral_ratios ν).polynomial_parameter_weight v n) a ≤ 1 ∧ η = ∑ i, a i • D.G ν 2 i

def prime_power_window_absolute_value_bound : Prop := monodromy_multiplicity_criterion fun S k K _ _ _ D => ∀ v : AbsoluteValue k ℝ, IsNonarchimedean v →
  v (S.L.factorial : k) = 1 → ∀ (ν : Fin S.g) (n : ℕ), 0 ≤ (D.one_le_valuation_of_integral_ratios ν).delta v (wt v D.b D.exists_exponential_counting_parameters.ξ) ∧
    0 ≤ (D.one_le_valuation_of_integral_ratios ν).exists_aeval_compatible_specialization v n ∧ (∀ δ, (D.one_le_valuation_of_integral_ratios ν).delta v (wt v D.b D.exists_exponential_counting_parameters.ξ) ≤ δ →
      ValuationOperatorBounds v D.X D.b S.n₀ S.n₁ (D.G ν) (D.q ν) n D.u δ ((D.one_le_valuation_of_integral_ratios ν).exists_aeval_compatible_specialization v n)) ∧
    ∀ θ, 0 ≤ θ → ValuationOperatorBounds v D.X D.b S.n₀ S.n₁ (D.G ν) (D.q ν) n D.u 0 θ →
      (D.one_le_valuation_of_integral_ratios ν).delta v (wt v D.b D.exists_exponential_counting_parameters.ξ) = 0 ∧ (D.one_le_valuation_of_integral_ratios ν).exists_aeval_compatible_specialization v n ≤ θ

def wronskian_bound_nonneg_and_le_iff : Prop := monodromy_multiplicity_criterion fun S k K _ _ _ D => ∀ (v : AbsoluteValue k ℝ) (ν : Fin S.g) (n : ℕ) (m : ℕ → ℕ),
  0 ≤ (D.one_le_valuation_of_integral_ratios ν).wronskian_bounds_of_group_data v n m ∧ ∀ δ, 0 ≤ δ → ((D.one_le_valuation_of_integral_ratios ν).wronskian_bounds_of_group_data v n m ≤ δ ↔ WronskianValuationBounds v D.X S.n₀ S.n₁ (D.G ν) (D.q ν) n m δ)

def height_constants_fraction_field_image : Prop := ∀ (K : Type) [Field K] (A : Subfield K) (S : ValuativeRankOneBounds) (z : FiniteScaleParameters K S) (J : ℕ), z.point_lies_in_open A →
  IsFractionFieldImage A (fun τ => (z.map τ.φ).height_constant J τ.v) ∧ IsFractionFieldImage A fun τ => (z.map τ.φ).absolute_height_constant J τ.v

def TranslatedThresholdFamily : Prop := monodromy_multiplicity_criterion fun S Ω F _ _ _ D => ∀ (L : Type) [Field L] [Algebra L Ω] (t : Ω) (J n' : ℕ)
  (p : Fin n' → MvPolynomial (Fin S.s) ℤ), TrivialPolynomialReduction L t → polynomial_degree_bound_6 S.g S.n₀ S.n₁ S.A → polynomial_direction_condition p D.b D.u →
    Isn_100 (fun β : AbsoluteValueExtensionPoint L t => D.exists_exponential_counting_parameters.height_constant J (measure_estimate_of_continuous_graph β.1)) → 0 ≤ mul_volume_ball_le_lintegral_of_circle_average fun β : AbsoluteValueExtensionPoint L t => D.exists_exponential_counting_parameters.absolute_height_constant J (measure_estimate_of_continuous_graph β.1)

def sub_100 : Prop := finite_tuple_predicate fun I U K _ φ κ _ a => ∀ (S : ValuativeRankOneBounds) (F : Type) [Field F] [Algebra K F] [IsCurveFunctionField K F]
  (D : ApproximateRootTranslations K F S) (J n' : ℕ) (p : Fin n' → MvPolynomial (Fin S.s) ℤ) (A : Subfield K), D.PolynomialBranchConditions →
  polynomial_degree_bound_6 S.g S.n₀ S.n₁ S.A → polynomial_direction_condition p D.b D.u → D.exists_exponential_counting_parameters.point_lies_in_open A → ∀ ε > (0 : ℝ), ∃ (C : ℝ) (Z : Finset K), (Z : Set K) ⊆ A ∧
    ∀ᶠ i in U, valued_extension_condition.number_field_descent fun E _ _ _ => ∀ T : Ext E, (∀ c ∈ Z, GeneratedFunctionAlgebra E (φ i c)) →
      absolute_value_profile_condition T (fun v => (D.exists_exponential_counting_parameters.map (φ i)).absolute_height_constant J v) ∧
        -(finrank ℚ E * (ε * ht (fun t => φ i (a t)) + C)) ≤ T.lie_word_functional_of_graph_condition fun v => (D.exists_exponential_counting_parameters.map (φ i)).absolute_height_constant J v

structure RootTranslationBounds {E K : Type} [Field E] [NumberField E] [Algebra E base_field] [Field K] [Algebra base_field K] (T : Ext E)
    {S : ValuativeRankOneBounds} (D : ApproximateRootTranslations base_field K S) (N J : ℕ) (f : Fin (dim S.g S.m) → K) (y l : AbsoluteValue base_field ℝ → ℝ) : Prop where
  fs : absolute_value_profile_condition T y ∧ absolute_value_profile_condition T l
  compact_chart_density_gluing : ∀ v ∈ Set.range T.inf ∪ Set.range T.fin, ∀ Q : Fin (dim S.g S.m) → Place_1 base_field K, (∀ j, (Q j).finrank_le_sum_local_contributions 0 D.X.x) →
    Real.exp (l v) * frame_local_height v D.X D.b S.m f Q ≤ 1
  inf : ∀ v, (2 * S.g - 2) * coordinate_pow_mem_of_homogeneous_system (T.inf v) D.b D.u S.r ≤ y (T.inf v)
  fin : ∀ v, (2 * S.g - 2) * coordinate_pow_mem_of_homogeneous_system (T.fin v) D.b D.u S.r ≤ y (T.fin v) ∨ T.fin v (N.factorial : base_field) = 1 ∧
    ∃ ν : Fin S.g, absolute_value_matrix_bound (T.fin v) D.X D.b S.n₀ S.n₁ (D.G ν) (D.q ν) J D.u (y (T.fin v))

def arithmetic_growth_condition : Prop := valued_extension_condition.number_field_descent fun E _ _ _ => ∀ (T : Ext E) (S : ValuativeRankOneBounds) (K : Type) [Field K] [Algebra base_field K]
  [IsCurveFunctionField base_field K] (D : ApproximateRootTranslations base_field K S) (N J : ℕ) (f : Fin (dim S.g S.m) → K) (f₁ : Fin S.g → K) Z V y l, D.PolynomialBranchConditions →
  S.L ≤ N → Dua_100 D.X S.m f → frame_approximation_condition D.X D.b S.L₁ f₁ Z V → (∀ a ∈ Z, GeneratedFunctionAlgebra E a) → (∀ i j, GeneratedFunctionAlgebra E (derivation_bound_of_polynomial_system D.Q' f i j)) →
  (∀ i j, GeneratedFunctionAlgebra E (derivation_bound_of_polynomial_system D.Q₁ f₁ i j)) → RootTranslationBounds T D N J f y l → absolute_value_profile_condition T (fun v => D.exists_exponential_counting_parameters.absolute_height_constant J v) →
    T.lie_word_functional_of_graph_condition (fun v => D.exists_exponential_counting_parameters.absolute_height_constant J v) + T.lie_word_functional_of_graph_condition l ≤ S.m * (S.m - 1) / 2 * T.lie_word_functional_of_graph_condition y + finrank ℚ E * V

def prime_decomposition_condition : Prop := ∀ (g n n₀ n₁ A N L₁ J m s n' : ℕ) (A₀ ε : ℝ) (p : Fin n' → MvPolynomial (Fin s) ℤ), 0 ≤ A₀ →
  polynomial_degree_bound_6 g n₀ n₁ A → 2 ≤ m → 0 < ε → ∃ A₂ : ℝ, uniform_galois_plane_property n fun F K _ _ _ _ _ C => ∀ (L : ℕ) (X : Frame base_field K)
    (b : Fin s → base_field) (e : ∀ w, Fin (dim g w) → K) (r : ℕ) (u : Fin r → Fin s → base_field) (f₁ : Fin g → K) Z V,
      FunctionFieldFrameBounds g n₀ n₁ N L C.z X b e → (N + 1) ^ 2 ≤ L₁ → frame_approximation_condition X b L₁ f₁ Z V → ht b ≤ A₀ * (C.H + 1) → polynomial_direction_condition_1 p b u →
        basis_approximation_condition g n₀ n₁ N J m X b e u ε (V + ε * (C.H + 1) + A₂)

end AdmissibleScale

end w_arith.ValuedFieldExtensions_5.Data_1
