import P.ExistsIntermediateFieldWithIndepGenera_M71640

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.Pair

open Module IntermediateField
open scoped NNReal Classical

set_option linter.unusedVariables false

def Birational_1 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (E : CartierDivisor k F)
  (U : Submodule k F), U ≤ galois_double_theta_translate k E → E.finrank_adjoin_le_card_of_galois_labels + 2 < 2 * finrank k U → 2 ≤ finrank k U →
    adjoin k {f | ∃ u ∈ U, ∃ u' ∈ U, f = u / u'} = ⊤

def dedekind_height_condition_12 : Prop := ∀ (k F F' : Type) [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [IsCurveFunctionField k F]
  [IsCurveFunctionField k F'] (X : Frame k F) (X' : Frame k F') (g : ℕ) (U : Submodule k (F × F')), PairedFrameCondition X X' g U →
  2 * g + 1 < finrank k U → ∃ n : ℕ, ∃ p ∈ U ^ n, p.1 ≠ 0 ∧ p.2 = 0

def SiegelGeneratorStep : Prop := ∀ (k F F' : Type) [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [IsCurveFunctionField k F]
  [IsCurveFunctionField k F'] (X : Frame k F) (X' : Frame k F') (g : ℕ) (U : Submodule k (F × F')), PairedFrameCondition X X' g U →
  2 * g + 1 < finrank k U → ∀ E E', U.map (.fst k F F') ≤ galois_double_theta_translate k E → IndependentTriple (U.map (.snd k F F')) E' →
    ∃ U₁ ≤ U, ∃ E₁ : CartierDivisor k F, finrank k U₁ + 1 = finrank k U ∧ E₁.finrank_adjoin_le_card_of_galois_labels + 1 = E.finrank_adjoin_le_card_of_galois_labels ∧
      U₁.map (.fst k F F') ≤ galois_double_theta_translate k E₁ ∧ IndependentTriple (U₁.map (.snd k F F')) E'

def exists_independent_triple_with_bounds : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (X : Frame k F)
  (U : Submodule k F) (c : ℕ), U ≤ X.R 2 0 → 3 * prime_matrix_condition_of_siegel_geometry k F ≤ finrank k U + c + 3 → c + 4 ≤ prime_matrix_condition_of_siegel_geometry k F →
    ∃ E, IndependentTriple U E ∧ 4 * (prime_matrix_condition_of_siegel_geometry k F : ℤ) - 4 - c ≤ E.finrank_adjoin_le_card_of_galois_labels ∧ E.finrank_adjoin_le_card_of_galois_labels ≤ 4 * (prime_matrix_condition_of_siegel_geometry k F : ℤ) - 4

def DifferentialMatrixModel : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (U : Submodule k F)
  (E E₀ : CartierDivisor k F), IndependentTriple U E → 2 ≤ finrank k U → ∃ s ∈ U, ∃ s' ∈ U, ∃ Γ : Finset (Place_1 k F), s ≠ 0 ∧ s' ≠ 0 ∧
    (Γ.card : ℤ) = E.finrank_adjoin_le_card_of_galois_labels ∧ ∀ P ∈ Γ, E₀ P = 0 ∧ P.valuation_pow_degree_le_of_total_degree_le s = 1 ∧ P.valuation_pow_degree_le_of_total_degree_le s' = 0

def int_106 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (X : Frame k F)
  (U : Submodule k F) (c : ℕ) (Γ : Finset (Place_1 k F)), U ≤ X.R 2 0 → 3 * prime_matrix_condition_of_siegel_geometry k F ≤ finrank k U + c + 3 →
  100 ≤ prime_matrix_condition_of_siegel_geometry k F → Γ.card ≤ 4 * prime_matrix_condition_of_siegel_geometry k F → (∀ P ∈ Γ, X.K P = 0) →
    ∃ W ≤ U ^ 5, Module.Finite k W ∧ Γ.card ≤ finrank k W + 25 * c ∧ ∀ w ∈ W, (∀ P ∈ Γ, P.finrank_le_sum_local_contributions 0 w) ∧
      ((∀ P ∈ Γ, P.finrank_le_sum_local_contributions 1 w) → w = 0)

def Tow_100 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (s s' : F)
  (Γ : Finset (Place_1 k F)) (W : Submodule k F) (n : ℕ), s ≠ 0 → s' ≠ 0 → (∀ P ∈ Γ, P.valuation_pow_degree_le_of_total_degree_le s = 1 ∧ P.valuation_pow_degree_le_of_total_degree_le s' = 0) →
  Module.Finite k W → (∀ w ∈ W, (∀ P ∈ Γ, P.finrank_le_sum_local_contributions 0 w) ∧ ((∀ P ∈ Γ, P.finrank_le_sum_local_contributions 1 w) → w = 0)) →
    (n + 1) * finrank k W ≤ finrank k (Submodule.span k {s, s'} ^ n * W : Submodule k F)

def valuation_base_change_condition : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (X : Frame k F)
  (U U₁ : Submodule k F) (c : ℕ) (E : CartierDivisor k F), U ≤ X.R 2 0 → U₁ ≤ U → 3 * prime_matrix_condition_of_siegel_geometry k F ≤ finrank k U + c + 3 →
  100 ≤ prime_matrix_condition_of_siegel_geometry k F → IndependentTriple U₁ E → 2 ≤ finrank k U₁ → 4 * (prime_matrix_condition_of_siegel_geometry k F : ℤ) - 4 - c ≤ E.finrank_adjoin_le_card_of_galois_labels →
  E.finrank_adjoin_le_card_of_galois_labels ≤ 4 * (prime_matrix_condition_of_siegel_geometry k F : ℤ) - 4 →
    96 * (4 * (prime_matrix_condition_of_siegel_geometry k F : ℤ) - 4 - 26 * c) ≤ finrank k (U₁ ^ 95 * U ^ 5 : Submodule k F)

def valued_field_restriction_condition : Prop := ∀ (k F F' : Type) [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [IsCurveFunctionField k F]
  [IsCurveFunctionField k F'] (X : Frame k F) (X' : Frame k F') (g : ℕ) (U : Submodule k (F × F')), PairedFrameCondition X X' g U →
  ∀ c, 3 * g ≤ finrank k U + c + 3 → 100 * c ≤ g → 1000 ≤ g → 400 * g ≤ finrank k (U ^ 100 : Submodule k _)

def LocalDivisorSpaces : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (X : Frame k F) (σ : k ≃+* k),
  ∃ (F' : Type) (_ : Field F') (_ : Algebra k F') (_ : IsCurveFunctionField k F') (X' : Frame k F') (j : F ≃+* F'),
    (∀ c, j (algebraMap k F c) = algebraMap k F' (σ c)) ∧ prime_matrix_condition_of_siegel_geometry k F' = prime_matrix_condition_of_siegel_geometry k F ∧
      ∀ n q, q ∈ X.R n 0 ↔ j q ∈ X'.R n 0

def WeightedRingFiltration : Prop := ∀ (Ω V V' V'' : Type) [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
  [AddCommGroup V''] [Module Ω V''] (b : Valuation Ω ℝ≥0) (A : Set V),
  (∀ (ν : V' → ℝ≥0) (W' : Submodule Ω V') (f : V →ₗ[Ω] V') (s : ℝ≥0), PeriodPairCorrespondence b ν W' → (∀ v ∈ A, f v ∈ W' ∧ ν (f v) ≤ s) →
    ∀ v ∈ Submodule.span Ω A, ν (f v) ≤ s * affine_relation_bifiltration_transfer b A v) ∧
  (∀ (r : ℕ) (e : Fin r → V), LinearIndependent Ω e → (∀ i, e i ∈ A) →
    (∀ v ∈ A, ∃ c : Fin r → Ω, (∀ i, b (c i) ≤ 1) ∧ v = ∑ i, c i • e i) → valued_family_condition b (affine_relation_bifiltration_transfer b A) e) ∧
  (∀ A₁ : Set V, A ⊆ A₁ → ∀ v ∈ Submodule.span Ω A, affine_relation_bifiltration_transfer b A₁ v ≤ affine_relation_bifiltration_transfer b A v) ∧
  ∀ (A' : Set V') (A'' : Set V'') (f : V →ₗ[Ω] V' →ₗ[Ω] V''), (∀ v ∈ A, ∀ v' ∈ A', f v v' ∈ A'') →
    ∀ v ∈ Submodule.span Ω A, ∀ v' ∈ Submodule.span Ω A', affine_relation_bifiltration_transfer b A'' (f v v') ≤ affine_relation_bifiltration_transfer b A v * affine_relation_bifiltration_transfer b A' v'

def valued_intermediate_field_condition : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t → ∀ N : IterateUpperBound L t,
  (∀ σ : Ω ≃ₐ[L⟮t⟯] Ω, (∃ c ∈ N.1, σ c ≠ c) → Isn_100 (extension_weight_1 N σ)) ∧ (finrank L⟮t⟯ N.1 = 1 → N.analytic_growth_of_local_bounds = -2) ∧
  (finrank L⟮t⟯ N.1 ≠ 1 →
    ∃ σ : Ω ≃ₐ[L⟮t⟯] Ω, (∃ c ∈ N.1, σ c ≠ c) ∧ N.analytic_growth_of_local_bounds + 2 ≤ finrank L⟮t⟯ N.1 * mul_volume_ball_le_lintegral_of_circle_average (extension_weight_1 N σ))

def CutOutInWeight_1 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t → ∀ (V : Type) [AddCommGroup V]
  [Module Ω V] (ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0) (W : Submodule Ω V), is_bounded_subspace ν W →
  (∀ a ε : ℝ, 0 < ε → 0 ≤ a → (∀ W' ≤ W, weighted_subspace_height ν W' ≤ 0) →
    ∃ U ≤ W, a * (finrank Ω W - finrank Ω U : ℝ) ≤ ε - weighted_subspace_height ν W ∧ subspace_norm_bound ν U (a + ε)) ∧
  (∀ ν' a, is_bounded_subspace ν' W → (∀ b, ∀ v ∈ W, ν' b v ≤ ν b v) → subspace_norm_bound ν W a → subspace_norm_bound ν' W a) ∧
  (∀ a : ℝ, (∀ v ∈ W, v ≠ 0 → bivariate_polynomial_size ν v ≤ a) → weighted_subspace_height ν W ≤ finrank Ω W * a) ∧ weighted_subspace_height ν (⊥ : Submodule Ω V) = 0

def FilteredMatrixExpansion : Prop := weighted_equivalence_condition fun L Ω _ _ _ t N σ V V' _ _ _ _ r j ν ν' e =>
  LinearIndependent Ω (j ∘ e) ∧ is_bounded_subspace ν' (.span Ω (Set.range (j ∘ e))) ∧
  weighted_subspace_height ν' (.span Ω (Set.range (j ∘ e))) = weighted_subspace_height ν (.span Ω (Set.range e)) ∧
  (∀ v, v ∈ Submodule.span Ω (Set.range e) ↔ j v ∈ Submodule.span Ω (Set.range (j ∘ e))) ∧
  (∀ v ∈ Submodule.span Ω (Set.range e), v ≠ 0 → bivariate_polynomial_size ν' (j v) = bivariate_polynomial_size ν v) ∧
  ∀ N' : IterateUpperBound L t, N.1 ≤ N'.1 → IsGalois L⟮t⟯ N'.1 → is_adapted_family N' ν e ∧ is_adapted_family N' ν' (j ∘ e)

def valuation_descent_condition_4 : Prop := weighted_equivalence_condition fun L Ω _ _ _ t N σ V V' _ _ _ _ r j ν ν' e => ∀ b,
  Submodule.span Ω (tag_map_of_disjoint_indices N σ j ν ν' e b) = both Ω j e ∧ PeriodPairCorrespondence b.1 (paired_coordinate_norm N σ j ν ν' e b) (both Ω j e) ∧
  drop (fun p : V × V' => ν b p.1 ⊔ ν' b p.2) (paired_coordinate_norm N σ j ν ν' e b) (both Ω j e) = r * extension_weight_1 N σ b ∧
  ∀ p ∈ both Ω j e, ν b p.1 ⊔ ν' b p.2 ≤ paired_coordinate_norm N σ j ν ν' e b p ∧
    Real.exp (-extension_weight_1 N σ b) * paired_coordinate_norm N σ j ν ν' e b p ≤ (ν b p.1 ⊔ ν' b p.2 : ℝ≥0)

def weighted_subspace_height_inequality : Prop := weighted_equivalence_condition fun L Ω _ _ _ t N σ V V' _ _ _ _ r j ν ν' e =>
  is_bounded_subspace (paired_coordinate_norm N σ j ν ν' e) (both Ω j e) ∧
  weighted_subspace_height (paired_coordinate_norm N σ j ν ν' e) (both Ω j e) = 2 * weighted_subspace_height ν (.span Ω (Set.range e)) - r * mul_volume_ball_le_lintegral_of_circle_average (extension_weight_1 N σ) ∧
  ∀ J ≤ both Ω j e, ∀ a : ℝ, (∀ v ∈ Submodule.span Ω (Set.range e), v ≠ 0 → bivariate_polynomial_size ν v ≤ a) →
    weighted_subspace_height (paired_coordinate_norm N σ j ν ν' e) J + (finrank Ω J - r : ℝ) * mul_volume_ball_le_lintegral_of_circle_average (extension_weight_1 N σ) ≤ finrank Ω J * a

def PolynomialEliminationData : Prop := weighted_equivalence_condition fun L Ω _ _ _ t N σ V V' _ _ _ _ r j ν ν' e =>
  (∀ b (a : Fin r → Ω) i, b.1 (a i) ≤ ν b (∑ l, a l • e l)) →
  2 * weighted_subspace_height ν (.span Ω (Set.range e)) ≤ weighted_subspace_height (paired_coordinate_norm N σ j ν ν' e) (.span Ω (Set.range fun i => (e i, j (e i)))) ∧
  ∀ W' ≤ Submodule.span Ω (Set.range fun i => (e i, j (e i))), weighted_subspace_height (paired_coordinate_norm N σ j ν ν' e) W' ≤ 0

def Dual : Prop := universal_witt_condition fun _ Ω F _ _ _ _ _ _ _ C => ∀ (r : ℕ) d₀ (d : Fin r → _) a₀ a, WittDerivationComparison C d₀ d a₀ a →
  ∃ e : Fin r → F, LinearIndependent Ω e ∧
    Submodule.span Ω (Set.range e) = .span Ω {q | q ∈ C.X.R 2 0 ∧ translated_coordinate_estimate C.X a₀ q = 0} ∧ (∀ γ i, C.ρ γ (e i) = e i) ∧
    ∀ c : Fin r → Ω, ∑ l, c l • e l ∈ C.X.R 2 0 ∧ translated_coordinate_estimate C.X a₀ (∑ l, c l • e l) = 0 ∧
      ∀ i, translated_coordinate_estimate C.X (a i) (∑ l, c l • e l) = c i

def valued_field_approximation_condition : Prop := universal_witt_condition fun L Ω F _ _ _ _ _ _ t C => ∀ (σ : Ω ≃ₐ[L⟮t⟯] Ω) (F' : Type) [Field F'] [Algebra Ω F']
  (j : F ≃+* F'), (∃ c ∈ C.N.1, σ c ≠ c) → (∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) →
  ∃ ν' : ℤ → AbsoluteValueExtensionPoint L t → F' → ℝ≥0,
  (∀ n ≥ (2 : ℤ), ∀ (r : ℕ) (e : Fin r → F), LinearIndependent Ω e → (∀ i, e i ∈ C.X.R n 0) →
    (∀ γ i, C.ρ γ (e i) = e i) → SemilinearNormComparison C.N σ j.toAddEquiv (C.hat n) (ν' n) e ∧
      ∀ q, q ∈ exists_intermediate_field_with_indep_generators C.N e ↔ q ∈ Submodule.span Ω (Set.range e) ∧ ∀ γ, C.ρ γ q = q) ∧
  ∀ (r : ℕ) (e : Fin r → F) (U : Submodule Ω (F × F')) (a : ℝ), LinearIndependent Ω e → (∀ i, e i ∈ C.X.R 2 0) →
    (∀ γ i, C.ρ γ (e i) = e i) → U ≤ both Ω j.toAddEquiv e → subspace_norm_bound (paired_coordinate_norm C.N σ j.toAddEquiv (C.hat 2) (ν' 2) e) U a →
    ∀ n : ℕ, ∃ (s : ℕ) (f : Fin s → F), LinearIndependent Ω f ∧
      Submodule.span Ω (Set.range f) = C.X.R (2 * (n + 1)) 0 ∧ (∀ γ i, C.ρ γ (f i) = f i) ∧
      U ^ (n + 1) ≤ both Ω j.toAddEquiv f ∧
      subspace_norm_bound (paired_coordinate_norm C.N σ j.toAddEquiv (C.hat (2 * (n + 1))) (ν' (2 * (n + 1))) f) (U ^ (n + 1)) ((n + 1) * a)

def birational_of_bounded_height_interpolation : Prop := Bou_101 → Birational_1
def dedekind_height_of_bounded_interpolation : Prop := Bou_101 → Birational_1 → dedekind_height_condition_12
def cone_tangent_specialization_condition : Prop := Bou_101 → dedekind_height_condition_12 → SiegelGeneratorStep
def valued_field_density_condition : Prop := Bou_101 → exists_independent_triple_with_bounds
def valuation_field_extension_property : Prop := Bou_101 → DifferentialMatrixModel
def valued_field_comparison_condition : Prop := Bou_101 → int_106
def tower_constants_of_height_interpolation : Prop := Bou_101 → Tow_100
def valuation_base_change_of_differential_model : Prop := Bou_101 → DifferentialMatrixModel → int_106 → Tow_100 → valuation_base_change_condition
def valued_field_normalization_condition : Prop := Bou_101 → SiegelGeneratorStep → exists_independent_triple_with_bounds → valuation_base_change_condition → valued_field_restriction_condition
def valuative_reduction_condition : Prop := Bou_101 → LocalDivisorSpaces
def weight_cutout_valuation_extension_condition : Prop := WeightedRingFiltration
def valued_intermediate_field_of_norm_mean : Prop := Bou_101 → ValuationNormMeanHypotheses → valued_intermediate_field_condition
def cut_out_in_weight_of_norm_mean : Prop := ValuationNormMeanHypotheses → CutOutInWeight_1
def filtered_matrix_expansion_of_valuation_norm_mean_1 : Prop := ValuationNormMeanHypotheses → FilteredMatrixExpansion
def valued_field_embedding_condition_2 : Prop := ValuationNormMeanHypotheses → WeightedRingFiltration → FilteredMatrixExpansion → valuation_descent_condition_4
def valued_field_compatibility_condition : Prop := ValuationNormMeanHypotheses → valued_intermediate_field_condition → CutOutInWeight_1 → FilteredMatrixExpansion → valuation_descent_condition_4 → weighted_subspace_height_inequality
def valued_field_lifting_condition : Prop := ValuationNormMeanHypotheses → WeightedRingFiltration → valued_intermediate_field_condition → CutOutInWeight_1 → FilteredMatrixExpansion → valuation_descent_condition_4 → weighted_subspace_height_inequality → PolynomialEliminationData
def valuation_comparison_principle : Prop := Bou_101 → binary_polynomial_value_condition → Dual
def valued_field_descent_condition : Prop := Bou_101 → ValuationNormMeanHypotheses → differential_exactness_valuation_condition → WeightedRingFiltration → CutOutInWeight_1 → FilteredMatrixExpansion → valuation_descent_condition_4 → weighted_subspace_height_inequality → valued_field_approximation_condition
def valuation_extension_condition_5 : Prop := Bou_101 → ValuationNormMeanHypotheses → differential_exactness_valuation_condition → Positivity_1 → Count_1 → valued_field_restriction_condition → LocalDivisorSpaces → valued_intermediate_field_condition → CutOutInWeight_1 →
  FilteredMatrixExpansion → weighted_subspace_height_inequality → PolynomialEliminationData → Dual → valued_field_approximation_condition → Core

end w_arith.IntermediateFieldIndependence_2.Pair
