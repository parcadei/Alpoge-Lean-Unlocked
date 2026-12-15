import P.DerivationEmbeddingInvariance_M29818
import P.IntegralMatrixHypotheses_M67406

set_option autoImplicit false
noncomputable section
namespace UniformBounds_1
open IntermediateField GT ValuedFieldExtensions_6 Submodule Set Filter
open ValuedFieldExtensions_3.DifferentialGeneratingSystem (DifferentialGeneratingSystem CartierOperatorData InseparableResidueComparison RationalSymplecticTransport derivation_residue_set LocalAutomorphismCompatibility disjoint_average_norm_dist_bounds)
open ValuedFieldExtensions_3.valuation_tuple_relation (BoundedProductRing CompatibleLieCongruences CompatibleValuationFamily)
open DynamicalSetting_1 (base_field)
def intermediate_field_polynomial_condition_9 : Prop := indexed_derivation_family_condition fun p _ Ω R _ κ _ _ _ _ _ _ _ _ _ _ _ y D C => ∀ M n b l N (x : Fin M → R) (s : Fin n → R) (X : Fin b → R) (e : Fin b → Fin l → R) h (θ d : R) (m c a q j J : ℕ),
  theta_coordinate_data_condition (k := Ω) y (D <| .inr ·) x m s X e h N → (∀ i, θ * x i ∈ map_aeval_eq_zero_of_ker_le Ω s ^ c) → d ≠ 0 → 0 < m → a = l + 2 + N → p = m * (c * a + 1) * j + 1 →
  J + m * c * q = (m * (c * a + 1) - 1) * j + 1 → m * q ≤ a * j → (∀ i, ∃ (P : MvPolynomial κ Ω) (γ : κ →₀ ℕ) (A B : ℕ), γ ∈ P.support ∧ P.totalDegree < p ∧ B ≤ j ∧
    A + m * (c * a + 1) * q ≤ p ∧ X i ^ A * (∏ j, e i j) ^ B * (X i ^ (m * (c * a + 1) * q) * MvPolynomial.aeval (h i) P / (d * ∏ a, h i a ^ γ a)) ∈ map_aeval_eq_zero_of_ker_le Ω x ^ A) →
  polynomial_variable_condition_1 p y C ((span Ω {θ ^ a} * map_aeval_eq_zero_of_ker_le Ω s * map_aeval_eq_zero_of_ker_le Ω x ^ a) ^ J * span Ω {θ ^ (m * (c * a + 1) * q) * d}) (span Ω {θ ^ a} * map_aeval_eq_zero_of_ker_le Ω s * map_aeval_eq_zero_of_ker_le Ω x ^ a)
def intermediate_field_polynomial_condition_12 : Prop := field_tower_derivation_property base_field fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D _ => ∀ W, CompatibleValuationFamily W → ∀ m > 0, ∀ n (s : Fin n → R), s ≠ 0 → (∀ i, derivation_order_condition D m (s i)) → ideal_set_condition Ω (range s) →
  ∃ (M a c : ℕ) (x : Fin M → R) (θ : R), insert 1 (range y) ⊆ range x ∧ adjoin Ω (range x) = ⊤ ∧ θ ≠ 0 ∧ 0 < a ∧ 0 < c ∧ (∀ i, θ * x i ∈ map_aeval_eq_zero_of_ker_le Ω s ^ c) ∧
    ∀ q, ∀ d ≠ (0 : R), ∀ K : Submodule Ω R, θ ^ (m * (c * a + 1) * q) * d ∈ K → LocalMatrixAlgebraData W t y (m * (c * a + 1)) (m * c * q) (span Ω {θ ^ a} * map_aeval_eq_zero_of_ker_le Ω s * map_aeval_eq_zero_of_ker_le Ω x ^ a) K
def bounded_affine_lie_morphism_for_even_theta : Prop := field_tower_derivation_property base_field fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D μ => ∀ W, CompatibleValuationFamily W → ∀ m > 1, ∀ N ρ (V : Submodule Ω R) (K : ℕ → Submodule Ω R), V.FG → (∀ g, g ∈ V ↔ ConvexEquivariantParametrization D μ.tendsto_of_flat_valuation_transfer m (fun _ => 1) g) →
  (∀ i ≤ ρ, (K i).FG ∧ ∀ g ∈ K i, ConvexEquivariantParametrization D μ.tendsto_of_flat_valuation_transfer (m * (N + i)) (fun _ => 1) g) → filtered_span_condition W t y m N ρ V K
def even_theta_root_of_unity_witnesses : Prop := field_tower_derivation_property base_field fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y _ _ => ∀ W, CompatibleValuationFamily W → ∀ m > 1, ∀ N ρ (E V : Submodule Ω R) K D', OrthogonalTripotentDecomposition (k := base_field) (Sum.elim (algebraMap Ω R ∘ t) y) D' →
  V.FG → Module.finrank Ω V < ρ → E ≤ V → ProjectiveKobayashiChain (D' <| .inl ·) V K ρ → filtered_span_condition W t y m N ρ V K → LocalMatrixAlgebraData W t y m N E (K 0) →
  IntegralMatrixHypotheses W t y m N fun p _ C J => ∃ (F : ℕ → Submodule (RationalSymplecticTransport (W Ω p)) (RationalSymplecticTransport (W R p))) (n : ℕ → ℕ), F 0 = disjoint_average_norm_dist_bounds _ _ E ∧ ∀ a, n a ≤ ρ ∧ disjoint_average_norm_dist_bounds _ _ E ≤ F a ∧ F a ≤ disjoint_average_norm_dist_bounds _ _ V ∧
    matrix_row_condition p (derivation_residue_set _ ∘ y) C (F a ^ (J - n a) * disjoint_average_norm_dist_bounds _ _ (K (n a))) (F (a + 1)) ∧ (ρ ≤ a → F a = F ρ)
def intermediate_field_relation_condition_3 : Prop := field_tower_derivation_property base_field fun Ω R τ _ _ _ _ _ _ _ _ _ _ _ t y _ μ => ∀ W, CompatibleValuationFamily W → ∀ (I : Type) [Fintype I] [DecidableEq I], embedding_family_condition base_field Ω R I fun L _ _ _ _ ι =>
  ∀ (V : Submodule Ω R) (M : Submodule base_field L), V.FG → M.FG → (∀ E ≤ V, span Ω M = ∏ i, E.map (ι i).toLinearMap →
    ∀ᶠ p in InseparableResidueComparison, ∀ [LocalAutomorphismCompatibility (W Ω p) (W R p)], finite_index_span_condition W ι p (exists_finite_iterate_representatives W V p (disjoint_average_norm_dist_bounds (W Ω p) (W R p) E)) M) ∧
  ∀ m > 1, ∀ N ρ c l (b : Fin l → Ω) K (𝒦 : ℕ → Submodule base_field L), range t ⊆ range b → filtered_span_condition W t y m N ρ V K →
    (∀ i ≤ ρ, (K i).FG ∧ (𝒦 i).FG ∧ span Ω (𝒦 i) = ∏ j, (K i).map (ι j).toLinearMap ∧ ∃ c', ∀ g ∈ 𝒦 i, embedding_representation_bound base_field μ t y ι (m * (N + i)) c' b g) →
    (∀ g ∈ M, embedding_representation_bound base_field μ t y ι m c b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) → ∃ M' : Submodule base_field L, M'.FG ∧
      (∀ g ∈ M', embedding_representation_bound base_field μ t y ι m (max (c - 1) ((Fintype.card τ + 1) * m)) b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) ∧
      IntegralMatrixHypotheses W t y m N fun p _ C J => ∀ i ≤ ρ, ∀ F ≤ disjoint_average_norm_dist_bounds (W Ω p) (W R p) V, ∀ F' ≤ disjoint_average_norm_dist_bounds (W Ω p) (W R p) V, matrix_row_condition p (derivation_residue_set _ ∘ y) C (F ^ (J - i) * disjoint_average_norm_dist_bounds _ _ (K i)) F' →
        finite_index_span_condition W ι p (exists_finite_iterate_representatives W V p F) M → finite_index_span_condition W ι p (exists_finite_iterate_representatives W V p F') M'
def theta_intermediate_polynomial_condition : Prop := field_tower_derivation_property base_field fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D μ => ∀ W : CompatibleLieCongruences base_field, CompatibleValuationFamily W → ∃ m > 1, ∃ (c l : ℕ) (b : Fin l → Ω) (E V : Submodule Ω R) (F : ℕ → Set R),
  V.FG ∧ E ≠ ⊥ ∧ E ≤ V ∧ ideal_set_condition Ω (E : Set R) ∧ (∀ g ∈ V, ConvexEquivariantParametrization D μ.tendsto_of_flat_valuation_transfer m (fun _ => 1) g) ∧ (∀ p g, (g ∈ E → g ∈ W R p → g ∈ F p) ∧ (g ∈ F p → g ∈ V ∧ g ∈ W R p)) ∧
  ∀ (I : Type) [Fintype I] [DecidableEq I], embedding_family_condition base_field Ω R I fun L _ _ _ _ ι => ∃ M : Submodule base_field L, M.FG ∧
    (∀ g ∈ M, embedding_representation_bound base_field μ t y ι m c b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) ∧ ∀ᶠ p in InseparableResidueComparison, p % m = 1 → finite_index_span_condition W ι p (F p) M
def intermediate_field_polynomial_condition_34 : Prop := dehomogenization_coeff_spec_1 → etale_solution_closure_laws → complex_family_condition → intermediate_valuation_condition_7 → intermediate_valuation_condition_2 → intermediate_field_polynomial_condition_12 → bounded_affine_lie_morphism_for_even_theta → even_theta_root_of_unity_witnesses → intermediate_field_relation_condition_3 → theta_intermediate_polynomial_condition
def intermediate_field_polynomial_condition_83 : Prop := dehomogenization_coeff_spec_1 → etale_solution_closure_laws → differential_span_height_comparison → intermediate_valuation_condition_7 → polynomial_method_condition_1 → theta_intermediate_polynomial_condition → scaled_expansion_embedding_bound ∧ nonvanishing_product_sum_embedding_bound
end UniformBounds_1
