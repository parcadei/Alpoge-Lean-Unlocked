import P.ExistsRingMapsWithNilpotentImages_M58304
import P.ThetaLevelHypotheses_M21750
import P.AnalyticCoordinateData_M41451
import P.PolynomialAtlasHypotheses_M21856

set_option autoImplicit false
noncomputable section
namespace differentiable_function_integral_estimate
open SiegelGeometry is_admissible_matrix Matrix Complex MvPolynomial
open PolynomialMatrix_4 (ContainsSpecialLinear_1 E exists_ring_maps_with_nilpotent_images)
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 ht field_height_constant DifferentialHeightData matrix_subspace_map_condition definable_coordinate_bounds TorusCoordinateRealization NormalizedWeightCoordinates witt_lift_set_point_condition Gal_100 bounded_lift_relation bounded_period_condition OrthogonalMatrixSplitting tendsto_padic_of_pow_dvd_sub)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def Ari_100 (k g M : ℕ) : Prop := 0 < M ∧ (E k (g + 65536)).factorial ∣ M
structure PrimeWindowAnalyticBounds (g M b : ℕ) : Prop where
  pure : PolynomialMatrix_4.uniform_level_bound_1 g M b ∧ PolynomialMatrix_4.theta_frame_condition_2 g M b
  good : is_admissible_matrix.Num_100 g M (1 / N.dist_le_of_rare_residue_error g) (relation_witness_subsets g M)
  low : ∀ τ : WittCoordinateLift g, Med_100 (1 / N.dist_le_of_rare_residue_error g) τ → ∀ y, Real.exp (-(b * (1 + witt_lift_scale τ))) ≤ ‖exi_113 M τ y‖ ∧ ‖exi_113 M τ y‖ ≤ b
  rel : ∀ (f : Option (holds_for_admissible_forms.right_index_finset g) → FiniteRelationWitnesses g M) (c : Fin (g + 2) → FiniteRelationWitnesses g M), ∃ P : MvPolynomial (Option (holds_for_admissible_forms.right_index_finset g) ⊕ Fin (g + 2)) ℤ,
    P ≠ 0 ∧ scalar_extension_condition_1.ClosedProjectiveEmbedding P b (2 ^ b) ∧ ∀ τ ∈ exi_130 g, ∀ (z : Fin g → ℂ) (s s' : ℂ),
      aeval (Sum.elim (fun i => s * number_field_evaluation_estimate M τ (f i)) fun j => s' * tendsto_padic_of_pow_dvd_sub M τ (c j) z) P = 0
def square_corner_number_field_polynomial_condition : Prop := ∀ g M, Ari_100 6 g M → PrimeWindowAnalyticBounds g M (E 95 M)
def rep_top_eq_smul (g r M R : ℕ) : Prop := E 95 M ≤ R ∧ g + r ≤ R
def EncodingSizeBounds {M : ℕ} {𝔲 : Sub r} (D : dist_le_of_observable_family_close g r M 𝔲) (R : ℕ) : Prop :=
  rep_top_eq_smul g r M R ∧ D.n ≤ R ∧ (∀ i, (D.α i).degree ≤ R) ∧ finite_index_span_condition 𝔲 R
def uniform_matrix_bound_1 (k : ℕ) (P : ∀ (g r M : ℕ) (𝔲 : Sub r), dist_le_of_observable_family_close g r M 𝔲 → ℕ → Prop) : Prop :=
  ∀ g M, Ari_100 k g M → ∀ r 𝔲 D R, EncodingSizeBounds D R → P g r M 𝔲 D R

def ConjugateIntegralOrder {ι : Type} [Fintype ι] (x : ι → ℂ) (d : ℕ) (t : ℝ) : Prop := ∃ (k : Equ_100) (_ : NumberField k) (y : ι → k),
  Module.finrank ℚ k ≤ d ∧ (∀ i, (y i : ℂ) = x i) ∧ ht y ≤ t
def FiniteMatrixPresentation {μ κ : Type} (R : ℕ) (𝒢 : Set (MvPolynomial (μ ⊕ κ) ℤ)) : Prop :=
  ∀ F ∈ 𝒢, scalar_extension_condition_1.ClosedProjectiveEmbedding F R (2 ^ R) ∧ ∃ k : ℕ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k
def EquivariantFiltrationFamily {A μ κ : Type} (X : Set A) (θ : A → κ → ℂ) (𝒢 : Set (MvPolynomial (μ ⊕ κ) ℤ)) (a : μ → ℂ) : Set A :=
  {p ∈ X | ∀ F ∈ 𝒢, aeval (Sum.elim a (θ p)) F = 0}
def theta_family_bound {A κ : Type} (θ : A → κ → ℂ) (w ω : ℕ) (W : Set A) : Prop := ∀ c : Fin (w + 2) → κ,
  ∃ P : MvPolynomial (Fin (w + 2)) ℂ, P ≠ 0 ∧ PolynomialMatrix_4.CommonFormallyEtaleHypersurfaceChart Set.univ ω P ∧ ∀ p ∈ W, eval (θ p ∘ c) P = 0

def eval_valuation_subring_compatibility {σ : Type} (R : ℕ) (S : σ → ℂ) (q : Ideal (MvPolynomial σ ℂ)) : Prop := q.IsPrime ∧ (∀ P ∈ q, eval S P = 0) ∧
  ∀ f : MvPolynomial σ ℤ, scalar_extension_condition_1.ClosedProjectiveEmbedding f R (2 ^ R) → aeval S f = 0 → map (Int.castRingHom ℂ) f ∈ q
def polynomial_pair_relation : Prop := ∀ (α β : Type) [Fintype α] [Fintype β] (R : ℕ), ContainsSpecialLinear_1 R → Fintype.card α ≤ R → Fintype.card β ≤ R →
  ∀ (a : α → ℂ) (b : β → ℂ) q', eval_valuation_subring_compatibility (E 2 R) a q' → ∃ q, eval_valuation_subring_compatibility R (Sum.elim a b) q ∧ ∀ P, rename Sum.inl P ∈ q ↔ P ∈ q'
def square_corner_polynomial_hypothesis : Prop := ∀ (α β γ : Type) [Fintype α] [Fintype β] [Fintype γ] (R : ℕ), ContainsSpecialLinear_1 R → Fintype.card α ≤ R →
  Fintype.card β ≤ R → Fintype.card γ ≤ R → ∀ (a : α → ℂ) (b : β → ℂ) (e : γ → β) d (H : ℝ), ConjugateIntegralOrder a d H →
  (∀ q, eval_valuation_subring_compatibility R (Sum.elim a b) q → (∀ i, X (.inl i) - C (a i) ∈ q) → ∀ j, X (.inr (e j)) - C (b (e j)) ∈ q) →
    ConjugateIntegralOrder (Sum.elim a (b ∘ e)) (E 4 R * d) (E 4 R * (H + 1))
def finite_polynomial_family_for_frames : Prop := ∀ g M, Ari_100 6 g M → ∀ r R, rep_top_eq_smul g r M R → ∀ c₀ : is_admissible_complex_matrix g r M, ∃ 𝓔 : Finset (MvPolynomial (Option (is_admissible_complex_matrix g r M)) ℤ),
  (∀ f ∈ 𝓔, scalar_extension_condition_1.ClosedProjectiveEmbedding f (E 9 R) (2 ^ E 9 R) ∧ ∀ T ∈ theta_coordinate_value_pow_four_transform g r, is_admissible_matrix.co M T c₀ ≠ 0 →
    aeval (fun o : Option (is_admissible_complex_matrix g r M) => o.elim (galois_equivariant_correspondence_growth.dou_100 M) (F.exists_intermediate_field_with_indep_generators (is_admissible_matrix.co M) c₀ T)) f = 0) ∧
  ∀ x : is_admissible_complex_matrix g r M → ℂ, (∀ f ∈ 𝓔, aeval (fun o : Option (is_admissible_complex_matrix g r M) => o.elim (galois_equivariant_correspondence_growth.dou_100 M) x) f = 0) → uniform_polynomial_criterion (relation_witness_subsets g M) x →
    ∃ T ∈ theta_coordinate_value_pow_four_transform g r, is_admissible_matrix.co M T c₀ ≠ 0 ∧ F.exists_intermediate_field_with_indep_generators (is_admissible_matrix.co M) c₀ T = x

def witt_coordinate_lift_condition (T : WittCoordinateLift (g + r)) : Prop := T ∈ theta_coordinate_value_pow_four_transform g r ∧ N.admissible_witt_coordinate (local_component_lifting T) ∧ (∀ i j, |elliptic_quotient_parameter T i j| ≤ 1) ∧ ∀ i j, |(is_semisimple_ad_of_commuting T i j).re| ≤ 1
def SquareCornerBounds (b : ℕ) (T : WittCoordinateLift (g + r)) : Prop := T ∈ theta_coordinate_value_pow_four_transform g r ∧ ∃ T₀, witt_coordinate_lift_condition T₀ ∧ ∀ i j, ‖T i j - T₀ i j‖ ≤ 1 / b
def period_matrix_condition : Prop := ∀ g M, Ari_100 6 g M → ∀ r R, rep_top_eq_smul g r M R → ∀ (δ e : ℕ) (ι L β : Type) [Fintype ι] (Y : ℝ)
  (S : Finset (WittCoordinateLift (g + r))) (v : WittCoordinateLift (g + r) → ι → ℤ) (f : β → MvPolynomial (is_admissible_complex_matrix g r M) ℂ)
  (Q : L → MvPolynomial (ι ⊕ double_block_equiv (g + r)) ℂ), 0 < e → 1 ≤ Y → (∀ k, PolynomialMatrix_4.CommonFormallyEtaleHypersurfaceChart Set.univ δ (f k)) →
  (∀ l, (Q l).totalDegree ≤ δ) → (∀ p ∈ S, SquareCornerBounds R p ∧ (∀ k, eval (is_admissible_matrix.co M p) (f k) = 0) ∧
    (∀ l, eval (Sum.elim (fun i => (v p i : ℂ)) (zpow_mul_mem_padic_int_iff p)) (Q l) = 0) ∧ ∀ i, |(v p i : ℝ)| ≤ Y) →
  exists_ring_maps_with_nilpotent_images (Fintype.card ι + 40) (δ + e + Fintype.card ι + E 9 R) * Y ^ (1 / (e : ℝ)) < S.card →
  ∃ p ∈ S, ∃ p' ∈ S, ∃ (T : ℂ → WittCoordinateLift (g + r)) (d : ℂ → ι → ℂ), witt_curve_condition_1 T ∧ DifferentiablePointGerm d ∧ T 0 = p ∧
    (d 0 = fun i => (v p' i : ℂ)) ∧ complex_family_growth 1 d ∧ (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ≠ p) ∧
    ∀ t ∈ Metric.ball (0 : ℂ) 1, (∀ k, eval (is_admissible_matrix.co M (T t)) (f k) = 0) ∧ ∀ l, eval (Sum.elim (d t) (zpow_mul_mem_padic_int_iff (T t))) (Q l) = 0

def number_field_degree_condition : Prop := uniform_matrix_bound_1 7 fun g r _ _ D R => ∀ (g₁ r₁ e : ℕ) V, g₁ ≤ g → r₁ ≤ r → 0 < e → e ≤ R →
  PolynomialMatrix_4.is_relative_polynomial_zero_locus (theta_coordinate_value_pow_four_transform g r) D.θ Set.univ R V → ∀ s ∈ theta_coordinate_value_pow_four_transform g₁ r₁, ∀ (k N : ℕ) (S : Finset (WittCoordinateLift (g + r))), 1 ≤ N →
    (∀ p ∈ S, p ∈ V ∧ F.dim (theta_coordinate_value_pow_four_transform g r) D.exists_valuation_comparison_family (D.map_aeval_eq_zero_of_ker_le p) = k ∧ ∃ 𝔥, is_admissible_matrix.SmallRangeSequence 𝔥 (polynomial_sum_bound s p) ∧ PolynomialExpressionBound 𝔥 N ∧
      ∀ T ∈ theta_coordinate_value_pow_four_transform g r, is_admissible_matrix.SmallRangeSequence 𝔥 (polynomial_sum_bound s T) → T ∈ D.map_aeval_eq_zero_of_ker_le p) →
    (∀ p ∈ S, ∀ q ∈ S, HomogeneousEliminationData (D.θ p) (D.θ q) → p = q) → E 30 R * (N : ℝ) ^ (1 / (e : ℝ)) < S.card → ∃ p ∈ S, D.theta_locus_at V p
def differential_data_point_height_bound : Prop := uniform_matrix_bound_1 7 fun g r M 𝔲 D R => ∀ μ ≤ R, ∀ 𝒢 : Set (MvPolynomial (Fin μ ⊕ Fin D.n) ℤ), FiniteMatrixPresentation R 𝒢 →
  ∀ (k k₁ : Equ_100) [NumberField k] [NumberField k₁] (a : Fin μ → k), ∀ T ∈ EquivariantFiltrationFamily (theta_coordinate_value_pow_four_transform g r) D.θ 𝒢 fun i => (a i : ℂ),
    ∀ y (t : ℝ), galois_equivariant_correspondence_growth.dou_100 M ∈ k → (∀ i, definable_coordinate_bounds (D.θ T) i ∈ k) → TorusCoordinateRealization M T k₁ y → NormalizedWeightCoordinates M 𝔲 T →
      witt_lift_set_point_condition 𝔲 (EquivariantFiltrationFamily (theta_coordinate_value_pow_four_transform g r) D.θ 𝒢 fun i => (a i : ℂ)) T → DifferentialHeightData k (Gal_100 M 𝔲 T) t →
      ht y ≤ E 30 R * (field_height_constant k + t + Module.finrank ℚ k + ht a)
def square_corner_number_field_condition : Prop := ∀ g M, Ari_100 8 g M → ∀ r R, rep_top_eq_smul g r M R → ∃ c ≤ E 130 R, ∀ A : ℝ, 2 ≤ A → ∀ R' : ℕ, R ≤ R' → A ≤ R' →
  ∀ (𝔲 : Sub r) (T T' : WittCoordinateLift (g + r)) (k : Equ_100) [NumberField k] y y', OrthogonalMatrixSplitting 𝔲 → TorusCoordinateRealization M T k y → TorusCoordinateRealization M T' k y' →
    (DifferentialHeightData k (matrix_subspace_map_condition (definable_coordinate_bounds (is_admissible_matrix.co M T)) (definable_coordinate_bounds (is_admissible_matrix.co M T'))) (ht y / A + A ^ c) ∨ bounded_lift_relation 𝔲 (A ^ c) T T') ∧
    (DifferentialHeightData k (fun O => matrix_subspace_map_condition (definable_coordinate_bounds (is_admissible_matrix.co M T)) (definable_coordinate_bounds (is_admissible_matrix.co M T')) O ∧
      (T' ∉ mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) T) ∨ Gal_100 M 𝔲 T' O)) (ht y / A + A ^ c) ∨ bounded_period_condition 𝔲 (E 170 R') T')
def uniform_height_bound_condition_2 : Prop := ∀ g M, Ari_100 7 g M → ∀ r R, rep_top_eq_smul g r M R → ∀ (T : WittCoordinateLift (g + r)) (k : Equ_100) [NumberField k] y, TorusCoordinateRealization M T k y →
  ∃ (𝔥 : Lie (g + r)) (N : ℕ), is_admissible_matrix.SmallRangeSequence 𝔥 T ∧ (∀ A ∈ 𝔥, ∀ B ∈ 𝔥, A * B - B * A ∈ is_admissible_matrix.subobject_of_weighted_submodule T) ∧ PolynomialExpressionBound 𝔥 N ∧
    (N : ℝ) ≤ (Module.finrank ℚ k + ht y + 2) ^ E 40 R
def coefficient_growth_of_conjugate_order : Prop := uniform_matrix_bound_1 7 fun g r _ _ D R => ∀ p ∈ theta_coordinate_value_pow_four_transform g r, ∀ d (t : ℝ), ConjugateIntegralOrder (definable_coordinate_bounds (D.θ p)) d t →
  ∃ N : ℕ, (N : ℝ) ≤ (d + t + 2) ^ E 45 R ∧ D.BoundedCoefficientFamily (D.map_aeval_eq_zero_of_ker_le p) N
def number_field_height_condition_12 : Prop := uniform_matrix_bound_1 8 fun g r M 𝔲 D R => ∀ μ ≤ R, ∀ 𝒢 : Set (MvPolynomial (Fin μ ⊕ Fin D.n) ℤ), FiniteMatrixPresentation R 𝒢 →
  ∀ a d (H t : ℝ), ∀ p ∈ EquivariantFiltrationFamily (theta_coordinate_value_pow_four_transform g r) D.θ 𝒢 a, ConjugateIntegralOrder a d H → ConjugateIntegralOrder (Sum.elim a (definable_coordinate_bounds (D.θ p))) d t →
    ¬ D.theta_locus_at (EquivariantFiltrationFamily (theta_coordinate_value_pow_four_transform g r) D.θ 𝒢 a) p → ConjugateIntegralOrder (Sum.elim a (definable_coordinate_bounds (D.θ p))) d ((d + H + 2) ^ E 350 R) ∨
      ∃ (σ : ℂ ≃+* ℂ) (p' : WittCoordinateLift (g + r)) (𝔫 : Lie (g + r)), (∀ i, σ (a i) = a i) ∧ σ (dou_100 M) = dou_100 M ∧
        F.FilteredMatrixExpansion (theta_coordinate_value_pow_four_transform g r) D.θ σ p p' ∧ is_admissible_matrix.lie_subspace_compatible 𝔫 p' ∧ bounded_doubled_coordinates g 𝔲 ≤ 𝔫 ∧ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔫 p' ⊆ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (witt_lie_lift 𝔲 p') p' ∧
        Module.finrank ℚ 𝔲 < is_admissible_matrix.dyadic_quadratic_valuation_bound 𝔫 p' ∧ PolynomialExpressionBound 𝔫 (E 350 R)
def number_field_height_of_polynomial_height : Prop := number_field_degree_condition → differential_data_point_height_bound → square_corner_number_field_condition → number_field_height_condition_12
def rational_local_matrix_span_bound : Prop := ∀ g M, Ari_100 6 g M → ∀ r R, rep_top_eq_smul g r M R → ∀ (𝔲 : Sub r) (𝔫 : Lie (g + r)) T, is_admissible_matrix.lie_subspace_compatible 𝔫 T → bounded_doubled_coordinates g 𝔲 ≤ 𝔫 → PolynomialExpressionBound 𝔫 R →
  ∃ (𝔮 𝔟 h_arg_4013 : Lie (g + r)) (admissible_subobject : Sub r) (D₁ : dist_le_of_observable_family_close g r M admissible_subobject) (γ : GermExpressionBound (g + r)), is_admissible_matrix.SmallRangeSequence 𝔮 T ∧ bounded_doubled_coordinates g 𝔲 ≤ 𝔟 ∧
    is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔟 T = is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔫 T ∧ LieSubalgebraReduction 𝔮 𝔟 h_arg_4013 admissible_subobject ∧ EncodingSizeBounds D₁ (E 20 R) ∧ laurent_series_compatible γ ∧
    ∀ 𝔩 ∈ ({𝔮, 𝔟, h_arg_4013} : Set (Lie (g + r))), ∃ h_arg_6425, RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension γ.1) 𝔩 h_arg_6425 ∧ finite_index_span_condition h_arg_6425.toSubmodule (E 20 R)

def orbit_image_count_and_theta_bound : Prop := uniform_matrix_bound_1 7 fun g r _ _ D R => ∀ N, {S | D.is_subalgebra_orbit_image S ∧ D.BoundedCoefficientFamily S N}.ncard ≤ (N + 2) ^ E 30 R ∧
  ∀ S, D.is_subalgebra_orbit_image S → D.BoundedCoefficientFamily S N → theta_family_bound D.θ (F.dim (theta_coordinate_value_pow_four_transform g r) D.exists_valuation_comparison_family S) ((N + 2) ^ E 30 R) S
def bounded_equivariant_filtration_presentation : Prop := ∀ g M, Ari_100 8 g M → ∀ r R, rep_top_eq_smul g r M R → ∀ (𝔥 : Lie (g + r)) T, is_admissible_matrix.SmallRangeSequence 𝔥 T → PolynomialExpressionBound 𝔥 R →
  ∃ μ ≤ E 180 R, ∃ (ρ : Fin μ → ℂ) (𝒢 : Set (MvPolynomial (Fin μ ⊕ is_admissible_complex_matrix g r M) ℤ)), FiniteMatrixPresentation (E 180 R) 𝒢 ∧
    ConjugateIntegralOrder ρ (E 180 R) (E 180 R) ∧ mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔥 T) = EquivariantFiltrationFamily (theta_coordinate_value_pow_four_transform g r) (is_admissible_matrix.co M) 𝒢 ρ
def polynomial_height_hypothesis_1 : Prop := ∀ g M, Ari_100 9 g M → ∀ r R, rep_top_eq_smul g r M R → ∀ (𝔮 𝔟 h_arg_4013 : Lie (g + r)) admissible_subobject (γ : GermExpressionBound (g + r)) a,
  LieSubalgebraReduction 𝔮 𝔟 h_arg_4013 admissible_subobject → is_admissible_matrix.SmallRangeSequence 𝔮 a → laurent_series_compatible γ →
  (∀ 𝔩 ∈ ({𝔮, 𝔟, h_arg_4013} : Set (Lie (g + r))), ∃ h_arg_6425, RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension γ.1) 𝔩 h_arg_6425 ∧ finite_index_span_condition h_arg_6425.toSubmodule R) →
  ∃ μ ≤ E 190 R, ∃ (ρ : Fin μ → ℂ) (𝒢 : Set (MvPolynomial (Fin μ ⊕ is_admissible_complex_matrix g r M × is_admissible_complex_matrix g r M) ℤ)), FiniteMatrixPresentation (E 190 R) 𝒢 ∧
    ConjugateIntegralOrder ρ (E 190 R) (E 190 R) ∧ ∀ p ∈ theta_coordinate_value_pow_four_transform g r, ∀ p' ∈ theta_coordinate_value_pow_four_transform g r,
      (∀ F ∈ 𝒢, aeval (Sum.elim ρ fun k : is_admissible_complex_matrix g r M × is_admissible_complex_matrix g r M => is_admissible_matrix.co M p k.1 * is_admissible_matrix.co M p' k.2) F = 0) ↔ ∃ δ ∈ iterated_ratio_analytic_criterion g r M, ∃ δ' ∈ iterated_ratio_analytic_criterion g r M,
        is_admissible_matrix.SmallRangeSequence 𝔮 (arithmeticAction_1 δ.1 p) ∧ is_admissible_matrix.SmallRangeSequence h_arg_4013 (arithmeticAction_1 δ'.1 p') ∧ arithmeticAction_1 δ'.1 p' ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔟 (arithmeticAction_1 δ.1 p)

section
variable {A κ : Type} [Fintype κ] (X : Set A) (θ : A → κ → ℂ) (is_subalgebra_orbit_image : Set A → Prop) (sp : A → Set A) (BoundedCoefficientFamily : Set A → ℕ → Prop)
def rational_place_family (R c : ℕ) : Prop := ∀ μ ≤ R, ∀ 𝒢 : Set (MvPolynomial (Fin μ ⊕ κ) ℤ), FiniteMatrixPresentation R 𝒢 → ∀ a d (H : ℝ), ConjugateIntegralOrder a d H →
  ∀ p ∈ EquivariantFiltrationFamily X θ 𝒢 a, (∀ i, IsAlgebraic ℚ (definable_coordinate_bounds (θ p) i)) → ¬ F.theta_locus_at X θ sp (EquivariantFiltrationFamily X θ 𝒢 a) p →
    ∃ N : ℕ, (N : ℝ) ≤ (d + H + 2) ^ c ∧ BoundedCoefficientFamily (sp p) N
def domain_pair_card_and_coefficient_bounds (R c : ℕ) : Prop := ∀ μ ≤ R, ∀ 𝒢 : Set (MvPolynomial (Fin μ ⊕ κ) ℤ), FiniteMatrixPresentation R 𝒢 → ∀ a d (H : ℝ), ConjugateIntegralOrder a d H →
  ∃ ω : ℕ, (ω : ℝ) ≤ (d + H + 2) ^ c ∧ {W | F.domain_pair_condition X (F.exists_valuation_comparison_family θ) is_subalgebra_orbit_image (EquivariantFiltrationFamily X θ 𝒢 a) W}.Finite ∧
    {W | F.domain_pair_condition X (F.exists_valuation_comparison_family θ) is_subalgebra_orbit_image (EquivariantFiltrationFamily X θ 𝒢 a) W}.ncard ≤ ω ∧ ∀ W, F.domain_pair_condition X (F.exists_valuation_comparison_family θ) is_subalgebra_orbit_image (EquivariantFiltrationFamily X θ 𝒢 a) W →
      theta_family_bound θ (F.dim X (F.exists_valuation_comparison_family θ) W) ω W ∧ ∃ S, IsLeast {S | is_subalgebra_orbit_image S ∧ W ⊆ S} S ∧ BoundedCoefficientFamily S ω
end
def uniform_polynomial_growth_condition : Prop := uniform_matrix_bound_1 9 fun g r _ _ D R => rational_place_family (theta_coordinate_value_pow_four_transform g r) D.θ D.map_aeval_eq_zero_of_ker_le D.BoundedCoefficientFamily R (E (600 * ((g + r) ^ 2 + 2)) R)
def number_field_matrix_condition_4 : Prop := polynomial_pair_relation → square_corner_polynomial_hypothesis → finite_polynomial_family_for_frames → number_field_degree_condition → coefficient_growth_of_conjugate_order → number_field_height_condition_12 → rational_local_matrix_span_bound → polynomial_height_hypothesis_1 → uniform_polynomial_growth_condition
def square_corner_polynomial_condition : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 is_subalgebra_orbit_image sp BoundedCoefficientFamily ζ (R c : ℕ), F.ProjectiveImageCriterion X θ 𝒯 →
  F.Spec X θ is_subalgebra_orbit_image sp BoundedCoefficientFamily ζ → ContainsSpecialLinear_1 R → Fintype.card κ ≤ R → R ≤ c → BoundedCoefficientFamily X c → (∀ S, is_subalgebra_orbit_image S → ∃ N, BoundedCoefficientFamily S N) →
  (∀ S N N', N ≤ N' → BoundedCoefficientFamily S N → BoundedCoefficientFamily S N') → (∀ N, {S | is_subalgebra_orbit_image S ∧ BoundedCoefficientFamily S N}.ncard ≤ (N + 2) ^ c ∧
    ∀ S, is_subalgebra_orbit_image S → BoundedCoefficientFamily S N → theta_family_bound θ (F.dim X (F.exists_valuation_comparison_family θ) S) ((N + 2) ^ c) S) →
  rational_place_family X θ sp BoundedCoefficientFamily (E 1 R) c → domain_pair_card_and_coefficient_bounds X θ is_subalgebra_orbit_image BoundedCoefficientFamily R (E 3 c)
def square_corner_polynomial_hypothesis_1 : Prop := uniform_matrix_bound_1 9 fun g r _ _ D R => domain_pair_card_and_coefficient_bounds (theta_coordinate_value_pow_four_transform g r) D.θ D.is_subalgebra_orbit_image D.BoundedCoefficientFamily R (E (600 * ((g + r) ^ 2 + 3)) R)

end differentiable_function_integral_estimate
