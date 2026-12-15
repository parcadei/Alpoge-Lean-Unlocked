import P.NormKroneckerEqMul_M76228
import P.DifferentialHeightData_M91580
import P.ThetaLevelHypotheses_M21750

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.F
open finite_scale_index finite_scale_index.IsHypersurfacePresentation Matrix
open SiegelGeometry (complex_family_growth exists_uniform_residue_bound)
open SiegelGeometry.F (exists_valuation_comparison_family)
open PolynomialMatrix_4 (is_relative_polynomial_zero_locus span_complexity_bound)

section
variable (D : IsHypersurfacePresentation) (M : ℕ) {κ : Type} (θ : complex_coordinate_condition D.n ℝ → κ → ℂ)
def coordinate_neighborhood_1 (y : complex_coordinate_condition D.n ℝ) : Set (complex_coordinate_condition D.n ℝ) := mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) (D.analytic_sequence_of_auxiliary_hypotheses (D.subobject_of_weighted_submodule y) y)
def coordinate_set_bound_2 (S : Set (complex_coordinate_condition D.n ℝ)) (N : ℕ) : Prop := ∃ U y, D.SmallRangeSequence U y ∧ D.subalgebra_compatibility U N ∧ S = mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) (D.analytic_sequence_of_auxiliary_hypotheses U y)
abbrev field_matrix_data := dyadic_derivation_condition D.L D.y₀ (D.norm_kronecker_eq_mul M)
def finite_transformation_bound (PP : Finset (matrix_transformation_group D.n)) (c : ℝ) : Prop := ∀ y ∈ D.X, ∃ γ ∈ D.norm_kronecker_eq_mul M, ∃ P ∈ PP, D.CompatibleValuationFamily P c (arithmeticAction_1 γ y)
def matrix_transform_bounds (P : matrix_transformation_group D.n) (c C : ℝ) : Prop := ∀ U y N, D.CompatibleValuationFamily P c y → D.lie_subspace_compatible U y → D.subalgebra_compatibility U N →
  ∃ v : transform_compatible D.n ℤ, (∀ i j, |(v i j : ℝ)| ≤ C * N ^ 2) ∧ ∀ a, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (v *ᵥ a) ∈ U ∧
    ∀ x ∈ U, ((N : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a - prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (v *ᵥ a)) ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ x = 0
def arithmetic_analytic_bound_1 (b : ℕ) : Prop := ∀ d, ∀ p ∈ D.X, SiegelGeometry.F.complex_polynomial_ideal_degree_condition ⊥ d (θ p) → ∃ N ≤ b * d ^ b, coordinate_set_bound_2 D M (coordinate_neighborhood_1 D M p) N
def coordinate_polynomial_complexity (𝔉 : complex_coordinate_condition D.n ℝ → Prop) (C : ℕ → ℕ → ℕ) : Prop := ∀ (δ e : ℕ) V, 0 < e → is_relative_polynomial_zero_locus D.X θ Set.univ δ V →
  ∀ (T : ℝ) (S : Finset (complex_coordinate_condition D.n ℝ)) (v : complex_coordinate_condition D.n ℝ → transform_compatible D.n ℤ), 1 ≤ T →
    (∀ p ∈ S, p ∈ V ∧ 𝔉 p ∧ D.weighted_witt_matrix_condition ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ i j, |(v p i j : ℝ)| ≤ T) →
    C δ e * T ^ (1 / (e : ℝ)) < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (y : ℂ → complex_coordinate_condition D.n ℝ) (w : ℂ → transform_compatible D.n ℂ),
      D.PowerSeriesIntegralModel y ∧ SiegelGeometry.DifferentiablePointGerm (exists_uniform_residue_bound w) ∧ y 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ complex_family_growth 1 (exists_uniform_residue_bound w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ V ∧ D.weighted_witt_matrix_condition (w t) (y t)
def ModularDivisibilityData (b : ℕ) (C : ℕ → ℕ → ℕ) : Prop := 0 < b ∧ ∃ PP c, PP.card ≤ b ∧ finite_transformation_bound D M PP c ∧
  ∀ P ∈ PP, matrix_transform_bounds D P c b ∧ coordinate_polynomial_complexity D θ (D.CompatibleValuationFamily P c) C
def complex_matrix_bound_1 (ζ : ℂ) (C : ℕ → ℕ → ℕ) (k : ℕ) : Prop := ∀ Γ, D.norm_kronecker_eq_mul M ≤ Γ → Γ ≤ D.norm_kronecker_eq_mul 1 → ∀ V, Closed_1 D.L D.y₀ Γ V →
  (∃ (δ d : ℕ) (K : IntermediateField ℚ ℂ), complex_intermediate_field_bound d K ∧ ζ ∈ K ∧ is_relative_polynomial_zero_locus D.X θ K δ V) ∧
  ∀ (δ d e : ℕ) (K : IntermediateField ℚ ℂ), 0 < e → complex_intermediate_field_bound d K → ζ ∈ K → is_relative_polynomial_zero_locus D.X θ K δ V →
    {W | domain_pair_condition D.L D.y₀ Γ V W}.Finite ∧ ∃ ω : ℕ, (ω : ℝ) ≤ C δ e * (d : ℝ) ^ (1 / (e : ℝ)) ∧
      {W | domain_pair_condition D.L D.y₀ Γ V W}.ncard ≤ ω ∧ ∀ W, domain_pair_condition D.L D.y₀ Γ V W → (∃ Z, is_relative_polynomial_zero_locus D.X θ K ω Z ∧ ValuationExtensionWithFrame D.L D.y₀ Γ W Z) ∧
        ∃ S, IsLeast {S | dyadic_derivation_condition D.L D.y₀ Γ S ∧ W ⊆ S} S ∧ subgroup_growth_condition_1 D.L D.y₀ Γ ((C δ 1 * d : ℝ) ^ k) S
def CompatibleLevelOperators {r : ℕ} (θ' : Fin r → DifferentialGeneratingSystem D.L D.y₀ → ℂ) (ζ : ℂ) (a : ℕ) : Prop := ∀ K : IntermediateField ℚ ℂ, ζ ∈ K → ∀ (δ : ℕ) V,
  (height_region_condition D.L D.y₀ θ' K δ V → is_relative_polynomial_zero_locus D.X θ K (a * δ) V) ∧ (is_relative_polynomial_zero_locus D.X θ K δ V → height_region_condition D.L D.y₀ θ' K (a * δ : ℕ) V)
end

def matrix_descent_condition_1 : Prop := indexed_box_principle fun D M _ _ θ => (∀ S, field_matrix_data D M S ↔ ∃ U y, D.SmallRangeSequence U y ∧ S = mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) (D.analytic_sequence_of_auxiliary_hypotheses U y)) ∧
  ∀ p ∈ D.X, IsLeast {S | field_matrix_data D M S ∧ p ∈ S} (coordinate_neighborhood_1 D M p) ∧ SiegelGeometry.F.dim D.X (exists_valuation_comparison_family θ) (coordinate_neighborhood_1 D M p) = D.sd p ∧
    ∀ N, coordinate_set_bound_2 D M (coordinate_neighborhood_1 D M p) N ↔ ∃ U, D.SmallRangeSequence U p ∧ D.dyadic_quadratic_valuation_bound U p = D.sd p ∧ D.subalgebra_compatibility U N
def field_tower_condition_1 : Prop := indexed_box_principle fun D M _ _ θ => ∀ V U N v (y : ℂ → complex_coordinate_condition D.n ℝ) (w : ℂ → transform_compatible D.n ℂ),
  SiegelGeometry.F.Closed_1 D.X (exists_valuation_comparison_family θ) V → D.PowerSeriesIntegralModel y → SiegelGeometry.DifferentiablePointGerm (exists_uniform_residue_bound w) → complex_family_growth 1 (exists_uniform_residue_bound w) → w 0 = v.map (Int.cast : ℤ → ℂ) →
  D.HomogeneousMetricData U N v → D.SmallRangeSequence U (y 0) → D.dyadic_quadratic_valuation_bound U (y 0) = D.sd (y 0) →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ V ∧ D.weighted_witt_matrix_condition (w t) (y t)) → SiegelGeometry.F.theta_locus_at D.X θ (coordinate_neighborhood_1 D M) V (y 0)
def intermediate_field_matrix_condition_19 : Prop := ∀ (D : IsHypersurfacePresentation) M, 0 < M → ∃ c PP, 0 < c ∧ finite_transformation_bound D M PP c
def field_matrix_condition : Prop := ∀ (S : DerivationEmbeddingInvariance) (D : IsHypersurfacePresentation) M, 0 < M → 3 ∣ M → ∀ ζ, (S.C D).ζ M ∈ IntermediateField.adjoin ℚ {ζ} →
  SiegelGeometry.F.Spec D.X ((S.C D).θ M) (field_matrix_data D M) (coordinate_neighborhood_1 D M) (coordinate_set_bound_2 D M) ζ
def eventual_theta_arithmetic_bound : Prop := ∀ S, theta_relations_field_condition S → ∀ (D : IsHypersurfacePresentation) M, 0 < M → 3 ∣ M → ∃ b₀, ∀ b ≥ b₀, arithmetic_analytic_bound_1 D M ((S.C D).θ M) b
def intermediate_field_condition_7 : Prop := indexed_box_principle fun D _ _ _ θ => ∀ P c, 0 < c → ∃ C, coordinate_polynomial_complexity D θ (D.CompatibleValuationFamily P c) C
def field_generation_condition_6 : Prop := indexed_box_principle fun D M _ _ θ => ∀ b C δ n, ModularDivisibilityData D M θ b C → 0 < n →
  span_complexity_bound D.X θ (coordinate_neighborhood_1 D M) (coordinate_set_bound_2 D M) δ n (b * C δ (2 * n) * b)
def projective_image_growth_condition_1 : Prop := indexed_box_principle fun D M κ _ θ => ∀ ζ b C, IsAlgebraic ℚ ζ → SiegelGeometry.F.Spec D.X θ (field_matrix_data D M) (coordinate_neighborhood_1 D M) (coordinate_set_bound_2 D M) ζ →
  ModularDivisibilityData D M θ b C → arithmetic_analytic_bound_1 D M θ b → 16 ≤ b → Fintype.card κ ≤ b →
    complex_matrix_bound_1 D M θ ζ (fun δ e => (exists_ring_maps_with_nilpotent_images 3 b * (C (δ + 1) (16 * b * e) + 1)) ^ 8) (8 * b)
def exists_compatible_level_operators : Prop := indexed_box_principle fun D M _ _ θ => SiegelGeometry.F.ideal_locus_condition θ SiegelGeometry.F.Alg_100 D.X → ∀ ζ, IsAlgebraic ℚ ζ →
  ∃ (R r a : ℕ) (θ' : Fin r → DifferentialGeneratingSystem D.L D.y₀ → ℂ) (ζ' : ℂ), ζ ∈ IntermediateField.adjoin ℚ {ζ'} ∧ ProjectiveImageCriterion D.L D.y₀ θ' M R ζ' ∧ CompatibleLevelOperators D θ θ' ζ' a

end PolynomialMethods.F
