import P.DerivationFinsetProd_M31363
import P.NormKroneckerEqMul_M76228
import P.CommonFormallyEtaleHypersurfaceChart_M43593
import P.CompatibleLevelOperators_M65533
import P.GradedFractionGenerators_M58596
import P.EvalWeightedHomogeneousScale_M64325

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods
open finite_scale_index finite_scale_index.IsHypersurfacePresentation Matrix MvPolynomial
open PolynomialMatrix_4 (is_relative_polynomial_zero_locus CommonFormallyEtaleHypersurfaceChart)
open differentiable_function_integral_estimate (theta_family_bound)

def HeightGrowthBounds (D : IsHypersurfacePresentation) (R : ℕ) : Prop := ContainsSpecialLinear_1 R ∧ projective_point_field_condition D.L R ∧ dependent_automorphy_entries ℝ R D.y₀
def IteratedIdealBounds {σ τ : Type} (R : ℕ) (α : Matrix σ τ ℚ) : Prop := ∀ i j, is_dependent_over_set R (α i j)
def Adj_101 {n : ℕ} (R : ℕ) (γ : matrix_transformation_group n) : Prop := ∀ i j, |γ.1 i j| ≤ R ∧ |γ⁻¹.1 i j| ≤ R
def Ari_100 (M R : ℕ) : Prop := 0 < M ∧ 3 ∣ M ∧ M ≤ R
structure ThetaOrbitSeparation (D D' : IsHypersurfacePresentation) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (z : complex_coordinate_condition D'.n ℝ) : Prop where
  lie : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α
  exists_common_valuation_denominator : ad D'.L ℝ z * exists_positive_trace_ratio α = 0 ∧ D'.aev_100 (D'.subobject_of_weighted_submodule z) = ⊥
  mem : ∀ y ∈ D.X, exists_positive_trace_ratio α *ᵥ y + z ∈ D'.X
def joint_value_condition {A κ κ' : Type} (X : Set A) (θ : A → κ → ℂ) (θ' : A → κ' → ℂ) (p : (κ → ℂ) × (κ' → ℂ)) : Prop :=
  ∃ y ∈ X, ∃ s s' : ℂ, s ≠ 0 ∧ s' ≠ 0 ∧ p = (s • θ y, s' • θ' y)
section
variable {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily)
structure NormalizedWeightCoordinates (M b : ℕ) : Prop where
  r : C.r M ≤ b
  bs : ∃ k ≤ b, analytic_matrix_data.AnalyticParametrization M k (C.θ M)
  one : ∀ T ∈ C.𝒯 M, T.card = 1
  ζ : is_dependent_over_set b (C.ζ M)
  sc : ‖C.θ M D.y₀‖ = 1
def graded_analytic_condition (c : ℕ) : Prop := ∀ y k η, C.GeneratedFunctionAlgebra k y → C.arithmetic_point_condition k y η → ∃ N, D.BoundedCoefficientFamily y N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def theta_frame_condition_2 (c : ℕ) : Prop := ∀ y k N, C.GeneratedFunctionAlgebra k y → D.BoundedCoefficientFamily y N →
  C.arithmetic_point_condition k y ((Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c) ∨ ∃ (U : RootCorootAxioms D.n) (X : ℕ), U ≠ ⊥ ∧
    D.ultrafilter_bounded U y ∧ U ≤ D.subobject_of_weighted_submodule y ∧ D.subalgebra_compatibility U X ∧ (X : ℝ) ≤ (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c
def arithmetic_analytic_bound (c : ℕ) : Prop := ∀ y k U X, C.GeneratedFunctionAlgebra k y → D.ultrafilter_bounded U y → U ≤ D.subobject_of_weighted_submodule y → U ≠ ⊥ →
  D.subalgebra_compatibility U X → ∃ y₁ k₁, C.GeneratedFunctionAlgebra k₁ y₁ ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * (X + 2) ^ c ∧
    Module.finrank ℚ (D.subobject_of_weighted_submodule y₁) < Module.finrank ℚ (D.subobject_of_weighted_submodule y) ∧ ∀ N₁, D.BoundedCoefficientFamily y₁ N₁ → ∃ N, D.BoundedCoefficientFamily y N ∧ N ≤ (X + N₁ + 2) ^ c
def arithmetic_analytic_bound_1 (b : ℕ) : Prop := ∀ d : ℕ, ∀ p ∈ D.X, SiegelGeometry.F.complex_polynomial_ideal_degree_condition ⊥ d (C.θ 3 p) → ∃ N ≤ b * d ^ b, D.bounded_witt_lifts (D.witt_lift_neighborhood p) N
variable (D)
def ReductionCompatible (b : ℕ) (y : complex_coordinate_condition D.n ℝ) : Prop := ∃ P, Adj_101 b P ∧ D.CompatibleValuationFamily P (1 / b) y
def finite_transformation_bound (b : ℕ) : Prop := ∀ y ∈ D.X, ∃ γ ∈ D.norm_kronecker_eq_mul 3, ReductionCompatible D b (arithmeticAction_1 γ y)
def uniform_size_condition (M b : ℕ) : Prop := D.norm_kronecker_eq_mul M ≤ Subgroup.closure {γ ∈ D.norm_kronecker_eq_mul M | Adj_101 b γ} ∧
  ∀ γ ∈ D.norm_kronecker_eq_mul 1, ∃ t, Adj_101 b t ∧ t ∈ D.norm_kronecker_eq_mul 1 ∧ t⁻¹ * γ ∈ D.norm_kronecker_eq_mul M
def matrix_transform_bounds (a b : ℕ) : Prop := ∀ U y N v, ReductionCompatible D a y → D.lie_subspace_compatible U y → D.HomogeneousMetricData U N v → ∀ i j, |v i j| ≤ b * N ^ 2
def coordinate_polynomial_complexity {κ : Type} (θ : complex_coordinate_condition D.n ℝ → κ → ℂ) (𝔉 : complex_coordinate_condition D.n ℝ → Prop) (c : ℕ → ℕ → ℕ) : Prop := ∀ (δ e : ℕ) V, 0 < e →
  is_relative_polynomial_zero_locus D.X θ Set.univ δ V → ∀ (T : ℝ) (S : Finset (complex_coordinate_condition D.n ℝ)) (v : complex_coordinate_condition D.n ℝ → transform_compatible D.n ℤ), 1 ≤ T →
    (∀ p ∈ S, p ∈ V ∧ 𝔉 p ∧ D.weighted_witt_matrix_condition ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ i j, |(v p i j : ℝ)| ≤ T) →
    c δ e * T ^ (1 / (e : ℝ)) < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (y : ℂ → complex_coordinate_condition D.n ℝ) (w : ℂ → transform_compatible D.n ℂ),
      D.PowerSeriesIntegralModel y ∧ SiegelGeometry.DifferentiablePointGerm (SiegelGeometry.exists_uniform_residue_bound w) ∧ y 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ SiegelGeometry.complex_family_growth 1 (SiegelGeometry.exists_uniform_residue_bound w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ V ∧ D.weighted_witt_matrix_condition (w t) (y t)
def prime_transform_condition {κ : Type} (θ : complex_coordinate_condition D.n ℝ → κ → ℂ) (b : ℕ) (c : ℕ → ℕ → ℕ) : Prop := ∃ 𝔉, (∀ y ∈ D.X, ∃ γ ∈ D.norm_kronecker_eq_mul 3, 𝔉 (arithmeticAction_1 γ y)) ∧
  (∀ U y N v, 𝔉 y → D.lie_subspace_compatible U y → D.HomogeneousMetricData U N v → ∀ i j, |v i j| ≤ b * N ^ b) ∧ coordinate_polynomial_complexity D θ 𝔉 c
end

variable (F : ℕ → ℕ) (S : DerivationEmbeddingInvariance)
structure ExplicitInequalities_1 : Prop where
  nm : ∀ D M R, HeightGrowthBounds D R → Ari_100 M R → NormalizedWeightCoordinates (S.C D) M (F R)
  transfer_invariant_valuation_predicate : ∀ D D' α z M M' R, HeightGrowthBounds D R → HeightGrowthBounds D' R → Ari_100 M R → Ari_100 M' R → IteratedIdealBounds R α → dependent_automorphy_entries ℝ R z → ThetaOrbitSeparation D D' α z →
    bounded_automorphy_condition (F R) (joint_value_condition D.X ((S.C D).θ M) fun y => (S.C D').θ M' (exists_positive_trace_ratio α *ᵥ y + z))
def intermediate_field_valuation_extension_condition_2 : Prop := ∃ S, ExplicitInequalities_1 F S
def pol_105 : Prop := ∀ n (L : IntegralLieBracket n) R, ContainsSpecialLinear_1 R → projective_point_field_condition L R → ∀ J ∈ homogeneous_system_of_integral_extension L, ∃ J' ∈ prime_quotient_substitution_relations L J, dependent_automorphy_entries ℝ (F R) J'
def valuation_reduction_principle : Prop := ∀ D R, HeightGrowthBounds D R → finite_transformation_bound D (F R) ∧ matrix_transform_bounds D R (F R) ∧ ∀ M, 0 < M → M ≤ R → uniform_size_condition D M (F R)
def is_admissible_theta_system : Prop := ∀ D R, HeightGrowthBounds D R → graded_analytic_condition (S.C D) (F R)
def weighted_degree_sequence_condition : Prop := ∀ D R, HeightGrowthBounds D R → theta_frame_condition_2 (S.C D) (F R)
def even_theta_relations_condition_4 : Prop := ∀ D R, HeightGrowthBounds D R → arithmetic_analytic_bound (S.C D) (F R)
def theta_relations_field_condition : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) b, ContainsSpecialLinear_1 b → D.n ≤ b → is_dependent_over_set b (C.ζ 3) → graded_analytic_condition C b → theta_frame_condition_2 C b → arithmetic_analytic_bound C b → arithmetic_analytic_bound_1 C (A 1 b)
def exists_auxiliary_polynomial_degree_bound (n b δ e : ℕ) : ℕ := exists_ring_maps_with_nilpotent_images (n ^ 2 + 60) (δ + e + b)
def intermediate_field_valuation_extension_property : Prop := ∀ D R, HeightGrowthBounds D R → prime_transform_condition D ((S.C D).θ 3) (F R) (exists_auxiliary_polynomial_degree_bound D.n (F R))
def tripotent_extension_condition : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily), ∃ b, prime_transform_condition D (C.θ 3) b (exists_auxiliary_polynomial_degree_bound D.n b)
def polynomial_degree_condition_154 : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily), ∃ b c, (∀ e, Monotone (c · e)) ∧ prime_transform_condition D (C.θ 3) b c

def complex_coordinate_control (D : IsHypersurfacePresentation) {κ : Type} (θ : complex_coordinate_condition D.n ℝ → κ → ℂ) (K : Set ℂ) (ω : ℝ) (V : Set (complex_coordinate_condition D.n ℝ)) : Prop :=
  {W | SiegelGeometry.F.domain_pair_condition D.X (SiegelGeometry.F.exists_valuation_comparison_family θ) D.is_subalgebra_orbit_image V W}.Finite ∧ ({W | SiegelGeometry.F.domain_pair_condition D.X (SiegelGeometry.F.exists_valuation_comparison_family θ) D.is_subalgebra_orbit_image V W}.ncard : ℝ) ≤ ω ∧
    ∀ W, SiegelGeometry.F.domain_pair_condition D.X (SiegelGeometry.F.exists_valuation_comparison_family θ) D.is_subalgebra_orbit_image V W → ∀ c : Fin (SiegelGeometry.F.dim D.X (SiegelGeometry.F.exists_valuation_comparison_family θ) W + 2) → κ, ∃ (e : ℕ) (P : MvPolynomial _ ℂ),
      (e : ℝ) ≤ ω ∧ P ≠ 0 ∧ CommonFormallyEtaleHypersurfaceChart K e P ∧ ∀ y ∈ W, eval (θ y ∘ c) P = 0
def polynomial_coefficient_condition_10 : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) b c, ContainsSpecialLinear_1 b → D.n ≤ b → C.r 3 ≤ b → is_dependent_over_set b (C.ζ 3) → arithmetic_analytic_bound_1 C b → prime_transform_condition D (C.θ 3) b c →
  ∀ δ d e K V, 0 < e → complex_intermediate_field_bound d K → is_relative_polynomial_zero_locus D.X (C.θ 3) K δ V →
    complex_coordinate_control D (C.θ 3) K ((exists_ring_maps_with_nilpotent_images 3 b * (c (δ + 1) (exists_ring_maps_with_nilpotent_images 2 b * e) + 1)) ^ 8 * (d : ℝ) ^ (1 / (e : ℝ))) V ∧
    ∀ W, SiegelGeometry.F.domain_pair_condition D.X (SiegelGeometry.F.exists_valuation_comparison_family (C.θ 3)) D.is_subalgebra_orbit_image V W → ∃ U y, D.SmallRangeSequence U y ∧ IsLeast {S | D.is_subalgebra_orbit_image S ∧ W ⊆ S} (mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) (D.analytic_sequence_of_auxiliary_hypotheses U y)) ∧
      fib_100.finite_index_span_condition U ((exists_ring_maps_with_nilpotent_images 3 b * (c (δ + 1) (exists_ring_maps_with_nilpotent_images 2 b) + 1) * d) ^ exists_ring_maps_with_nilpotent_images 2 b)
structure CoordinateComplexityBounds {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) (M b : ℕ) : Prop where
  exi_138 : ContainsSpecialLinear_1 b ∧ D.n ≤ b ∧ Ari_100 M b
  nm : NormalizedWeightCoordinates C 3 b ∧ NormalizedWeightCoordinates C M b
  transfer_invariant_valuation_predicate : ∀ γ ∈ D.norm_kronecker_eq_mul 1, bounded_automorphy_condition b (joint_value_condition D.X (C.θ M) fun y => C.θ M (arithmeticAction_1 γ y)) ∧ bounded_automorphy_condition b (joint_value_condition D.X (C.θ M) (C.θ 3))
  gen : uniform_size_condition D M b
  complex_of_rooted_direction_system : arithmetic_analytic_bound_1 C b
def projective_image_with_scalar_integrality : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) M b c, CoordinateComplexityBounds C M b → (∀ e, Monotone (c · e)) → prime_transform_condition D (C.θ 3) b c → ∀ J ∈ homogeneous_system_of_integral_extension D.L, D.y₀ ∈ prime_quotient_substitution_relations D.L J →
  ∃ (r : ℕ) (θ : Fin r → DifferentialGeneratingSystem D.L J → ℂ), ∃ ζ, ProjectiveImageCriterion D.L J θ M (A 30 b) ζ ∧
    derivation_scalar_integrality D.L J θ M ζ (fun δ e => exists_ring_maps_with_nilpotent_images 9 (c (exists_ring_maps_with_nilpotent_images 3 (δ + A 30 b)) (A 30 b * e) + δ + e + A 30 b)) (A 30 b)
def exists_bounded_graded_analytic_family : Prop := ∀ (D : IsHypersurfacePresentation) M, 0 < M → 3 ∣ M → ∃ (C : D.LevelIndexedCoordinateFamily) (b : ℕ), CoordinateComplexityBounds C M b
def multivariate_polynomial_condition_62 : Prop := exists_bounded_graded_analytic_family → projective_image_with_scalar_integrality → (polynomial_degree_condition_154 → Uniform_1) ∧ (tripotent_extension_condition → ExplicitConstantsForm_1)
structure AffineRelationSystem : Prop where
  transfer_invariant_valuation_predicate : GradedFractionGenerators F ∧ ∀ R, ContainsSpecialLinear_1 R → F R ≤ ack 10 R
  nm : ExplicitInequalities_1 F S
  frame_residual : pol_105 F
  red : valuation_reduction_principle F
  ar : is_admissible_theta_system F S ∧ weighted_degree_sequence_condition F S ∧ even_theta_relations_condition_4 F S
  lie_102 : intermediate_field_valuation_extension_property F S
def polynomial_filtration_condition_2 : Prop := theta_relations_field_condition → projective_image_with_scalar_integrality → ∀ F S, AffineRelationSystem F S → residue_model_polynomial_vector_condition

end PolynomialMethods
