import P.NormalizedWeightCoordinates_M71329
import P.WeightPairingOfTwistedConjugacy_M52665
import P.AuxiliaryPolynomialBounds_M96979
import P.ArithmeticVarietyCondition_M52712

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.multivariate_polynomial_condition_29
open finite_scale_index finite_scale_index.IsHypersurfacePresentation Matrix Complex Metric
open analytic_on_complex_ball (differential_height_family_condition sum_100)
open H (theta_family_height aeval_preserves_congruence BoundedPolynomialData)
open holds_after_finite_extension (HomogeneousConePresentation)
open SiegelGeometry (real_matrix_of_int DifferentialHeightData)
def pos_def_congruence_height_data : Prop := ∀ n R, ContainsSpecialLinear_1 R → n ≤ R → ∀ Q : transform_compatible n ℝ, Q.PosDef → ∃ (P : matrix_transformation_group n) (χ : Fin n → ℝ), DifferentialHeightData (1 / A 1 R) ((real_matrix_of_int P.1)ᵀ * Q * real_matrix_of_int P.1) χ
def complex_transform_relation : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] R, ContainsSpecialLinear_1 R → Fintype.card κ ≤ R → ∀ (Q B P P' : Matrix κ κ ℝ) (Z : Matrix κ κ ℤ) χ (ν : ℝ),
  P * P' = 1 → real_matrix_of_int Z = P' * B * P → DifferentialHeightData (1 / R) (Pᵀ * Q * P) χ → Q.det ≠ 0 → Bᵀ * Q = Q * B → 0 < ν → (B * B).trace ≤ ν →
    ∀ i j, |(Z i j : ℝ)| ≤ A 1 R * ν
def analytic_differential_condition_79 : Prop := ∀ R (f : ℂ → ℂ) (s : ℝ), ContainsSpecialLinear_1 R → DifferentiableOn ℂ f (ball 0 (1 + 1 / R)) → (∀ q ∈ ball (0 : ℂ) (1 + 1 / R), ‖f q‖ ≤ R * s) →
  s ≤ R * ‖f 1‖ → ∃ ν ≤ R ^ 3, s * ν.factorial ≤ R ^ 5 * ‖iteratedDeriv ν f 0‖
section
variable (D : IsHypersurfacePresentation) (R b : ℕ)
def polar_bilinear_form : Set (complex_coordinate_condition D.n ℝ) := {y ∈ D.X | ‖y‖ ≤ b}
def exi_101 {E : Type} [Norm E] (y : E) : ℝ := (b * (1 + ‖y‖)) ^ b
def tangent_size (α : transform_compatible D.n ℚ) : Prop := D.OrderedFamilyIso D α ∧ IteratedIdealBounds b α
def analytic_derivative_condition_35 : Prop := PointedDifferentialAlgebra b (· ∈ homogeneous_system_of_integral_extension D.L) ∧ PointedDifferentialAlgebra b (· ∈ D.X) ∧ PointedDifferentialAlgebra b (differential_height_family_condition D) ∧ (PointedDifferentialAlgebra b fun p : complex_coordinate_condition D.n ℂ × complex_coordinate_condition D.n ℝ × complex_coordinate_condition D.n ℝ => D.PeriodUniformization p.1 p.2.1 p.2.2) ∧
  (PointedDifferentialAlgebra b fun p : complex_coordinate_condition D.n ℝ × complex_coordinate_condition D.n ℝ × complex_coordinate_condition D.n ℂ => p.1 ∈ D.X ∧ p.2.1 ∈ D.X ∧ p.2.2 = D.co p.1 p.2.1) ∧
  (PointedDifferentialAlgebra b fun p : transform_compatible D.n ℂ × complex_coordinate_condition D.n ℝ × ℂ => p.2.1 ∈ D.X ∧ p.2.2 = D.automorphy_factor_pow_ne_zero_and_continuous p.1 p.2.1) ∧ PointedDifferentialAlgebra b fun p : complex_coordinate_condition D.n ℝ × ℝ => p.1 ∈ D.X ∧ p.2 = sum_100 D p.1
def base_point_fiber_ncard_le : Prop := {z ∈ homogeneous_system_of_integral_extension D.L | N.exists_rational_intertwiner_of_weight_vanishing D z = N.exists_rational_intertwiner_of_weight_vanishing D D.y₀}.ncard ≤ b
def differential_extension_property : Prop := (∀ y ∈ D.X, ∃ P, D.CompatibleValuationFamily P (1 / b) y) ∧ D.CompatibleValuationFamily 1 (1 / b) D.y₀ ∧
  (∀ P P' y, D.CompatibleValuationFamily P (1 / R) y → D.CompatibleValuationFamily P' (1 / R) y → Adj_101 b (P⁻¹ * P')) ∧ ∀ M, 0 < M → M ≤ R → ∃ f : matrix_transformation_group D.n → Fin b,
    ∀ P P' y y', D.CompatibleValuationFamily P (1 / R) y → D.CompatibleValuationFamily P' (1 / R) y' → f P = f P' → P' * P⁻¹ ∈ D.norm_kronecker_eq_mul M
def analytic_derivation_condition_1 : Prop := (∀ y ∈ D.X, ‖y‖ * sum_100 D y ≤ b ∧ 1 ≤ exi_101 b y * sum_100 D y ∧ ‖D.co D.y₀ y‖ ≤ b) ∧
  ∀ g, differential_height_family_condition D g → ∀ i j, |g i j| ≤ b * (1 + ‖g *ᵥ D.y₀‖) ∧ |g⁻¹ i j| ≤ b * (1 + ‖g *ᵥ D.y₀‖)
def domain_matrix_and_nilpotent_norm_bounds : Prop := (∀ y ∈ D.X, (∀ x, ‖x‖ ^ 2 ≤ b * (1 + ‖y‖) ^ 2 * (x ⬝ᵥ D.exists_exponential_summability y *ᵥ x)) ∧ (∀ i j, |D.exists_exponential_summability y i j| ≤ b * (1 + ‖y‖) ^ 2) ∧
  ∀ a, N.ProductFieldAutomorphism D a → ∀ i j, |a i j| ≤ b * ((1 + ‖a *ᵥ y‖) * (1 + ‖y‖))) ∧ ‖D.y₀‖ ≤ b ∧
    ∀ x : complex_coordinate_condition D.n ℝ, ad D.L ℝ x ^ 3 = 0 → ‖x‖ ≤ b * ‖D.pm D.y₀ *ᵥ block_mem_lie_algebra_iff x‖
def ScaledLaurentMonomialData (c : HomogeneousConePresentation D) : Prop := dependent_automorphy_entries ℂ b c.B ∧ (∀ v (ρ : ℝ), 1 ≤ ρ → ball v ρ⁻¹ ⊆ c.Ω → ‖c.pt v‖ ≤ (b * ρ) ^ b) ∧ ∀ y ∈ D.X, ‖c.cd y‖ ≤ b ∧ (∀ v ∈ closedBall (c.cd y) (exi_101 b y)⁻¹, v ∈ c.Ω ∧
  ‖c.pt v - y‖ ≤ exi_101 b y * ‖v - c.cd y‖) ∧ ∀ x ∈ D.X, ‖c.cd x - c.cd y‖ ≤ exi_101 b y * ‖x - y‖
def differential_valuation_family_criterion : Prop := (∃ c, ScaledLaurentMonomialData D b c) ∧ ∀ c : HomogeneousConePresentation D, dependent_automorphy_entries ℂ R c.B → ScaledLaurentMonomialData D b c
def analytic_coordinate_bound_2 : Prop := ∃ e ≤ b, ∃ u : D.norm_kronecker_eq_mul 3 → ℝ, Summable u ∧ ∑' γ, u γ ≤ b ∧
  ∀ y ∈ D.X, ∀ γ : D.norm_kronecker_eq_mul 3, sum_100 D (arithmeticAction_1 γ.1 y) ^ e ≤ (1 + ‖y‖) ^ e * u γ
def analytic_ball_equivalence_bound : Prop := ∀ (β : ℂ → complex_coordinate_condition D.n ℝ) z (r : ℝ), Set.MapsTo β (ball z r) D.X →
  AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) (ball z r) → ∀ t ∈ ball z r, H.Eqv D ((r / (r - ‖t - z‖)) ^ b) (β z) (β t)
def derivative_growth_condition : Prop := ∃ 𝒮 : Finset (transform_compatible D.n ℚ), 𝒮.card ≤ b ∧ (∀ P ∈ 𝒮, IsUnit P) ∧ ∀ (p N : ℕ) (a : transform_compatible D.n (RankedValueSpace.EventuallyRingHom p)), p.Prime →
  Lie.ProductFieldAutomorphism D.L a → RankedValueSpace.matrix_level_condition N a → ∃ P ∈ 𝒮, ∃ d α, integral_matrix_polynomial_bound.WeightedPullbackData D D d α ∧ RankedValueSpace.matrix_level_condition 1 (a⁻¹ * RankedValueSpace.skew_adjoint_of_hermitian_contraction p (α * P))
def analytic_differentiation_condition_1 : Prop := ∃ z ∈ polar_bilinear_form D b, dependent_automorphy_entries ℝ b z ∧ D.aev_100 (D.subobject_of_weighted_submodule z) = ⊥
def local_tangent_approximation : Prop := ∃ a ≤ b, 0 < a ∧ ∀ x ∈ polar_bilinear_form D R, ∀ Q : ℕ, 0 < Q → ∀ y ∈ D.X, ‖y - x‖ ≤ 1 / a →
  ∃ α, tangent_size D ((b * Q) ^ b) α ∧ ‖y - aeval_preserves_congruence D α x‖ ≤ 1 / Q
variable {D}
structure BoundedProjectionData (a : D.CompactDomainData) : Prop where
  N : ∀ j i, |a.N j i| ≤ b
  K : ∃ ρ ≤ b, a.K = polar_bilinear_form D ρ
  transfer_invariant_valuation_predicate : ∃ π : Fin 5 → transform_compatible D.n ℚ, (∀ i, IteratedIdealBounds b (π i)) ∧ (∀ j, π 4 *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a.N j) = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a.N j)) ∧ ∑ i, π i = 1 ∧
    (∀ i j, π i * π j = if i = j then π i else 0) ∧ ∀ s : ℚ, 0 < s → D.OrderedFamilyIso D (∑ i : Fin 5, s ^ (2 - (i.val : ℤ)) • π i)
structure PeriodGrowthBounds (a : D.CompactDomainData) : Prop where
  tr : ∀ x ∈ a.K, ∀ z : Fin a.m → ℂ, (∀ j, -(1 / b : ℝ) ≤ (z j).im) → ∃ y, D.PeriodUniformization (a.complex_linear_combination_1 z) x y ∧ ‖y‖ ≤ exi_101 b z ∧
    ‖D.automorphy_factor_pow_ne_zero_and_continuous (D.e2 (a.complex_linear_combination_1 z)) x‖ ≤ exi_101 b z ∧ 1 ≤ exi_101 b z * ‖D.automorphy_factor_pow_ne_zero_and_continuous (D.e2 (a.complex_linear_combination_1 z)) x‖
  ht : ∀ x ∈ a.K, ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) → ∀ y, D.PeriodUniformization (a.complex_linear_combination_1 fun j => I * t j) x y → ‖y‖ ≤ b * (1 + ‖t‖) ∧ ‖t‖ ≤ b * (1 + ‖y‖)
  sys : ∀ y ∈ D.X, ∀ γ, real_matrix_condition D.L D.y₀ γ → arithmeticAction_1 γ y ∈ a.set → ‖arithmeticAction_1 γ y‖ ≤ b * (1 + ‖y‖)
  exists_maximal_ideal_of_valuation : ∃ α, tangent_size D b α ∧ ∀ y ∈ a.set, ‖aeval_preserves_congruence D α y‖ ≤ b + ‖y‖ / R
  sh : ∀ ν : Fin a.m → ℚ, (∀ j, is_dependent_over_set R (ν j)) → ∃ α, tangent_size D b α ∧ ∀ z x y, D.PeriodUniformization (a.complex_linear_combination_1 z) x y → D.PeriodUniformization (a.complex_linear_combination_1 fun j => z j + ν j) x (aeval_preserves_congruence D α y)
variable (D)
def analytic_section_property : Prop := ∀ y, ReductionCompatible D R y → ∃ a : D.CompactDomainData, BoundedProjectionData b a ∧ y ∈ a.set
def differential_compatibility_3 : Prop := ∀ y, ReductionCompatible D R y → ∀ γ, real_matrix_condition D.L D.y₀ γ → ‖y‖ ≤ b * (1 + ‖arithmeticAction_1 γ y‖)
def analytic_derivative_bounds : Prop := ∀ y ∈ D.X, ∃ γ ∈ D.norm_kronecker_eq_mul 3, ∃ a : D.CompactDomainData, BoundedProjectionData b a ∧ arithmeticAction_1 γ y ∈ a.set
def analytic_chain_rule_condition : Prop := ∀ a : D.CompactDomainData, BoundedProjectionData R a → PeriodGrowthBounds R b a
def global_growth_of_local_norm_bound : Prop := ∀ k f (s : ℝ), D.OrthogonalTripotentDecomposition 3 k f → (∀ y ∈ polar_bilinear_form D b, ‖f y‖ ≤ s) → ∀ y ∈ D.X, ‖f y‖ ≤ s * exi_101 b y ^ (k + 1)
def global_norm_bound_of_tangent_bounds : Prop := ∀ k ≤ R, ∀ f (s : ℝ), D.OrthogonalTripotentDecomposition 3 k f → ∀ x ∈ polar_bilinear_form D R,
  (∀ α, tangent_size D b α → ‖aeval_preserves_congruence D α x - x‖ ≤ 1 / R → ‖f (aeval_preserves_congruence D α x)‖ ≤ s) → ∀ y ∈ D.X, ‖f y‖ ≤ s * exi_101 b y
def analytic_lifting_condition : Prop := ∀ k ≤ R, ∀ f (s : ℝ) (a : D.CompactDomainData), BoundedProjectionData R a → D.OrthogonalTripotentDecomposition 3 k f → (∀ y ∈ D.X, ‖f y‖ ≤ s * exi_101 R y) → ∀ x ∈ a.K, s ≤ R * ‖f x‖ →
  ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) → ∀ y, D.PeriodUniformization (a.complex_linear_combination_1 fun j => I * t j) x y →
    ∃ α, tangent_size D b α ∧ s * Real.exp (-(b * (1 + ‖y‖))) ≤ ‖f (aeval_preserves_congruence D α y)‖
variable {D} (C : D.LevelIndexedCoordinateFamily)
abbrev exists_valuation_witnesses : complex_coordinate_condition D.n ℝ → ℝ := theta_family_height D (C.θ 3) (C.𝒯 3)
def analytic_differential_condition_93 : Prop := ∀ j ≤ R, ∀ (P : MvPolynomial (Fin (C.r 3)) ℂ) (s : ℝ), P.IsHomogeneous j →
  (∀ y ∈ polar_bilinear_form D b, ‖P.eval (C.θ 3 y)‖ ≤ s) → ∀ x ∈ polar_bilinear_form D R, ∀ y ∈ D.X, ‖P.eval (C.θ 3 y)‖ * ‖C.θ 3 x‖ ^ j ≤ b * s * ‖C.θ 3 y‖ ^ j
def weighted_theta_norm_transform_bound : Prop := ∀ α, tangent_size D R α → ∀ k ≤ R, analytic_matrix_data.AnalyticParametrization 3 k (C.θ 3) → ∀ y ∈ D.X,
  ‖C.θ 3 (aeval_preserves_congruence D α y)‖ ^ 2 * sum_100 D (aeval_preserves_congruence D α y) ^ k ≤ b * (‖C.θ 3 y‖ ^ 2 * sum_100 D y ^ k)
def derivative_estimate_condition : Prop := ∀ α, tangent_size D R α → ∀ y ∈ D.X, (exists_valuation_witnesses C (aeval_preserves_congruence D α y) / b) ^ b ≤ exists_valuation_witnesses C y
def analytic_projection_condition : Prop := ∀ y ∈ D.X, ‖C.θ 3 y‖ ≤ exi_101 b y ∧ 1 ≤ exi_101 b y * ‖C.θ 3 y‖
def exists_compact_translate_with_exp_decay : Prop := ∀ y ∈ D.X, ∃ γ ∈ D.norm_kronecker_eq_mul 3, ∃ a : D.CompactDomainData, BoundedProjectionData b a ∧ arithmeticAction_1 γ y ∈ a.set ∧ exists_valuation_witnesses C y ≤ b * Real.exp (-(‖arithmeticAction_1 γ y‖ / b))
def valuation_witness_exp_lower_bound : Prop := ∀ y ∈ D.X, Real.exp (-(b * (1 + ‖y‖))) ≤ exists_valuation_witnesses C y
def analytic_jacobian_condition : Prop := ∀ c : HomogeneousConePresentation D, dependent_automorphy_entries ℂ R c.B → ∀ x ∈ polar_bilinear_form D R, ∀ t i₀, differential_height_family_condition D t → (∀ i, ‖SiegelGeometry.F.exists_intermediate_field_with_indep_generators (C.θ 3) i₀ (t *ᵥ x) i‖ ≤ 1) → C.θ 3 (t *ᵥ x) i₀ ≠ 0 →
  ∃ I : Fin c.N → _, (exists_valuation_witnesses C (t *ᵥ x) / b) ^ b ≤ ‖(fderiv ℂ (fun v => SiegelGeometry.F.exists_intermediate_field_with_indep_generators (C.θ 3) i₀ (t *ᵥ c.pt v) ∘ I) (c.cd x)).det‖
def differential_estimate_condition : Prop := ∀ y ∈ D.X, ∀ Y : ℝ, 0 ≤ Y → Real.exp (-Y) ≤ exists_valuation_witnesses C y → ∃ γ ∈ D.norm_kronecker_eq_mul 3, ‖arithmeticAction_1 γ y‖ ≤ b * (1 + Y)
def analytic_extension_hypotheses : Prop := ∀ k, (∀ i, D.OrthogonalTripotentDecomposition 3 k (C.θ 3 · i)) → ∀ y ∈ D.X, ∃ γ ∈ D.norm_kronecker_eq_mul 3,
  exists_valuation_witnesses C y * ((1 + ‖arithmeticAction_1 γ y‖) * (1 + ‖C.θ 3 y‖ ^ 2 * sum_100 D y ^ k)) ^ R ≤ b
def valuation_witness_power_comparison : Prop := ∃ q ≤ b, 0 < q ∧ ∀ m ≤ R, ∀ y ∈ D.X, ∃ α, BoundedPolynomialData D q α ∧ exists_valuation_witnesses C y ≤ b * exists_valuation_witnesses C (aeval_preserves_congruence D α y) ^ m
def frame_jacobian_det_lower_bound : Prop := ∀ c : HomogeneousConePresentation D, dependent_automorphy_entries ℂ R c.B → ∀ x ∈ polar_bilinear_form D R, ∀ t r, differential_height_family_condition D t → r = (exists_valuation_witnesses C (t *ᵥ x) / b) ^ b →
  ∃ (i₀ : _) (I : Fin c.N → _), r ≤ 1 ∧ (∀ i, ‖SiegelGeometry.F.exists_intermediate_field_with_indep_generators (C.θ 3) i₀ (t *ᵥ x) i‖ ≤ 1) ∧
    AnalyticOnNhd ℂ (fun v => SiegelGeometry.F.exists_intermediate_field_with_indep_generators (C.θ 3) i₀ (t *ᵥ c.pt v) ∘ I) (ball (c.cd x) r) ∧
    (∀ v ∈ ball (c.cd x) r, v ∈ c.Ω ∧ C.θ 3 (t *ᵥ c.pt v) i₀ ≠ 0 ∧ ‖SiegelGeometry.F.exists_intermediate_field_with_indep_generators (C.θ 3) i₀ (t *ᵥ c.pt v)‖ ≤ 3) ∧
    r ≤ ‖(fderiv ℂ (fun v => SiegelGeometry.F.exists_intermediate_field_with_indep_generators (C.θ 3) i₀ (t *ᵥ c.pt v) ∘ I) (c.cd x)).det‖
end
variable (F : ℕ → ℕ) (S : DerivationEmbeddingInvariance)
def valuation_derivation_principle (P : IsHypersurfacePresentation → ℕ → ℕ → Prop) : Prop := ∀ D R b, HeightGrowthBounds D R → F R ≤ b → P D R b
def local_section_map_property (P : ∀ {D : IsHypersurfacePresentation}, ℕ → ℕ → D.LevelIndexedCoordinateFamily → Prop) : Prop := valuation_derivation_principle F fun D R b => P R b (S.C D)
def admissible_growth := valuation_derivation_principle F fun D _ => analytic_derivative_condition_35 D
def number_field_extension_condition_17 := valuation_derivation_principle F fun D _ => base_point_fiber_ncard_le D
def analytic_matrix_condition_5 := valuation_derivation_principle F differential_extension_property
def normal_level_definability_and_projection := valuation_derivation_principle F fun D _ => domain_matrix_and_nilpotent_norm_bounds D
def coordinate_sublattice_1 := valuation_derivation_principle F fun D R b => matrix_transform_bounds D R b
def analytic_section_derivation_principle := valuation_derivation_principle F analytic_section_property
def analytic_differential_data_3 := valuation_derivation_principle F differential_compatibility_3
def smooth_continuity_condition_2 := valuation_derivation_principle F fun D _ => analytic_derivation_condition_1 D
def differential_continuity_condition_36 := valuation_derivation_principle F differential_valuation_family_criterion
def summable_orbit_majorant_condition := valuation_derivation_principle F fun D _ => analytic_coordinate_bound_2 D
def local_valuation_condition_5 := valuation_derivation_principle F fun D _ => analytic_ball_equivalence_bound D
def analytic_differential_data_2 := valuation_derivation_principle F fun D _ => derivative_growth_condition D
def complex_matrix_function_condition := valuation_derivation_principle F fun D _ => analytic_differentiation_condition_1 D
def weighted_atlas_transform := valuation_derivation_principle F local_tangent_approximation
def matrix_norm_bound_1 := valuation_derivation_principle F fun D _ => analytic_derivative_bounds D
def analytic_matrix_data := valuation_derivation_principle F analytic_chain_rule_condition
def analytic_field_condition := valuation_derivation_principle F fun D _ => global_growth_of_local_norm_bound D
def analytic_differential_criterion := valuation_derivation_principle F global_norm_bound_of_tangent_bounds
def square_corner_polynomial_hypothesis := valuation_derivation_principle F analytic_lifting_condition
def general_type_finite_sup_condition := local_section_map_property F S analytic_differential_condition_93
def siegel_uniformization_of_galois_compatibility := local_section_map_property F S weighted_theta_norm_transform_bound
def weighted_polynomial_atlas_transform := local_section_map_property F S derivative_estimate_condition
def nilpotent_period_map_det_norm_criterion := local_section_map_property F S fun _ => analytic_projection_condition
def SubobjectUltraproduct := local_section_map_property F S fun _ => exists_compact_translate_with_exp_decay
def galois_integral_coordinate := local_section_map_property F S fun _ => valuation_witness_exp_lower_bound
def polynomial_boundedness := local_section_map_property F S analytic_jacobian_condition
def signed_level_action_growth_bounds := local_section_map_property F S fun _ => differential_estimate_condition
def number_field_valuation_bound := local_section_map_property F S analytic_extension_hypotheses
def polynomial_condition_over_number_field := local_section_map_property F S valuation_witness_power_comparison
def chart_jacobian_lower_bound := local_section_map_property F S frame_jacobian_det_lower_bound
theorem valuation_derivation_principle.up {F F' P} (h : valuation_derivation_principle F P) (l : ∀ R, F R ≤ F' R) : valuation_derivation_principle F' P := fun D R b s k => h D R b s ((l R).trans k)

end PolynomialMethods.multivariate_polynomial_condition_29
