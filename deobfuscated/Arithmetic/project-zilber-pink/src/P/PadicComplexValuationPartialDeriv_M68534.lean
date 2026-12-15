import P.LocalNumberFieldEstimate_M25263
import P.PrimeTransformCondition_M19091
import P.AnalyticAtOfLocalCondition_M64508

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.integral_polynomial_hypothesis
open Matrix NumberField Module
open L (SurjectiveParabolicLieEndomorphism)
open multivariate_polynomial_analytic_hypothesis (Pad_200 pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition Ari_100 SiegelGeneratorStep)
open E (Equ_100 embedded_point_condition complex_linear_map_of_rational conjugate_orbit_condition analytic_matrix_condition_17)
open indexed_polynomial_row hiding PadicComplexValuation GeneralPosition_1 WeightFiltrationSplitting
open finitary_prime_condition (Val SeparatingLevelCoordinates PadicComplexValuation WeightedIrreducibilityBounds ZeroFreePolydisc EquivariantProjection)
open polynomial_differentiation_condition_1 (com_124 has_valuation_pullback_bounds)
open finite_scale_index.Top (is_admissible_form hypersurface_root_condition)
def graded_family_arithmetic_condition (mm : ℕ) {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) (y : complex_coordinate_condition D.n ℝ) (U : RootCorootAxioms D.n) (t : complex_coordinate_condition D.n ℤ) {p : ℕ} (v : Pad_200 p) (E : ℕ) (x : complex_coordinate_condition D.n ℝ) (w : ℕ → matrix_transformation_group D.n)
    (𝔱 : RootCorootAxioms D.n) (δ₀ : transform_compatible D.n ℚ) : Prop := 3 < p ∧ ∃ r₀ γ c e δ, C.GaloisLevelCompatibility v.σ y y γ ∧ MatrixReduction.ProjectiveBoxChart C v r₀ y γ c E e x w 𝔱 δ₀ δ ∧
  PolynomialMethods.ArithmeticPolynomial_4.root_coroot_sequence_condition mm p E (map_aeval_eq_zero_of_ker_le D U ⊔ scaled_matrix_product_expansion D U t) t y x γ w 𝔱
def number_field_degree_condition_24 (mm : ℕ) : Prop := ∀ D : IsHypersurfacePresentation, ∃ c : ℕ, ∀ 𝔱 x B a f d, D.SmallRangeSequence 𝔱 x → Adj_100 D 𝔱 B a f d → 0 < mm → ∃ d', 0 < d' ∧ d' ≤ (B + 2) ^ c ∧
  ∀ (l : ℕ) [Fact l.Prime] (N : ℕ), ¬ l ∣ d' → 0 < N → N.Coprime l → ∃ (s : transform_compatible D.n ℚ) (q : ℕ) (A : transform_compatible D.n ℤ), D.Hom D s ∧
    (∀ b ∈ 𝔱, s *ᵥ b = b) ∧ q.Coprime (l * N) ∧ polynomial_ideal_point_set_condition q s ∧ (q : ℚ) • (s - 1) = (N : ℚ) • pairing_condition_of_abs_det_le A ∧
      s ∈ Algebra.adjoin ℚ {ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)} ∧ CanonicalAnticommutationRelations 0 ⊤ (translated_coordinate_estimate l 𝔱) (complex_linear_map_of_rational (s ^ mm))
variable (S : DerivationEmbeddingInvariance)
namespace level_subgroup.N
def frobenius_family_compatibility {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) (y : complex_coordinate_condition D.n ℝ) (U : RootCorootAxioms D.n) (t : complex_coordinate_condition D.n ℤ) {p : ℕ} (v : Pad_200 p) (E : ℕ) (x : complex_coordinate_condition D.n ℝ) (w : ℕ → matrix_transformation_group D.n)
    (𝔱 : RootCorootAxioms D.n) (δ₀ : transform_compatible D.n ℚ) : Prop := 3 < p ∧ ∃ r₀ γ c e δ, C.GaloisLevelCompatibility v.σ y y γ ∧ MatrixReduction.ProjectiveBoxChart C v r₀ y γ c E e x w 𝔱 δ₀ δ ∧
  PolynomialMethods.ArithmeticLinearRelations.root_sequence_compatibility p (map_aeval_eq_zero_of_ker_le D U ⊔ scaled_matrix_product_expansion D U t) t y x w 𝔱
def PolynomialListBounds {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {k y} (R : PrimeAnalyticFamily C k y) (U : RootCorootAxioms D.n) (t : complex_coordinate_condition D.n ℤ) (e : transform_compatible D.n ℂ) (K : Equ_100) (N : ℕ) (s : BoundedAnalyticChart k) : Prop :=
  0 < N ∧ ∀ p (v : Pad_200 p) (σ : BoundedAnalyticChart k) E x w 𝔱 δ₀, v.σ = σ → ¬ p ∣ N → R.PeriodGrowthBounds N σ s → frobenius_family_compatibility C y U t v E x w 𝔱 δ₀ → ProjectiveThetaUniformization D.L e (exists_unique_adic_variable_lift e 𝔱) K
def ExtendedRiemannHypothesis_1 : Prop := lie_valuation_induction S fun _ D _ k _ R U t _ => ∀ e (K : Equ_100) (G₀ : Subgroup (BoundedAnalyticChart k)), padic_presentation_condition D U e → FiniteDimensional ℚ K → G₀.index ≠ 0 →
  ∃ N, ∃ s ∈ G₀, PolynomialListBounds R U t e K N s
def subgroup_polynomial_list_bounds_of_valuations : Prop := analytic_matrix_condition_17 → number_field_valuation_condition_65 S → linearized_chart_valuation_condition → ExtendedRiemannHypothesis_1 S
end level_subgroup.N
def minimal_polynomial_bound (mm : ℕ) : Prop := ∀ D U₀, hypersurface_root_condition D U₀ → has_valuation_pullback_bounds D → ∃ c N₀ : ℕ, 0 < N₀ ∧ ∀ y ∈ derivation_residue_set U₀, ∀ k η U t (B : ℕ), (S.C D).GeneratedFunctionAlgebra k y → (S.C D).arithmetic_point_condition k y η →
  BoundedCentralizerWitness D y U t B → let X : ℝ := finrank ℚ k + η + B + 2
  ∃ (r : ℕ) (k₁ : Equ_100), 0 < r ∧ Real.log r ≤ X ^ c ∧ FiniteDimensional ℚ k₁ ∧ finrank ℚ ↥(k ⊔ k₁) ≤ c * finrank ℚ k ∧ mem_and_fixed_by_compatible_automorphisms r (BoundedAnalyticChart k₁) ∧
    ∀ k' (R : PrimeAnalyticFamily (S.C D) k' y) p (v : Pad_200 p) (σ : BoundedAnalyticChart k') d, k₁ ≤ k' → IntegralValuations_3.val_166 v → v.σ = σ → ¬ p ∣ r → R.PeriodGrowthBounds N₀ σ 1 → R.ControlledMovingFrame σ p d →
      ∃ E x w 𝔱 δ₀, graded_family_arithmetic_condition mm (S.C D) y U t v E x w 𝔱 δ₀ ∧ (E : ℝ) ≤ (X + p) ^ c
def minpoly_bound_condition (mm : ℕ) : Prop := lie_valuation_induction S fun c D C k y R U t B => ∀ p (v : Pad_200 p) (σ : BoundedAnalyticChart k) E x w 𝔱 δ₀, v.σ = σ → graded_family_arithmetic_condition mm C y U t v E x w 𝔱 δ₀ →
  ∃ (d : ℕ) (𝓑 : Finset ℕ), 0 < d ∧ d ≤ (B + E + 2) ^ c ∧ 2 ^ 𝓑.card ≤ E ∧ ∀ (l : ℕ) [Fact l.Prime] W, ¬ l ∣ d * p → l ∉ 𝓑 →
    EventuallyRingHom p w W → CanonicalAnticommutationRelations c (translated_coordinate_estimate l (map_aeval_eq_zero_of_ker_le D U)) ((translated_coordinate_estimate l 𝔱).map W.mulVecLin) (R.ϱ l σ)
def bounded_field_generators (mm : ℕ) : Prop := ∀ f : ℕ, lie_valuation_induction S fun c D C k y R U t B => ∀ e (K : Equ_100) [NumberField K] p (v : Pad_200 p) (σ : BoundedAnalyticChart k) (E : ℕ) x w 𝔱 δ₀, padic_presentation_condition D U e →
  finrank ℚ K ≤ f → v.σ = σ → graded_family_arithmetic_condition mm C y U t v E x w 𝔱 δ₀ → ProjectiveThetaUniformization D.L e (exists_unique_adic_variable_lift e 𝔱) K →
  ∃ N, level_subgroup.N.PolynomialListBounds R U t e K N σ ∧ (N : ℝ) ≤ (B + Real.log (p + E) + Real.log |(discr K : ℝ)| + 2) ^ c
def minimal_polynomial_degree_condition (mm : ℕ) : Prop := ∀ D' : IsHypersurfacePresentation, lie_valuation_induction S fun c D C k y R U t _ => ∀ y' (R' : PrimeAnalyticFamily (S.C D') k y') U' β e e' ψ (K : Equ_100) p (v : Pad_200 p) (σ : BoundedAnalyticChart k)
  (E d m : ℕ) x w 𝔱 δ₀, embedded_point_condition D' U' y' → LieFactorIsomorphism ψ U U' β e e' → v.σ = σ → graded_family_arithmetic_condition mm C y U t v E x w 𝔱 δ₀ → ProjectiveThetaUniformization D.L e (exists_unique_adic_variable_lift e 𝔱) K → R'.ControlledMovingFrame σ p d →
  0 < m → (∀ (l : ℕ) [Fact l.Prime] (j : ℕ), ∀ a ∈ U, R'.ϱ l σ ^ (m * j) *ᵥ coordinate_lift_mul_vec (β *ᵥ a) = map_mod_principal β *ᵥ R.ϱ l σ ^ (m * j) *ᵥ coordinate_lift_mul_vec a) →
  ∀ M, Ari_100 p M → ∃ x' h_arg_1795 δ, minpoly ℚ δ = minpoly ℚ δ₀ ∧ Gal_100 D y U t ((E + d) ^ c) x' h_arg_1795 δ ∧ MonodromySubspaceConditions ψ p ((E + d) ^ c) δ ∧ root_algebra_compatibility D K e h_arg_1795 ∧
    SiegelGeneratorStep C v ((E + d) ^ c) M x' y ∧ SiegelGeneratorStep C v ((E + d) ^ c) M y x'
theorem graded_family_arithmetic_condition.padic_complex_valuation_partial_deriv {mm D C y U t p v E x w 𝔱 δ₀} (h : @graded_family_arithmetic_condition mm D C y U t p v E x w 𝔱 δ₀) : level_subgroup.N.frobenius_family_compatibility C y U t v E x w 𝔱 δ₀ :=
  let ⟨projection_eq_of_bracket_eq_zero, r₀, γ, c, e, δ, a, k, s⟩ := h; ⟨projection_eq_of_bracket_eq_zero, r₀, γ, c, e, δ, a, k, s.2⟩
end finite_scale_index.integral_polynomial_hypothesis
namespace PolynomialMethods.NumberFieldPolynomials_5
open finite_scale_index integral_polynomial_hypothesis
open finite_scale_index.Top (hypersurface_root_condition)
open polynomial_differentiation_condition_1 (has_valuation_pullback_bounds)
variable (S : DerivationEmbeddingInvariance) (D D' : IsHypersurfacePresentation) (U₀ : RootCorootAxioms D.n) (m f R : ℕ)
def number_field_polynomial := norm_bound_high_imaginary fun h : minimal_polynomial_bound S m ∧ hypersurface_root_condition D U₀ ∧ has_valuation_pullback_bounds D => h.1 D U₀ h.2.1 h.2.2
def minimal_polynomial_data_1 := norm_sq_mul_pow_le_sum_of_squares fun h : number_field_degree_condition_24 m => h D
def minimal_polynomial_coefficients := norm_sq_mul_pow_le_sum_of_squares fun h : minpoly_bound_condition S m => h D
def minimal_polynomial_degree := norm_sq_mul_pow_le_sum_of_squares fun h : bounded_field_generators S m => h f D
def minimal_polynomial_data := norm_sq_mul_pow_le_sum_of_squares fun h : minimal_polynomial_degree_condition S m => h D' D
structure DyadicComplexityBounds : Prop where
  complexity_select_option : hypersurface_root_condition D U₀
  sz : PolynomialExpressionBound D R
  dyadic_quadratic_valuation_bound : (S.C D).r 3 ≤ R ∧ is_dependent_over_set R ((S.C D).ζ 3)
  exists_integral_tuple_nonvanishing : ∃ c ≤ R, ∃ n ≤ R, finite_prime_family S D c n
  transcendence_basis_specialization_step : ∃ r₀ ≤ R, ∃ _ : Fact r₀.Prime, 2 < r₀ ∧ (∀ y ∈ D.X, y ∈ derivation_residue_set U₀ → MatrixReduction.WeightedIrreducibilityBounds D r₀ y) ∧ ArithmeticPolynomial_4.LatticeSpanningWitness S D R r₀
def intermediate_bound_of_dyadic_complexity : Prop := ∀ D U₀ R, coordinate_set_bound R → DyadicComplexityBounds S D U₀ R → ∃ c ≤ A 300 R, algebraic_matroid_rank_union_adjoin S D U₀ c
def bounded_prime_parameters_of_dyadic_bounds : Prop := ∀ D D' U₀ h_arg_12012 f R, coordinate_set_bound R → DyadicComplexityBounds S D U₀ R → finite_prime_condition_12 D R → DyadicComplexityBounds S D' h_arg_12012 R → f ≤ R → ∃ c ≤ A 300 R, finite_prime_parameters S D D' U₀ h_arg_12012 f c
def number_field_minpoly_condition_2 : Prop := F.CanonicalHeights_1 → F.lie_trace_nondegeneracy → F.lie_normalizer_reduction_2 → F.continuous_polynomial_condition_36 → finite_scale_index.valuation_reduction_principle → finite_scale_index.unlikely_intersection_height_bound → fib_100.stabilizer_lift_compatibility → IntegralValuations_3.valuation_conditions_comap_iff → SiegelGeometry.weighted_degree_sequence_condition.number_field_valuation_property → ArithmeticLinearRelations.matrix_prime_hypothesis →
  ∀ S, indexed_polynomial_row.Ext S → indexed_polynomial_row.number_field_valuation_condition_65 S → indexed_polynomial_row.linearized_chart_valuation_condition → intermediate_bound_of_dyadic_complexity S ∧ bounded_prime_parameters_of_dyadic_bounds S
end PolynomialMethods.NumberFieldPolynomials_5
