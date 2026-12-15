import P.FormalPointLift_M42851
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.LocalScaleAlgebraCondition_M41873
import P.PolynomialDegreeHypothesis_M93829
import P.ExistsUniqueAlgebraicCoordinateData_M58312
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PadicLieComparison
open Matrix finite_scale_index.RankedValueSpace Filter Topology
open multivariate_polynomial_analytic_hypothesis (Pad_200 Ari_100)
open W (BoundedAlgebraicInteger)
def intermediate_field_generation : Prop := uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 16)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {D _ p _} e _ => ∀ (P : WittCoordinateLift e) b γ η j (t : complex_coordinate_condition D.n ℤ), AnalyticParametrization P b γ → subset_polynomial P γ η j → fib_100.centralizes_rational_vector D P.y (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) →
  η *ᵥ isa_101 p (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) = isa_101 p (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) → ∀ a, ad e.H.L ℂ (P.E *ᵥ fun i => (t i : ℂ)) *ᵥ a = 0 ↔
    ad e.H.L ℂ (P.E *ᵥ fun i => (t i : ℂ)) *ᵥ e.C j *ᵥ a = 0
def exists_power_series_injective_linear_part : Prop := uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 15)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {_ C p _} e _ => ∀ (P : WittCoordinateLift e) h, AffineLieMorphism P h → ∃ (i : _) (G : Fin (C.r 3) → MvPowerSeries (Fin e.s.m) e.w.V),
  Function.Injective (of fun a k => (MvPowerSeries.coeff (Finsupp.single k 1) (G a)).1).mulVec ∧
  ∀ (ev : MvPowerSeries (Fin e.s.m) e.w.V →ₐ[e.w.V] e.w.V) Q y E,
    AlgebraicCoordinateData P h (∑ k, ((p : ℂ) * (ev (.X k)).1) • Pi.single (e.s.low k).1 1) Q → LieRepresentationData 3 1 Q y E →
      C.θ 3 y i ≠ 0 ∧ ∀ a, SiegelGeometry.F.exists_intermediate_field_with_indep_generators (C.θ 3) i y a = (ev (G a)).1
def matrix_vector_compatibility_of_parametrization : Prop := uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 17)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {D _ p _} e _ => ∀ U t Λ (P : WittCoordinateLift e) b γ η j, GeneralPosition_1 D U t P.y → witt_lift_compatible U t Λ P → AnalyticParametrization P b γ → subset_polynomial P γ η j →
  η *ᵥ isa_101 p (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) = isa_101 p (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) → (∀ a ∈ U, η *ᵥ isa_101 p a ∈ Submodule.span (EventuallyRingHom p) (isa_101 p '' (U : Set (complex_coordinate_condition D.n ℚ)))) →
  ∃ n : ℕ, 0 < n ∧ ∀ a, e.C j ^ n *ᵥ a ∈ growth_coordinate_locus e.toHomogeneousMonomialCircuit Λ → automorphy_factor_submodule e.toHomogeneousMonomialCircuit Λ a
def field_extension_property_4 : Prop := integral_prime_condition → siegel_generator_step_condition → prime_integrality_condition → ideal_matrix_condition_1 → zero_free_polydisc_criterion → local_bounded_lie_filtration_condition → substitution_valuation_extension_condition → analytic_polynomial_family_condition → exists_unique_algebraic_coordinate_data → normalized_theta_ratio_evaluation → exists_power_series_injective_linear_part → exists_eventually_eq_of_polynomial_relations → matrix_vector_condition_of_zariski_density → matrix_vector_compatibility_of_parametrization
def level_factorization_of_power_stability : Prop := local_coefficient_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 3)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun e _ => ∀ Λ b j ϱ (n : ℕ), 0 < n → (∃ k ∈ growth_subalgebra.G e.H ⊤ e.W.toSubring, b = k * e.H.exists_uniform_valuation_bound_of_is_algebraic e.μ e.ϖ) → e.Gal_100 ⊤ ϱ →
  e.root_datum_compatible ϱ b → e.root_datum_compatible ϱ j → (∀ i, e.H.wt i ≠ 0 → (ϱ⁻¹ * e.C j * ϱ) i i ≠ 1) → (∀ i i', e.v.ν (((j - 1) ^ e.s.N) i i').1 < 1) →
  (∀ a, e.C j ^ n *ᵥ a ∈ growth_coordinate_locus e.toHomogeneousMonomialCircuit Λ → a ∈ growth_coordinate_locus e.toHomogeneousMonomialCircuit Λ) →
  (∃ k ∈ growth_subalgebra.G e.H Λ e.W.toSubring, b = k * e.H.exists_uniform_valuation_bound_of_is_algebraic e.μ e.ϖ) ∧ ∃ h_loc_11591, e.Gal_100 Λ h_loc_11591 ∧ ∀ g, e.root_datum_compatible ϱ g → e.root_datum_compatible h_loc_11591 g
def intermediate_field_extension_condition_4 : Prop := growth_subalgebra.root_element_product_factorization → exists_unique_algebraic_coordinate_data → mem_growth_locus_iff_ad_zero_and_automorphy → intermediate_field_generation → matrix_vector_compatibility_of_parametrization → level_factorization_of_power_stability → field_of_definition_condition
def intermediate_field_descent : Prop := ∀ d J : ℕ, PolynomialMethods.Y.determinant_product_equations ((PolynomialMethods.Y.WeightedIrreducibilityBounds d).eve_100 (PolynomialMethods.Y.WeightedIrreducibilityBounds J)) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1) PolynomialMethods.Y.WeightedIrreducibilityBounds fun (c : ℕ) => ∀ (X : ℝ) (τ : Fin d → ℂ) (φ : MvPowerSeries (Fin d) ℂ) (P : MvPolynomial (Option (Fin d)) ℂ),
  2 ≤ X → P ≠ 0 → (P.totalDegree : ℝ) ≤ X → (∀ μ, BoundedAlgebraicInteger X (P.coeff μ)) → (∀ i, tangent_size X (τ i)) →
  MvPolynomial.aeval (fun o : Option _ => o.elim φ fun i => .C (τ i) + .X i) P = 0 →
  ∀ ν : _ →₀ ℕ, ν.degree ≤ J → tangent_size (X ^ c) (φ.coeff ν)
def number_field_extension_condition_14 : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) (s : HomogeneousMonomialCircuit) K N (g : integral_matrix_polynomial_bound.IntegerRingDomain C s.s K N) (d J : ℕ), FiniteDimensional ℚ K → PolynomialMethods.Y.determinant_product_equations ((PolynomialMethods.Y.WeightedIrreducibilityBounds C).eve_100 ((PolynomialMethods.Y.WeightedIrreducibilityBounds s).eve_100 ((PolynomialMethods.Y.WeightedIrreducibilityBounds g).eve_100 ((PolynomialMethods.Y.WeightedIrreducibilityBounds d).eve_100 (PolynomialMethods.Y.WeightedIrreducibilityBounds J))))) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1) PolynomialMethods.Y.WeightedIrreducibilityBounds fun (c : ℕ) =>
  ∀ (X : ℝ) (x : g.R →+* ℂ) (ψ : g.R →+* MvPowerSeries (Fin d) ℂ) (W : complex_coordinate_condition s.s.N (MvPowerSeries (Fin d) ℂ)), 2 ≤ X →
    (∀ a, x (g.o a) = (a : K)) → FormalPointLift (d := d) s g x ψ W →
    (∀ j (ν : _ →₀ ℕ), ν.degree ≤ J → tangent_size X ((ψ (g.f j)).coeff ν)) → ∀ i (ν : _ →₀ ℕ), ν.degree ≤ J → tangent_size (X ^ c) ((W i).coeff ν)
def number_field_comparison : Prop := ∀ s : HomogeneousMonomialCircuit, (∀ a : complex_coordinate_condition s.s.N ℂ, (∀ Z, wit_100 s.H s.μ ⊤ Z → ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 → (ex s.H Z *ᵥ a) i = 0) → a = 0) →
  PolynomialMethods.Y.determinant_product_equations (PolynomialMethods.Y.WeightedIrreducibilityBounds s) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1) PolynomialMethods.Y.WeightedIrreducibilityBounds fun (c : ℕ) => ∀ (X : ℝ) Λ (q : transform_compatible s.s.N ℂ) (W Z : complex_coordinate_condition s.s.N (MvPowerSeries (Fin (det_linear_evaluations_eq_det_mul_det s Λ)) ℂ)), 2 ≤ X → Lie.ProductFieldAutomorphism s.H.L q → wit_100 s.H s.μ ⊤ W →
    wit_100 s.H s.μ Λ Z → (∀ i, (W i).constantCoeff = 0 ∧ (Z i).constantCoeff = 0) →
    Function.Injective (of fun a k => MvPowerSeries.coeff (Finsupp.single k 1) (Z a)).mulVec →
    RingBifiltration s.H s.μ (ex s.H (-Z) * q.map MvPowerSeries.C * ex s.H W) → (∀ i (ν : _ →₀ ℕ), ν.degree ≤ 3 → tangent_size X ((W i).coeff ν)) →
    (∃ L : transform_compatible s.s.N ℂ, (∀ i j, tangent_size (X ^ c) (L i j)) ∧ ∀ a, automorphy_factor_submodule s Λ (q *ᵥ a) ↔ L *ᵥ a = 0) ∧
      (Λ = ⊤ → (∀ i (ν : _ →₀ ℕ), ν.degree ≤ 3 → tangent_size X ((Z i).coeff ν)) → ∀ i j, tangent_size (X ^ c) (q i j))
def even_theta_relation_condition (S : DerivationEmbeddingInvariance) : Prop := ∀ D (g : LocalSubgroupData D (S.C D)), Top.is_admissible_form D → polynomial_differentiation_condition_1.has_valuation_pullback_bounds D → PolynomialMethods.Y.determinant_product_equations ((PolynomialMethods.ArithmeticPolynomial_4.CompatibleTorsionAction S D).eve_100 ((PolynomialMethods.Y.WeightedIrreducibilityBounds D).eve_100 (PolynomialMethods.Y.WeightedIrreducibilityBounds g))) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 3) PolynomialMethods.Y.WeightedIrreducibilityBounds fun (c : ℕ) => ∀ a ∈ g.𝒢, ∀ x y E k η U t (B : ℕ), a.power_series_evaluation_condition x y E →
  (S.C D).GeneratedFunctionAlgebra k y → (S.C D).arithmetic_point_condition k y η → GeneralPosition_1 D U t y → D.subalgebra_compatibility U B → (∀ i, |t i| ≤ B) → ∃ L : Fin 2 → transform_compatible g.s.N ℂ,
    (∀ l i j, tangent_size ((Module.finrank ℚ k + η + B + 2) ^ c) (L l i j)) ∧ ∀ z, z ∈ E.mulVec '' invariant_eq_prod_one_sub_sq D U t y ↔ ∀ l, L l *ᵥ z = 0
def number_field_extension_condition_102 : Prop := ∀ S, indexed_polynomial_row.polynomial_degree_relation_condition S → indexed_polynomial_row.polynomial_degree_hypothesis_5 → bounded_automorphic_norm_identity → zero_free_polydisc_criterion → local_bounded_lie_filtration_condition → exists_bifiltered_root_lattice_data → mem_growth_locus_iff_ad_zero_and_automorphy → intermediate_field_descent → intermediate_field_descent_condition_1 → number_field_extension_condition_14 → number_field_comparison → even_theta_relation_condition S
def intermediate_field_comparison_1 : Prop := ∀ s : HomogeneousMonomialCircuit, PolynomialMethods.Y.determinant_product_equations (PolynomialMethods.Y.WeightedIrreducibilityBounds s) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1) PolynomialMethods.Y.WeightedIrreducibilityBounds fun (c : ℕ) => PolynomialMethods.Y.determinant_product_equations (PolynomialMethods.Y.WeightedIrreducibilityBounds s) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1) PolynomialMethods.Y.WeightedIrreducibilityBounds fun (r : ℕ) => ∀ (k : H.Equ_100) (X : ℝ) (L : Fin 2 → transform_compatible s.s.N ℂ) Λ, ∀ q ∈ growth_subalgebra.G s.H ⊤ (⊤ : Subring ℂ), FiniteDimensional ℚ k →
  2 ≤ X → (∀ l i j, tangent_size X (L l i j)) → (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∀ z, (∀ l, L l *ᵥ z = 0) → ∀ l, L l *ᵥ (σ ∘ z) = 0) →
  RingBifiltration s.H s.μ q → (∀ z, q *ᵥ z ∈ growth_coordinate_locus s Λ ↔ ∀ l, L l *ᵥ z = 0) → ∃ (k' : H.Equ_100) (b : Fin r → ℂ), k ≤ k' ∧ FiniteDimensional ℚ k' ∧
    Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧ (∀ i, b i ∈ k' ∧ tangent_size ((Module.finrank ℚ k + X) ^ c) (b i)) ∧
    ∃ q' ∈ growth_subalgebra.G s.H ⊤ (Subring.closure (Set.range b)), RingBifiltration s.H s.μ q' ∧ ∀ z, q' *ᵥ z ∈ growth_coordinate_locus s Λ ↔ ∀ l, L l *ᵥ z = 0
def bounded_exceptional_primes_for_adjoin : Prop := ∀ n : ℕ, PolynomialMethods.Y.determinant_product_equations (PolynomialMethods.Y.WeightedIrreducibilityBounds n) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1) PolynomialMethods.Y.WeightedIrreducibilityBounds fun (c : ℕ) => ∀ (k : H.Equ_100) (X : ℝ) (b : Fin n → ℂ), FiniteDimensional ℚ k → 2 ≤ X → (∀ i, b i ∈ k ∧ tangent_size X (b i)) →
  ∃ (r : ℕ) (_ : NumberField (IntermediateField.adjoin ℚ (Set.range b))), 0 < r ∧ Real.log r ≤ (Module.finrank ℚ k + X) ^ c ∧
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ NumberField.discr (IntermediateField.adjoin ℚ (Set.range b)) → q ∣ r) ∧
    ∀ p (v : Pad_200 p), ¬ p ∣ r → (∀ i, v.ν (b i) ≤ 1) ∧ ((∀ i, v.σ (b i) = b i) →
      ∀ a ∈ IntermediateField.adjoin ℚ (Set.range b), ∀ ε : ℝ, 0 < ε → ∃ q : ℚ, v.ν (a - q) < ε)
def intermediate_field_condition_17 : Prop := ∀ S, PolynomialMethods.ArithmeticPolynomial_4.local_scale_algebra_condition → growth_subalgebra.root_element_product_factorization → automorphic_norm_condition_1 → prime_integrality_condition_2 → ideal_condition → RankedValueSpace.prime_integral_condition → prime_integrality_condition → level_correspondence_transport_by_sigma_pow → prime_power_valuation_comparison → exists_bifiltered_root_lattice_data → even_theta_arithmetic_condition S → even_theta_relation_condition S → intermediate_field_comparison_1 → bounded_exceptional_primes_for_adjoin → even_theta_field_condition_1 S
end finite_scale_index.PadicLieComparison
