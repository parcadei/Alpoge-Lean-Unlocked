import P.ExistsRingMapsWithNilpotentImages_M58304
import P.IsHypersurfacePresentation_M18356
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth
open Matrix Complex SiegelGeometry NumberField Filter Topology
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule sym conjugate_point_condition EquivariantFiltrationFamily InvariantPrincipalOpenData matrix_point_compatibility exists_rational_matrix_polynomials)
open SiegelGeometry.scalar_extension_condition_1 (mem_valuation_subring_of_over divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial ProjectiveImageCriterion FilteredValuationUnit IsSaturated_1 finite_place_sum ClosedProjectiveEmbedding)
open SiegelGeometry.weighted_degree_sequence_condition (IntegralLieBracketBasis map_aeval_eq_zero_of_ker_le exists_combined_theta_data weighted_product_bound not_mem_of_residue_relations finite_witness_condition Isr_100 has_normalized_inverse_data Pol_100 complexify_polynomial_1 rename_option_variables bounded_weighted_family_estimate bounded_orbit_condition PolynomialIdentityWitness difference_eq_sum_self_pairings complex_coordinate_bound IsFractionFieldImage exists_residue_specialization Inv_100 GeneratedSublattice eval_valuation_subring_compatibility complex_neighborhood_condition rational_growth_condition valuation_neighborhood_condition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M m : ℕ}
open PolynomialMatrix_4 (E ContainsSpecialLinear_1)

def uniform_lift_valuation (j b : ℕ) (g r M : ℕ) (P : WittCoordinateLift (g + r) → WittCoordinateLift (g + r) → ValuationSubring ℂ → Prop) : Prop :=
  ∃ c : ℕ, c ≤ b ∧ ∀ A : ℝ, 2 ≤ A → ∃ B : ℕ, B ≤ E j (b + ⌈A⌉₊) ∧
  ∀ (𝔲 : Sub r) (T T' : WittCoordinateLift (g + r)) (k : Equ_100) [NumberField k] y y', OrthogonalMatrixSplitting 𝔲 →
    TorusCoordinateRealization M T k y → TorusCoordinateRealization M T' k y' →
    (DifferentialHeightData k (fun O => matrix_subspace_map_condition (definable_coordinate_bounds (is_admissible_matrix.co M T)) (definable_coordinate_bounds (is_admissible_matrix.co M T')) O ∧ P T T' O) (ht y / A + A ^ c) ∨ bounded_lift_relation 𝔲 (A ^ c) T T') ∧
    (DifferentialHeightData k (fun O => matrix_subspace_map_condition (definable_coordinate_bounds (is_admissible_matrix.co M T)) (definable_coordinate_bounds (is_admissible_matrix.co M T')) O ∧ P T T' O ∧
      (T' ∉ mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) T) ∨ Gal_100 M 𝔲 T' O)) (ht y / A + A ^ c) ∨ bounded_period_condition 𝔲 B T')
def uniform_level_bound (g r M b : ℕ) : Prop := ∀ m n, ∀ R₀ : ℕ, ContainsSpecialLinear_1 R₀ → b ≤ R₀ → m ≤ R₀ → n ≤ R₀ → ∃ C c : ℕ, C ≤ E 10 R₀ ∧ c ≤ E 10 R₀ ∧
  ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : ExtendedLieSubalgebraData g r M m) c₀ t T₁ T₂ S X Z (T : Fin (n + 1) → 𝕃) ξ ev N,
  IsHypersurfacePresentation I C t S X Z T ξ ev N → EtaleSolution I c₀ T₁ T₂ S → X ^ c ≤ Z → ∃ J 𝒮 Γ ρ, ExtendedAuxiliaryPolynomialBounds I c₀ T ξ c (X ^ c) J 𝒮 Γ ρ ∧
    ∃ p ∈ 𝒮, p.1 = bounded_weighted_family_estimate (fun i => val ev (T i)) ∧ affine_row_derivative false p.2.1 = T₁ ∧ affine_row_derivative true p.2.1 = T₂ ∧ p.2.2 = S
def lattice_spanning_of_ratio_criterion : Prop := ∀ g r M (Y : ℕ), ∀ R₀ : ℕ, ContainsSpecialLinear_1 R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → Y ≤ R₀ → ∃ B : ℕ, B ≤ E 20 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* GermExpressionBound (g + r)) π 𝒯 (𝔲 : Sub r) b
  (κ : GermExpressionBound (g + r)) (N : ℕ) t, PairedSiegelActions ρ π 𝒯 → OrthogonalMatrixSplitting 𝔲 → laurent_series_compatible κ → has_normalized_inverse_data Y κ.1 → b ∈ theta_coordinate_value_pow_four_transform g r →
  (fun j => cond j (arithmeticAction_1 κ.1 b) b) ∈ closure 𝒯 → ∀ a ∈ 𝒯, PolynomialExpressionBound (arithmetic_lie_lift ⊥ (polynomial_sum_bound (a false) (a true))) N →
  finite_index_span_condition (arithmetic_lie_lift ⊥ (polynomial_sum_bound (a false) (a true))).toSubmodule Y → (∀ T ∈ 𝒯, is_admissible_matrix.SmallRangeSequence (arithmetic_lie_lift ⊥ (polynomial_sum_bound (a false) (a true))) (polynomial_sum_bound (T false) (T true))) →
  ∀ s ∈ 𝒯, (∀ γ, SiegelGeometry.RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension (ρ true γ * κ * (ρ false γ)⁻¹).1) (arithmetic_lie_lift 𝔲 (s false)) (arithmetic_lie_lift 𝔲 (s true))) →
    ∀ α : Bool → GermExpressionBound (g + r), (∀ j, laurent_series_compatible (α j)) → (α true)⁻¹ * κ * α false ∈ iterated_ratio_analytic_criterion g r M →
      LatticeSpanningWitness (M := M) 𝔲 N B (arithmeticAction_1 (α false)⁻¹.1 (s false)) (arithmeticAction_1 (α true)⁻¹.1 (s true)) (.inl t)
def exceptional_modulus_for_linear_form_congruences : Prop := ∀ (p : Type) [Fintype p], ∀ R₀ : ℕ, ContainsSpecialLinear_1 R₀ → Fintype.card p ≤ R₀ → ∃ c : ℕ, c ≤ E 3 R₀ ∧
  ∀ (G : Type) [Group G] (y : G → p → ℤ) (A : Set G) (K : ℕ) (B : ℝ),
  Submonoid.closure A = ⊤ → SiegelGeometry.weighted_degree_sequence_condition.group_map_condition y → 2 ≤ B → (∀ k γ, GeneratedSublattice A k γ → ∀ i, |(y γ i : ℝ)| ≤ B ^ (k + 1)) →
  ∃ ScaleDominates : ℕ, 0 < ScaleDominates ∧ (ScaleDominates : ℝ) ≤ B ^ (K + 2) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ ScaleDominates → ∀ φ : (p → ℤ) →+ ℤ, (∀ γ, φ (y γ) = 0) ∨
    ∃ j : ℕ, IsFractionFieldImage K c fun γ => ∃ γ', ∃ s : ℤ, (∀ i, (l : ℤ) ∣ y γ i - s * y γ' i) ∧ (l : ℤ) ^ (j + 1) ∣ φ (y γ')
def valuation_extension_condition_21 : Prop := ∀ g r, ∀ R₀ : ℕ, ContainsSpecialLinear_1 R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ E 20 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* GermExpressionBound (g + r)) π 𝒯 (R : G) (N : ℕ), PairedSiegelActions ρ π 𝒯 →
  ((ρ true R).1 - 1) * ((ρ true R).1 - 1) = 0 → PlaceSpecialization ((ρ true R).1 - 1) → algebraic_descent_of_valuation_tests (ρ true R).1 ≠ 1 →
  ∀ a ∈ 𝒯, PolynomialExpressionBound (arithmetic_lie_lift ⊥ (polynomial_sum_bound (a false) (a true))) N → (∀ T ∈ 𝒯, is_admissible_matrix.SmallRangeSequence (arithmetic_lie_lift ⊥ (polynomial_sum_bound (a false) (a true))) (polynomial_sum_bound (T false) (T true))) →
  ∀ s ∈ 𝒯, (∀ γ, exists_derivation_over_algebraic_extension ((ρ true (γ * R * γ⁻¹)).1 - 1) ∈ (arithmetic_lie_lift (valuation_subspace_2 r) (s true)).normalizer) → witt_coordinate_bound_3 ((N + 2) ^ c) (s true)
def bounded_pair_realization_and_transformed_span : Prop := ∀ (g r c₀ : ℕ) (d : Type) [Fintype d], ∀ R₀ : ℕ, ContainsSpecialLinear_1 R₀ → g ≤ R₀ → r ≤ R₀ → c₀ ≤ R₀ → Fintype.card d ≤ R₀ → ∃ c : ℕ, c ≤ E 40 R₀ ∧
  ∀ (X : ℕ) (e : Type) [Fintype e]
  (h : MvPolynomial (Option d) ℤ) (S : Set (conjugate_point_condition (configuration_permutation_subgroup g r) (Option d) e)) Γ ρ, 2 ≤ X → MvPolynomial.X none ∣ h →
  IterateGrowthBounds c₀ X h S Γ ρ → ∃ s y n β eve_101 T π, ∃ (A : Set Γ) (α : Bool → GermExpressionBound (g + r)), ModularBranchData (complexify_polynomial_1 h) S Γ ρ X s y n β eve_101 T ∧
    PairedSiegelActions ρ π (linear_dependence_of_minpoly_degree_bound S) ∧ Submonoid.closure A = ⊤ ∧ (∀ j, laurent_series_compatible (α j) ∧ ∀ γ ∈ A ∪ Set.range T,
      has_normalized_inverse_data (2 ^ X ^ c) (α j * ρ j γ * (α j)⁻¹).1 ∧ has_normalized_inverse_data (2 ^ X ^ c) (α j * (ρ j γ)⁻¹ * (α j)⁻¹).1) ∧
    (∀ i (κ : GermExpressionBound (g + r)) b, laurent_series_compatible κ → witt_curve_condition (fun u => affine_row_derivative false (β i u).1) b → witt_curve_condition (fun u => affine_row_derivative true (β i u).1) (arithmeticAction_1 κ.1 b) →
      has_normalized_inverse_data (2 ^ X ^ c) (α true * κ * (α false)⁻¹).1) ∧ ∃ a ∈ linear_dependence_of_minpoly_degree_bound S, PolynomialExpressionBound (arithmetic_lie_lift ⊥ (polynomial_sum_bound (a false) (a true))) (X ^ c) ∧
      finite_index_span_condition (arithmetic_lie_lift ⊥ (polynomial_sum_bound (arithmeticAction_1 (α false).1 (a false)) (arithmeticAction_1 (α true).1 (a true)))).toSubmodule (2 ^ X ^ c) ∧
      ∀ P ∈ linear_dependence_of_minpoly_degree_bound S, is_admissible_matrix.SmallRangeSequence (arithmetic_lie_lift ⊥ (polynomial_sum_bound (a false) (a true))) (polynomial_sum_bound (P false) (P true))
def bounded_period_of_witt_coordinate_bound : Prop := ∀ g r, ∀ R₀ : ℕ, ContainsSpecialLinear_1 R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ E 2 R₀ ∧
  ∀ (X : ℝ) (𝔲 : Sub r), OrthogonalMatrixSplitting 𝔲 → ∀ T ∈ theta_coordinate_value_pow_four_transform g r, witt_coordinate_bound_3 X T → bounded_period_condition 𝔲 (⌊(X + 2) ^ c⌋₊) T
def valuation_restriction_condition_29 : Prop := ∀ (g r M c₀ : ℕ) (d : Type) [Fintype d], ∀ R₀ : ℕ, ContainsSpecialLinear_1 R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → c₀ ≤ R₀ → Fintype.card d ≤ R₀ → ∃ c : ℕ, c ≤ E 42 R₀ ∧
  ∀ X : ℕ, 2 ≤ X → ∃ B : ℕ, B ≤ E 21 (E 42 R₀ + X) ∧ ∀ (e : Type) [Fintype e]
  (h : MvPolynomial (Option d) ℤ) (S : Set (conjugate_point_condition (configuration_permutation_subgroup g r) (Option d) e)) Γ ρ, MvPolynomial.X none ∣ h → IterateGrowthBounds c₀ X h S Γ ρ →
  ∃ s y n β eve_101 T, ModularBranchData (complexify_polynomial_1 h) S Γ ρ X s y n β eve_101 T ∧ ∀ (K : ℕ) (κ : Fin n → GermExpressionBound (g + r)) (t : coordinate_transform_condition g r M), ∃ ScaleDominates : ℕ, 0 < ScaleDominates ∧
    (ScaleDominates : ℝ) ≤ Real.exp ((X + K) ^ c) ∧ ∀ p ∈ S, ∀ 𝔲 : Sub r, OrthogonalMatrixSplitting 𝔲 →
      Module.finrank ℚ (arithmetic_lie_lift 𝔲 (affine_row_derivative false p.2.1)) = Module.finrank ℚ (arithmetic_lie_lift 𝔲 (affine_row_derivative true p.2.1)) →
      LatticeSpanningWitness 𝔲 (X ^ c) B (affine_row_derivative false p.2.1) (affine_row_derivative true p.2.1) t ∨ ∀ l : ℕ, l.Prime → ¬ l ∣ ScaleDominates → ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ i,
        monodromy_comparison_condition ρ (fun u => (β i u).1) (κ i) (T i) t → IsFractionFieldImage K c fun γ : Γ => ∃ γ', con_103 l t.isLeft (measure_estimate_of_continuous_graph ρ (κ i) (T i) γ t)
          (measure_estimate_of_continuous_graph ρ (κ i) (T i) γ' t) ∧ period_comparison_family (l ^ n₀) 𝔲 (affine_row_derivative false p.2.1) (affine_row_derivative true p.2.1) t (measure_estimate_of_continuous_graph ρ (κ i) (T i) γ' t)
def bounded_generators_of_intermediate_field : Prop := ∀ g r M m n, Lw g M → ∀ R₀ : ℕ, ContainsSpecialLinear_1 R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → m ≤ R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ E 3 R₀ ∧
  ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : ExtendedLieSubalgebraData g r M m) c₀ C t S X Z (T : Fin (n + 1) → 𝕃) ξ ev N
  (G : PlaneCurveParametrizationData g r 𝕃) (L : ℕ), IsHypersurfacePresentation I C t S X Z T ξ ev N → Odd L → G.AffineRelationSystem I c₀ ξ → (∀ k, G.ζ L k ∈ mem_valuation_subring_of_over T) ∧
  (∀ a, PolarizedPeriodData L a → ∀ e, (t.isLeft ∨ X ^ c ≤ e) → (2 * N) ^ X ^ c * T 0 ^ e * G.U L a ∈ mem_valuation_subring_of_over T ∧
    (2 * N) ^ X ^ c * T 0 ^ e * G.U' L a ∈ mem_valuation_subring_of_over T) ∧ FiniteDimensional (matrix_submodule T) (G.K L T ξ) ∧
  Module.finrank (matrix_submodule T) (G.K L T ξ) ≤ (X + L) ^ c ∧ (∀ l, l ∣ L → G.K l T ξ ≤ G.K L T ξ) ∧
  ∃ (κ : Type) (_ : Fintype κ) (x : κ → 𝕃), Fintype.card κ ≤ (X + L) ^ c ∧
    G.K L T ξ = IntermediateField.adjoin (matrix_submodule T) (Set.range x) ∧ ∀ i, finite_place_sum T (x i) (X ^ c) (2 ^ X ^ c)
def uniform_place_condition : Prop := ∀ g r M m n, Lw g M → ∀ R₀ : ℕ, ContainsSpecialLinear_1 R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → m ≤ R₀ → n ≤ R₀ → uniform_level_bound g r M R₀ →
  ∃ C c : ℕ, C ≤ E 10 R₀ ∧ c ≤ E 54 R₀ ∧ ∀ X : ℕ, ∃ B : ℕ, B ≤ E 22 (E 54 R₀ + X) ∧
  ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : ExtendedLieSubalgebraData g r M m) c₀ t T₁ T₂ S Z
  (T : Fin (n + 1) → 𝕃) ξ ev N 𝔲 (K : ℕ), IsHypersurfacePresentation I C t S X Z T ξ ev N → EtaleSolution I c₀ T₁ T₂ S → X ^ c ≤ Z → OrthogonalMatrixSplitting 𝔲 →
  Module.finrank ℚ (arithmetic_lie_lift 𝔲 T₁) = Module.finrank ℚ (arithmetic_lie_lift 𝔲 T₂) → LatticeSpanningWitness 𝔲 (X ^ c) B T₁ T₂ t ∨
  ∃ (J : MvPolynomial (Fin (n + 1)) ℤ) (ScaleDominates : ℕ), ¬ MvPolynomial.X 0 ∣ J ∧ J.totalDegree ≤ X ^ c ∧ 0 < ScaleDominates ∧
    ScaleDominates ≤ 2 ^ (X + K) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ ScaleDominates → X ^ c < l → ∃ (n₀ e : ℕ) (G : PlaneCurveParametrizationData g r 𝕃) (eval_sum_eq_zero_map : divisor_section_space_1 T →+* ℂ)
      (O : ValuationSubring 𝕃) (𝓑 : Finset (G.K l T ξ →ₐ[matrix_submodule T] 𝕃)), 0 < n₀ ∧ IsHypersurfacePresentation I C t S X Z T ξ eval_sum_eq_zero_map N ∧ G.AffineRelationSystem I c₀ ξ ∧
      G.witt_lift_compatibility_1 c₀ (T 0) e (l ^ n₀) (val eval_sum_eq_zero_map) T₁ T₂ ∧
      (∀ a, PolarizedPeriodData (l ^ n₀) a → T 0 ^ e * G.U (l ^ n₀) a ∈ divisor_section_space_1 T ∧ T 0 ^ e * G.U' (l ^ n₀) a ∈ divisor_section_space_1 T) ∧
      FilteredValuationUnit T (G.K l T ξ) (T 0 * MvPolynomial.aeval T J) ∧ scalar_extension_condition_1.Over (eval_int_mv_polynomial T) (MvPolynomial.X 0) O ∧
      𝓑.card * K ≤ X ^ c * Module.finrank (matrix_submodule T) (G.K l T ξ) ∧ IsSaturated_1 O 𝓑 ∧ ∀ σ : 𝕃 ≃ₐ[matrix_submodule T] 𝕃, O.valuation (σ (ξ I.z)) < 1 →
        (t.isLeft → uni_109 (l ^ n₀) (ξ I.ζ) (G.U (l ^ n₀)) (G.U' (l ^ n₀)) (SiegelGeometry.weighted_degree_sequence_condition.exi_101 O σ) M) ∧
        (int_102 (l ^ n₀) (period_comparison_family (l ^ n₀) 𝔲 T₁ T₂ t) (ξ I.ζ) (ξ I.z) (G.U (l ^ n₀)) (G.U' (l ^ n₀)) (SiegelGeometry.weighted_degree_sequence_condition.exi_101 O σ) t → exists_residue_specialization (G.K l T ξ) σ ∈ 𝓑)
def local_valuation_comparison : Prop := ∀ g r M m, Lw g M → ∀ R₀ : ℕ, ContainsSpecialLinear_1 R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → m ≤ R₀ → uniform_level_bound g r M R₀ →
  ∃ C c : ℕ, C ≤ E 11 R₀ ∧ c ≤ E 66 R₀ ∧ ∀ P : ℕ, 2 ≤ P → ∃ B : ℕ, B ≤ E 25 (E 66 R₀ + P) ∧
  ∀ (I : ExtendedLieSubalgebraData g r M m) (c₀ : FiniteRelationWitnesses g M) t
  (T T' : WittCoordinateLift (g + r)) (𝔲 : Sub r) (k : Equ_100) [NumberField k] (y : Fin m → k), EtaleSolution I c₀ T T' (fun i => y i) → Is I C P y t →
  y I.z ≠ 0 → OrthogonalMatrixSplitting 𝔲 → Module.finrank ℚ (arithmetic_lie_lift 𝔲 T) = Module.finrank ℚ (arithmetic_lie_lift 𝔲 T') → LatticeSpanningWitness 𝔲 (P ^ c) B T T' t ∨
    DifferentialHeightData k (fun O => (∀ i, (y i : ℂ) ∈ O) ∧ O.valuation (y I.z : ℂ) < 1 ∧ ∀ O' : ValuationSubring ℂ,
      O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ) → ∀ l n : ℕ, l.Prime → P + M + 2 * (g + r) < l → 0 < n →
        O'.valuation (l : ℂ) = 1 → intertwining_condition (l ^ n) (period_comparison_family (l ^ n) 𝔲 T T' t) (y I.ζ : ℂ) (y I.z : ℂ) (lattice_span_locus_mono (l ^ n) c₀ T)
          (lattice_span_locus_mono (l ^ n) c₀ T') O' t) (ht y / P + P ^ c)
def height_alternative_or_witt_coordinate_bound : Prop := ∀ g M, Lw g M → ∀ r, ∀ R₀ : ℕ, ContainsSpecialLinear_1 R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → uniform_level_bound g r M R₀ → ∃ c : ℕ, c ≤ E 70 R₀ ∧
  ∀ A : ℝ, 2 ≤ A → ∀ (T : WittCoordinateLift (g + r)) (k : Equ_100) [NumberField k] y,
  TorusCoordinateRealization M T k y → DifferentialHeightData k (fun O => ¬ witt_lift_valuation_level_condition M T O) (ht y / A + A ^ c) ∨ witt_coordinate_bound_3 (A ^ c) T
def uniform_lift_of_level_without_equivariance : Prop := ∀ g M, Lw g M → ∀ r, ∀ R₀ : ℕ, ContainsSpecialLinear_1 R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → uniform_level_bound g r M R₀ →
  uniform_lift_valuation 27 (E 70 R₀) g r M fun _ T' O => witt_lift_valuation_level_condition M T' O ∧ ¬ Gal_100 M ⊥ T' O
end is_admissible_matrix.galois_equivariant_correspondence_growth
