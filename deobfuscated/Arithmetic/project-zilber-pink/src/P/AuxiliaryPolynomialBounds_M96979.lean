import P.AffineRelationSystem_M26483

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.H
open Matrix Complex MvPolynomial finite_scale_index.IsHypersurfacePresentation Filter Topology Metric NumberField
open SiegelGeometry.scalar_extension_condition_1 (mem_valuation_subring_of_over divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial finite_place_sum ClosedProjectiveEmbedding ProjectiveImageCriterion FilteredValuationUnit)
open SiegelGeometry.weighted_degree_sequence_condition (Pol_100 complexify_polynomial_1 difference_eq_sum_self_pairings eval_valuation_subring_compatibility bounded_weighted_family_estimate rename_option_variables preserves_tagged_data complex_neighborhood_condition rational_growth_condition valuation_neighborhood_condition)
open SiegelGeometry.holds_for_admissible_forms (matrix_point_compatibility)
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)
open finite_scale_index.holds_after_finite_extension (TranslatedThresholdFamily conjugate_point_condition EquivariantFiltrationFamily InvariantPrincipalOpenData exists_rational_matrix_polynomials GermExpressionBound)
def local_valuation_condition_5 : Prop := ∀ D : IsHypersurfacePresentation, ∃ c : ℕ, ∀ (β : ℂ → complex_coordinate_condition D.n ℝ) z (R : ℝ), Set.MapsTo β (ball z R) D.X →
  AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) (ball z R) → ∀ t ∈ ball z R, Eqv D ((R / (R - ‖t - z‖)) ^ c) (β z) (β t)
def auxiliary_polynomial_valuation_comparison : Prop := ∀ (D : IsHypersurfacePresentation) (g : TranslatedThresholdFamily) (R : IntegralFieldRealization D g) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (conjugate_point_condition g d e)) Γ j, InvariantPrincipalOpenData h S Γ → IsConnected S →
    ∃ U, holds_after_finite_extension.Mat_100 D ((fun p => R.pt j p.2.1) '' S) ((fun γ => (R.ρ j γ).1) '' Γ) U
def minimal_prime_count_and_generator_bounds : Prop := ∀ D : IsHypersurfacePresentation, ∃ c : ℕ, ∀ U V y N, D.lie_subspace_compatible U y → D.lie_subspace_compatible V y → V ≤ U → (∀ x ∈ U, ∀ x' ∈ V, ad D.L ℚ x *ᵥ x' ∈ V) →
  D.aev_100 V = V → D.subalgebra_compatibility U N → ∃ N' ≤ (N + 2) ^ c, D.subalgebra_compatibility V N'
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {m n : ℕ} (I : PairedCoordinateIndices C m) {L : Type} [Field L] [CharZero L] {g : TranslatedThresholdFamily}
abbrev cross_ratios_in_subfield (g : TranslatedThresholdFamily) (n m : ℕ) := conjugate_point_condition g (Option (Fin n)) (Fin m)
structure AuxiliaryPolynomialBounds (ζ : ℂ) (T : Fin (n + 1) → L) (ξ : Fin m → L) (Y : ℕ) (J : MvPolynomial (Fin (n + 1)) ℤ) (R : IntegralFieldRealization D g)
    (S : Set (cross_ratios_in_subfield g n m)) (Γ : Subgroup (GermExpressionBound g)) : Prop where
  bas : IsTranscendenceBasis ℚ T ∧ ∀ i, ξ i ∈ divisor_section_space_1 T
  nd : ¬ X 0 ∣ J ∧ Pol_100 Y (rename_option_variables J) ∧ J.totalDegree ≤ Y
  local_orbit_comparison : InvariantPrincipalOpenData (complexify_polynomial_1 (rename_option_variables J)) S Γ ∧ IsConnected S ∧ bounded_orbit_condition Y S Γ ∧ ∀ γ ∈ Γ, ∀ j, ConjugatePeriodLattice 4 (R.ρ j γ).1.1 1
  homogeneous_system_of_integral_extension : ∀ p ∈ S, EtaleSolution I ζ (R.pt · p.2.1) p.2.2 ∧ ∃ φ : divisor_section_space_1 T →+* ℂ, p.1 = bounded_weighted_family_estimate (fun i => val φ (T i)) ∧ ∀ i, p.2.2 i = val φ (ξ i)
  sep : ∀ (σ : L ≃ₐ[matrix_submodule T] L) i, σ (ξ i) ≠ ξ i → ∃ b ∈ divisor_section_space_1 T, ∃ k : ℕ, (σ (ξ i) - ξ i) * b = (T 0 * eval_int_mv_polynomial T J) ^ k
def cross_ratio_specialization {ζ m₀ l Y} {Λ : iterated_ratio_closure C ζ m₀ l Y} (G : PlaneCurveParametrizationData Λ L) (T : Fin (n + 1) → L) (ξ : Fin m → L) (R : IntegralFieldRealization D g) (φ : L → ℂ) (p : cross_ratios_in_subfield g n m) :
    Prop := p.1 = bounded_weighted_family_estimate (fun i => φ (T i)) ∧ (∀ i, p.2.2 i = φ (ξ i)) ∧ G.witt_lift_compatibility_1 I φ (R.pt · p.2.1)
def uniform_paired_coordinate_condition (P : ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) (_ : ℂ) (m n : ℕ) (L : Type) [Field L] [CharZero L],
    PairedCoordinateIndices C m → (Fin (n + 1) → L) → (Fin m → L) → ℕ → Prop) : Prop := universal_derivation_condition fun D C ζ => ∀ m n, graded_analytic_condition C → ∃ c : ℕ,
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] I T ξ, P D C ζ m n L I T ξ c
def signed_level_action_growth_bounds : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily), ∃ c : ℝ, ∀ y ∈ D.X, ∀ Y : ℝ, 0 ≤ Y → Real.exp (-Y) ≤ theta_family_height D (C.θ 3) (C.𝒯 3) y →
  ∃ γ ∈ D.norm_kronecker_eq_mul 3, ‖arithmeticAction_1 γ y‖ ≤ c * (1 + Y)
def valuation_extension_condition_9 : Prop := universal_derivation_condition fun D C ζ => ∀ (σ : ℂ ≃+* ℂ) c₀, ∀ x ∈ D.X, ∀ x' ∈ D.X, C.θ 3 x c₀ ≠ 0 → σ ζ = ζ →
  (∀ c, σ (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ x c) = exists_intermediate_field_with_indep_generators (C.θ 3) c₀ x' c) → ∃ u, C.GaloisLevelCompatibility σ x x' u
def matrix_growth_condition_1 : Prop := uniform_paired_coordinate_condition fun D _ ζ _ _ _ _ _ I T ξ c => ∀ x S X Z ev N, ModularDivisibilityData I ζ x S X Z T ξ ev N → X ^ c ≤ Z → ∃ (g : TranslatedThresholdFamily) (R : IntegralFieldRealization D g),
  ∃ J 𝒮 Γ, AuxiliaryPolynomialBounds I ζ T ξ (X ^ c) J R 𝒮 Γ ∧ ∃ p ∈ 𝒮, p.1 = bounded_weighted_family_estimate (fun i => val ev (T i)) ∧ (R.pt · p.2.1) = x ∧ p.2.2 = S
def radius_degree_condition : Prop := uniform_paired_coordinate_condition fun D _ ζ _ _ _ _ _ I T ξ c => ∀ S X Z ev N Y J g (R : IntegralFieldRealization D g) 𝒮 Γ,
  ProjectiveImageCriterion (F := ℂ) S X Z T ξ ev N → 2 ≤ X → X ≤ Y → AuxiliaryPolynomialBounds I ζ T ξ Y J R 𝒮 Γ → conjugate_point_bound R c Y 𝒮
def number_field_valuation_hypothesis_7 : Prop := uniform_paired_coordinate_condition fun _ C ζ _ _ L _ _ I T ξ c => ∀ S X Z ev N m₀ l Y (Λ : iterated_ratio_closure C ζ m₀ l Y) (G : PlaneCurveParametrizationData Λ L),
  ProjectiveImageCriterion (F := ℂ) S X Z T ξ ev N → 2 ≤ X → G.AffineRelationSystem I ξ → (∀ j a, finite_place_sum T (N ^ Y * G.U j a) ((X + Y) ^ c) (2 ^ (X + Y) ^ c)) ∧
    FiniteDimensional (matrix_submodule T) (G.K T ξ) ∧ Module.finrank (matrix_submodule T) (G.K T ξ) ≤ X * Y ^ 2
def valuative_field_condition_2 : Prop := uniform_paired_coordinate_condition fun D C ζ _ _ L _ _ I T ξ _ => ∀ Y J g (R : IntegralFieldRealization D g) 𝒮 Γ m₀ l Y' (Λ : iterated_ratio_closure C ζ m₀ l Y'), AuxiliaryPolynomialBounds I ζ T ξ Y J R 𝒮 Γ →
  ∀ p₀ ∈ 𝒮, AlgebraicIndependent ℚ p₀.1 → ∃ G : PlaneCurveParametrizationData Λ L, G.AffineRelationSystem I ξ ∧ cross_ratio_specialization I G T ξ R G.j p₀ ∧
    (∀ p ∈ 𝒮, ∃ φ : divisor_section_space_1 T →+* ℂ, cross_ratio_specialization I G T ξ R (val φ) p) ∧
    (∀ p ∈ 𝒮, p.1 = p₀.1 → ∃ σ : L ≃ₐ[matrix_submodule T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ cross_ratio_specialization I G T ξ R (fun a => G.j (σ a)) p) ∧
    ∀ σ : L ≃ₐ[matrix_submodule T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) → ∃ p ∈ 𝒮, cross_ratio_specialization I G T ξ R (fun a => G.j (σ a)) p
def subfield_valuation_hypothesis : Prop := uniform_paired_coordinate_condition fun D C ζ _ _ L _ _ I T ξ _ => ∀ x S X Z ev N Y J g (R : IntegralFieldRealization D g) 𝒮 Γ m₀ l Y' (Λ : iterated_ratio_closure C ζ m₀ l Y') (G : PlaneCurveParametrizationData Λ L),
  ModularDivisibilityData I ζ x S X Z T ξ ev N → AuxiliaryPolynomialBounds I ζ T ξ Y J R 𝒮 Γ → 2 ≤ Y' → G.AffineRelationSystem I ξ → FilteredValuationUnit T (G.K T ξ) (T 0 * aeval T J)
def equivariant_family_compatibility (R : IntegralFieldRealization D g) (β : ℂ → EquivariantFiltrationFamily g (Fin m)) (κ : D.norm_kronecker_eq_mul 3) : Prop := ∃ b, C.θ 3 b I.c₀ ≠ 0 ∧
  TwoPointTestFunction D (fun u => R.pt false (β u).1) b ∧ TwoPointTestFunction D (fun u => R.pt true (β u).1) (arithmeticAction_1 κ.1 b)
def paired_orbit_test_and_nontriviality : Prop := uniform_paired_coordinate_condition fun D _ ζ _ _ _ _ _ I T ξ _ => ∀ X (Y : ℕ) J g (R : IntegralFieldRealization D g) 𝒮 Γ r y k β eve_101 M, Is I X ξ →
  AuxiliaryPolynomialBounds I ζ T ξ Y J R 𝒮 Γ → PairedOrbitFiltration R (complexify_polynomial_1 (rename_option_variables J)) 𝒮 Γ Y r y k β eve_101 M → ∀ i, complex_neighborhood_condition r y (fun u => (β i u).2 I.z) ∧
    ((∃ s, 0 < s ∧ rational_growth_condition (fun u => (β i u).2 I.z) s) → (I.t → ∃ κ, equivariant_family_compatibility I R (β i) κ) ∧ (¬ I.t → R.ρ false (M i) ≠ 1))
def intermediate_valuation_hypothesis_4 : Prop := uniform_paired_coordinate_condition fun D C ζ _ _ _ _ _ I T ξ _ => ∀ Y J g (R : IntegralFieldRealization D g) 𝒮 (Γ : Subgroup (GermExpressionBound g)) r y β (e : ℕ) (M γ : Γ) κ u₀ O
  m₀ l Y' (Λ : iterated_ratio_closure C ζ m₀ l Y') v v', AuxiliaryPolynomialBounds I ζ T ξ Y J R 𝒮 Γ → PolynomialIdentityWitness 𝒮 r y β → valuation_neighborhood_condition r y u₀ O → l.Prime →
  (∀ u ∈ matrix_point_compatibility, β (u + e) = exists_rational_matrix_polynomials M.1 (β u)) → IsNilpotent ((R.ρ false M).1.1 - 1) → (I.t → equivariant_family_compatibility I R β κ) →
  let U := fun j => Λ.U I.c₀ (R.pt j (exists_rational_matrix_polynomials γ.1 (β u₀)).1)
  (I.t → ∃ g, Bou_100 Λ U O g) ∧ (int_102 Λ v v' (β u₀).2 U O I.t → lam R l v v' κ M γ I.t)
def number_field_valuation_condition_169 : Prop := intermediate_field_polynomial_condition_15 → matrix_growth_condition_1 → radius_degree_condition → number_field_valuation_hypothesis_7 → valuative_field_condition_2 → subfield_valuation_hypothesis → paired_orbit_test_and_nontriviality → intermediate_valuation_hypothesis_4 → SiegelGeometry.weighted_degree_sequence_condition.valuation_extension_neighborhood_hypothesis → SiegelGeometry.weighted_degree_sequence_condition.valued_intermediate_field_condition_1 → SiegelGeometry.weighted_degree_sequence_condition.neighborhood_valuation_extension_condition → SiegelGeometry.weighted_degree_sequence_condition.group_image_intersection_density_bound →
  SiegelGeometry.weighted_degree_sequence_condition.density_bound_on_disjoint_union → holds_after_finite_extension.differential_extension_condition_2 → CanonicalHeights_1
def number_field_valuation_condition_20 : Prop := SiegelGeometry.scalar_extension_condition_1.valuation_absolute_value_condition → SiegelGeometry.scalar_extension_condition_1.uniform_valuation_power_relation_condition → SiegelGeometry.scalar_extension_condition_1.binary_polynomial_valuation_condition → SiegelGeometry.weighted_degree_sequence_condition.siegel_family_number_field_valuation_condition → SiegelGeometry.weighted_degree_sequence_condition.tripotent_valuation_extension_condition → SiegelGeometry.weighted_degree_sequence_condition.prime_field_principle → SiegelGeometry.weighted_degree_sequence_condition.number_field_valuation_hypothesis_10 → local_number_field_condition_1 → number_field_valuation_hypothesis_7 → CanonicalHeights_1 → polynomial_method_condition
def graded_family_valuation_condition (C : D.LevelIndexedCoordinateFamily) : Prop := ∀ σ y u U N v, C.GaloisLevelCompatibility σ y y u → root_coordinate_condition D U y → D.HomogeneousMetricData U N v → ∀ M, 0 < M → ConjugatePeriodLattice M (u M * v) (v * u M)
def graded_family_valuation_of_even_theta_relations : Prop := F.lie_trace_nondegeneracy → unlikely_intersection_height_bound_3 → polynomial_family_property_1 → ∀ (S : DerivationEmbeddingInvariance) D, graded_family_valuation_condition (S.C D)
open Classical in
def tagged_matrix_uniform_bound : Prop := universal_derivation_condition fun D C ζ => ∀ (m₀ n N e M : ℕ) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (j : K →+* ℂ)
  (Ψ : Finset K) (t : Fin n → K) (b : Option (Fin (C.r 3)) → K) c₀, ∀ p ∈ D.X, graded_family_valuation_condition C → 0 < N → 0 < e → 0 < M → C.θ 3 p c₀ ≠ 0 →
  IsTranscendenceBasis ℚ t → (∀ o, b o ∈ insert 0 Ψ ∧ j (b o) = M * o.elim ζ (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ p)) → ∃ c : ℕ,
  ∀ a m (I : PairedCoordinateIndices C m) (s : K → Fin m) (s' : Fin n → Fin m) x (k : Equ_100) [NumberField k] (y : Fin m → k) U (N₀ P : ℕ) v
    (𝒬 : Finset ℕ) (w : ℕ → ValuationSubring k), weighted_tuple_condition Ψ N e a t → I.c₀ = c₀ → ¬ I.t → EtaleSolution I ζ x (fun i => y i) → c ≤ P → y I.z ≠ 0 →
    root_coordinate_condition D U (x false) → D.HomogeneousMetricData U N₀ v → (∀ f : MvPolynomial ↥(insert 0 Ψ) ℤ, aeval Subtype.val f = 0 → aeval (fun ψ => y (s ψ.1)) f = 0) →
    (∀ o, y (s (b o)) = M * y (o.elim I.ζ (I.u false))) → (∀ i, y (s (t i)) = y I.z ^ a (t i) * y (s' i)) →
    (∀ p ∈ 𝒬, p.Prime ∧ (w p).valuation (p : k) < 1 ∧ (∀ i, y i ∈ w p) ∧
      (∀ ψ ∈ Ψ, a ψ < P ∧ (w p).valuation (y (s ψ)) = (w p).valuation (y I.z) ^ a ψ) ∧ ∃ (π : k) (i : ℕ), 0 < i ∧ i ≤ P ∧
        (w p).valuation π < 1 ∧ (∀ z, (w p).valuation z < 1 → (w p).valuation z ≤ (w p).valuation π) ∧
        (w p).valuation (y I.z) = (w p).valuation π ^ i) → padic_coordinate_condition I ζ m₀ c P x y v 𝒬 w
def valuation_growth_of_extension_conditions : Prop := valuation_extension_condition_9 → valuation_approximation_condition_2 → continuous_measure_condition → local_number_field_condition_1 → valuative_polynomial_condition → arithmetic_valuation_condition_7 → N.valuation_extension_condition_16 → tagged_matrix_uniform_bound
def coordinate_neighborhood (t : Bool) : Prop := universal_derivation_condition fun D C ζ => ∀ m₀, graded_family_valuation_condition C → ∃ m c : ℕ, ∀ y (k : Equ_100) (η : ℝ) U (N P : ℕ) v (𝒬 : Finset ℕ), C.GeneratedFunctionAlgebra k y →
  C.arithmetic_point_condition k y η → root_coordinate_condition D U y → D.HomogeneousMetricData U N v → 2 ≤ P → Module.finrank ℚ k ≤ P →
  (∀ p ∈ 𝒬, p.Prime ∧ ∃ O : ValuationSubring ℂ, O.valuation (p : ℂ) < 1 ∧ (CoprimeTripleSequence C y O ↔ ¬ t) ∧ (t → ∃ σ, preserves_tagged_data O σ ∧ ∃ a ∈ k, σ a ≠ a ∧ GeneralPosition_1 C k y)) →
  ∃ ℱ : Finset (Finset ℕ), ℱ.card ≤ P ^ c ∧ ∑ p ∈ 𝒬 \ ℱ.sup id, Real.log p ≤ η / P + P ^ c ∧ ∀ h_arg_7898 ∈ ℱ,
    ∃ (I : PairedCoordinateIndices C m) (x : _) (k' : Equ_100) (_ : NumberField k') (y' : Fin m → k') (w : _), x false = y ∧ EtaleSolution I ζ x (fun i => y' i) ∧
      y' I.z ≠ 0 ∧ Module.finrank ℚ k' ≤ P ^ c ∧ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y') ≤ P ^ c * (η + 1) ∧
      ∀ P', P ^ c ≤ P' → Is I P' y' ∧ padic_coordinate_condition I ζ m₀ c P' x y' v h_arg_7898 w
def coordinate_neighborhood_of_height_and_valuation : Prop := valuation_extension_condition_9 → continuous_measure_condition → SiegelGeometry.weighted_degree_sequence_condition.polynomial_arithmetic_valuation_condition → SiegelGeometry.weighted_degree_sequence_condition.theta_field_condition → coordinate_neighborhood true
def analytic_system_condition : Prop := subst_hom_valuation_extension → finite_equations_for_tangent_minor_image → finite_enlargement_for_weighted_tuples → tagged_matrix_uniform_bound → SiegelGeometry.weighted_degree_sequence_condition.eventual_linear_change_height_criterion → SiegelGeometry.weighted_degree_sequence_condition.theta_field_condition → coordinate_neighborhood false
def theta_valuation_of_admissible_system : Prop := F.lie_trace_nondegeneracy → SiegelGeometry.weighted_degree_sequence_condition.number_field_valuation_property → polynomial_method_condition → coordinate_neighborhood true → coordinate_neighborhood false → ∀ S : DerivationEmbeddingInvariance, (∀ D, graded_family_valuation_condition (S.C D)) → even_theta_root_of_unity_witnesses S → is_admissible_theta_system S → theta_bounded_subalgebra_condition S
end finite_scale_index.H
