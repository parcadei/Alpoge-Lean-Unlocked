import P.EventualLinearChangeHeightCriterion_M46262
import P.FiniteVariableFamily_M16108

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth
open Matrix Complex SiegelGeometry NumberField Filter Topology
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule sym conjugate_point_condition EquivariantFiltrationFamily InvariantPrincipalOpenData matrix_point_compatibility exists_rational_matrix_polynomials)
open SiegelGeometry.scalar_extension_condition_1 (mem_valuation_subring_of_over divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial ProjectiveImageCriterion FilteredValuationUnit IsSaturated_1 finite_place_sum ClosedProjectiveEmbedding)
open SiegelGeometry.weighted_degree_sequence_condition (IntegralLieBracketBasis map_aeval_eq_zero_of_ker_le exists_combined_theta_data weighted_product_bound not_mem_of_residue_relations finite_witness_condition Isr_100 has_normalized_inverse_data Pol_100 complexify_polynomial_1 rename_option_variables bounded_weighted_family_estimate bounded_orbit_condition PolynomialIdentityWitness difference_eq_sum_self_pairings complex_coordinate_bound IsFractionFieldImage exists_residue_specialization Inv_100 GeneratedSublattice eval_valuation_subring_compatibility complex_neighborhood_condition rational_growth_condition valuation_neighborhood_condition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M m : ℕ}

structure ExtendedEvenThetaRelations {F : Type} [CommRing F] (h : ℤ) (ζ : ℤ → F) (u : IntegralLieBracketBasis (g + r) → F) : Prop where
  pure : SiegelGeometry.weighted_degree_sequence_condition.DerivationEmbeddingInvariance h ζ fun a => u (det_rename_update_eq_update_row a)
  even : ∀ a, u (-a) = u a
  eve_101 : ∀ a n, u (a + (2 * h) • det_rename_update_eq_update_row n) = ζ (4 * h ^ 2 * exists_combined_theta_data n + 2 * h * map_aeval_eq_zero_of_ker_le (det_rename_update_eq_update_row n) a) * u a
  low : ∀ a j, u (a + low ℤ g j) = ζ (map_aeval_eq_zero_of_ker_le (low ℤ g j) a) * u a
  riemann_theta_addition : ∀ a b c d y, a + b + c + d + (2 : ℤ) • y = 0 → 2 ^ g * (u a * u b * u c * u d) = ∑ e : power_series_order_ideal g → Fin 2,
    ζ (2 * h * map_aeval_eq_zero_of_ker_le y (det_rename_update_eq_update_row (weighted_product_bound e))) * (u (a + y + h • det_rename_update_eq_update_row (weighted_product_bound e)) * u (b + y + h • det_rename_update_eq_update_row (weighted_product_bound e)) * u (c + y + h • det_rename_update_eq_update_row (weighted_product_bound e)) *
      u (d + y + h • det_rename_update_eq_update_row (weighted_product_bound e)))
  nz : ∀ a, ∃ e, u (a + h • det_rename_update_eq_update_row e) ≠ 0
def valuation_condition_on_number_field : Prop := ∀ g r (h : ℕ), 0 < h → ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ExtendedEvenThetaRelations h (not_mem_of_residue_relations h) fun a => exists_bounded_rational_witness T fun i => (a i : ℚ) / (2 * h)
def lie_coordinate_transform (L : ℕ) (a : upper_half_plane_relation (g + r) ℤ) : Prop := congruent_at_prime 32 (algebraic_descent_of_valuation_tests a) 1 ∧
  congruent_at_prime (32 * L ^ 2) (aᵀ * J (Fin (g + r)) ℤ * a) (J (Fin (g + r)) ℤ) ∧
  ∀ j, a (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1 ∧ ∀ i, (16 : ℤ) ∣ a (spe_100 g r (.inl i)) (.inr (Fin.natAdd g j))
def PairedRepresentationBounds (c₀ : FiniteRelationWitnesses g M) (T : WittCoordinateLift (g + r)) (O : ValuationSubring ℂ) : Prop := (∀ c, F.exists_intermediate_field_with_indep_generators (is_admissible_matrix.co M) (none, c₀) T c ∈ O) ∧
  ∃ U : Finset (is_admissible_complex_matrix g r M), admissible_matrix_set_condition U ∧ ∀ c ∈ U, O.valuation (F.exists_intermediate_field_with_indep_generators (is_admissible_matrix.co M) (none, c₀) T c) = 1
def hypersurface_number_field_valuation_bound : Prop := ∀ g r M (L : ℕ) (c₀ : FiniteRelationWitnesses g M), 64 ∣ M → Odd L → ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∀ (κ : ℂ) (O : ValuationSubring ℂ)
  (a b : upper_half_plane_relation (g + r) ℤ), O.valuation (M * L : ℂ) = 1 → O.valuation κ = 1 → PairedRepresentationBounds c₀ T O → lie_coordinate_transform L a → lie_coordinate_transform L b →
  (∀ x, PolarizedPeriodData L x → O.valuation (lattice_span_locus_mono L c₀ T (a *ᵥ x) - κ * lattice_span_locus_mono L c₀ T (b *ᵥ x)) < 1) → congruent_at_prime L a b ∧
    ((∃ e : ℕ, κ ^ (M * L) ^ e = 1) → ∀ x, PolarizedPeriodData L x → lattice_span_locus_mono L c₀ T (a *ᵥ x) = κ * lattice_span_locus_mono L c₀ T (b *ᵥ x))
def local_valuation_hypothesis_4 : Prop := ∀ g r M, Lw g M → ∀ (σ : ℂ ≃+* ℂ) (c₀ : FiniteRelationWitnesses g M), ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∀ T' ∈ theta_coordinate_value_pow_four_transform g r,
  is_admissible_matrix.co M T (none, c₀) ≠ 0 → σ (galois_equivariant_correspondence_growth.dou_100 M) = galois_equivariant_correspondence_growth.dou_100 M → (∀ c, σ (F.exists_intermediate_field_with_indep_generators (is_admissible_matrix.co M) (none, c₀) T c) = F.exists_intermediate_field_with_indep_generators (is_admissible_matrix.co M) (none, c₀) T' c) →
  ∃ u, ConjugateLiftConditions σ T T' u ∧ ∃ k : ℕ, ∀ L N : ℕ, 0 < N → 32 * L ^ 2 ∣ N → (σ (not_mem_of_residue_relations (2 * L) 1) = not_mem_of_residue_relations (2 * L) 1 → lie_coordinate_transform L (u N)) ∧
    ∀ a, σ (lattice_span_locus_mono L c₀ T a) = galois_equivariant_correspondence_growth.dou_100 M ^ k * lattice_span_locus_mono L c₀ T' (u N *ᵥ a)
def coefficient_transformation_condition : Prop := ∀ g r M, Lw g M → ∀ (c₀ : FiniteRelationWitnesses g M) (γ : GermExpressionBound (g + r)), γ ∈ iterated_ratio_analytic_criterion g r M → congruent_at_prime 4 (algebraic_descent_of_valuation_tests γ.1) 1 → RationalBoxApproximation M γ ∧
  (∀ L, lie_coordinate_transform L γ.1) ∧ ∃ k : ℕ, ∀ T ∈ theta_coordinate_value_pow_four_transform g r, is_admissible_matrix.co M T (none, c₀) ≠ 0 → ∀ L : ℕ, 0 < L →
    (∀ a, lattice_span_locus_mono L c₀ T a = galois_equivariant_correspondence_growth.dou_100 M ^ k * lattice_span_locus_mono L c₀ (arithmeticAction_1 γ.1 T) (γ.1 *ᵥ a)) ∧
    (congruent_at_prime (32 * L ^ 2 * M ^ 2) γ.1 1 → lattice_span_locus_mono L c₀ (arithmeticAction_1 γ.1 T) = lattice_span_locus_mono L c₀ T)
def period_intertwining_of_etale_solution : Prop := ∀ g r M m, Lw g M → ∀ (I : ExtendedLieSubalgebraData g r M m) c₀ a T T' (S : Fin m → ℂ) C X 𝔲 (L : ℕ) (O : ValuationSubring ℂ) σ,
  EtaleSolution I c₀ T T' S → Is I C X S (.inl a) → (∀ i, IsAlgebraic ℚ (S i)) → OrthogonalMatrixSplitting 𝔲 → Odd L → O.valuation (M * L : ℂ) = 1 →
  (∀ i, S i ∈ O) → preserves_tagged_data O σ → (∀ c, σ (S (I.u c)) = S (I.u' c)) →
    intertwining_condition L (period_comparison_family L 𝔲 T T' (.inl a)) (S I.ζ) (S I.z) (lattice_span_locus_mono L c₀ T) (lattice_span_locus_mono L c₀ T') O (.inl a : coordinate_transform_condition g r M)
def arithmetic_valuation_growth : Prop := ∀ g r M, Lw g M → ∀ (c₀ : FiniteRelationWitnesses g M) (T : WittCoordinateLift (g + r)) (k : Equ_100) [NumberField k] y 𝔲 (l n a₁ : ℕ)
  (O : ValuationSubring ℂ) (z π : ℂ), TorusCoordinateRealization M T k y → is_admissible_matrix.co M T (none, c₀) ≠ 0 → OrthogonalMatrixSplitting 𝔲 → l.Prime → M + 2 * (g + r) < l →
  O.valuation (M * l : ℂ) = 1 → π ∈ k → π ≠ 0 → O.valuation π < 1 →
  (∀ x ∈ k, O.valuation x < 1 → O.valuation x ≤ O.valuation π) → O.valuation z = O.valuation π ^ a₁ → ¬ l ∣ a₁ →
  ∃ N, ∃ s : ℤ, IsCoprime s ((l ^ n : ℕ) : ℤ) ∧ growth_ideal (l ^ n) N ∧ DeterminantSemiInvariant (l ^ n) (arithmetic_lie_lift 𝔲 T) N ∧
    ∀ a η D j, idempotent_valuation_condition (l ^ n) z (lattice_span_locus_mono (l ^ n) c₀ T) O a η D j → integral_transform_congruence (l ^ n) N s a D j

section
variable {n : ℕ} {𝕃 : Type} [Field 𝕃] [CharZero 𝕃]
structure PlaneCurveParametrizationData (g r : ℕ) (𝕃 : Type) [Field 𝕃] where
  ζ : ℕ → ℤ → 𝕃
  (U U' : ℕ → IntegralLieBracketBasis (g + r) → 𝕃)
  j : 𝕃 →+* ℂ
  (T T' : WittCoordinateLift (g + r))
def PlaneCurveParametrizationData.witt_lift_compatibility_1 (G : PlaneCurveParametrizationData g r 𝕃) (c₀ : FiniteRelationWitnesses g M) (w : 𝕃) (e L : ℕ) (φ : 𝕃 → ℂ) (T T' : WittCoordinateLift (g + r)) : Prop :=
  (∀ k, φ (G.ζ L k) = not_mem_of_residue_relations (2 * L) k) ∧ ∀ a, PolarizedPeriodData L a →
    φ (w ^ e * G.U L a) = φ w ^ e * lattice_span_locus_mono L c₀ T a ∧ φ (w ^ e * G.U' L a) = φ w ^ e * lattice_span_locus_mono L c₀ T' a
def PlaneCurveParametrizationData.AffineRelationSystem (G : PlaneCurveParametrizationData g r 𝕃) (I : ExtendedLieSubalgebraData g r M m) (c₀ : FiniteRelationWitnesses g M) (ξ : Fin m → 𝕃) : Prop := EtaleSolution I c₀ G.T G.T' (fun i => G.j (ξ i)) ∧
  ∀ L, Odd L → (∀ k, G.j (G.ζ L k) = not_mem_of_residue_relations (2 * L) k) ∧ ∀ a, G.j (G.U L a) = lattice_span_locus_mono L c₀ G.T a ∧ G.j (G.U' L a) = lattice_span_locus_mono L c₀ G.T' a
def PlaneCurveParametrizationData.K (G : PlaneCurveParametrizationData g r 𝕃) (L : ℕ) (T : Fin (n + 1) → 𝕃) (ξ : Fin m → 𝕃) : IntermediateField (matrix_submodule T) 𝕃 :=
  IntermediateField.adjoin (matrix_submodule T) (Set.range ξ ∪ Set.range (G.ζ L) ∪ G.U L '' {a | PolarizedPeriodData L a} ∪ G.U' L '' {a | PolarizedPeriodData L a})
structure IsHypersurfacePresentation (I : ExtendedLieSubalgebraData g r M m) (C : ℕ) (t : coordinate_transform_condition g r M) (S : Fin m → ℂ) (X Z : ℕ) (T : Fin (n + 1) → 𝕃) (ξ : Fin m → 𝕃)
    (ev : divisor_section_space_1 T →+* ℂ) (N : ℕ) : Prop where
  two : 2 ≤ X
  mod : ProjectiveImageCriterion S X Z T ξ ev N
  div : ∃ Q : MvPolynomial (Fin m) ℤ, ClosedProjectiveEmbedding Q X (2 ^ X) ∧ T 0 = ξ I.z * MvPolynomial.aeval ξ Q
  ty : Is I C X ξ t
  ne : S I.z ≠ 0
abbrev TM (g r n m : ℕ) := conjugate_point_condition (configuration_permutation_subgroup g r) (Option (Fin n)) (Fin m)
structure ExtendedAuxiliaryPolynomialBounds (I : ExtendedLieSubalgebraData g r M m) (c₀ : FiniteRelationWitnesses g M) (T : Fin (n + 1) → 𝕃) (ξ : Fin m → 𝕃) (c Y : ℕ) (J : MvPolynomial (Fin (n + 1)) ℤ)
    (S : Set (TM g r n m)) (Γ : Subgroup (GermExpressionBound (configuration_permutation_subgroup g r))) (ρ : Bool → Γ →* GermExpressionBound (g + r)) : Prop where
  nd : ¬ MvPolynomial.X 0 ∣ J
  commuting_span_involution_bound : IterateGrowthBounds c Y (rename_option_variables J) S Γ ρ
  st : ∀ j γ, RationalBoxApproximation M (ρ j γ)
  homogeneous_system_of_integral_extension : ∀ p ∈ S, EtaleSolution I c₀ (affine_row_derivative false p.2.1) (affine_row_derivative true p.2.1) p.2.2 ∧ ∃ φ : divisor_section_space_1 T →+* ℂ,
    p.1 = bounded_weighted_family_estimate (fun i => val φ (T i)) ∧ ∀ i, p.2.2 i = val φ (ξ i)
  sep : ∀ (σ : 𝕃 ≃ₐ[matrix_submodule T] 𝕃) i, σ (ξ i) ≠ ξ i → ∃ b ∈ divisor_section_space_1 T, ∃ k : ℕ, (σ (ξ i) - ξ i) * b = (T 0 * eval_int_mv_polynomial T J) ^ k
def PeriodIsogenyData (G : PlaneCurveParametrizationData g r 𝕃) (c₀ : FiniteRelationWitnesses g M) (e L : ℕ) (T : Fin (n + 1) → 𝕃) (ξ : Fin m → 𝕃) (φ : 𝕃 → ℂ) (p : TM g r n m) : Prop :=
  p.1 = bounded_weighted_family_estimate (fun i => φ (T i)) ∧ (∀ i, p.2.2 i = φ (ξ i)) ∧ G.witt_lift_compatibility_1 c₀ (T 0) e L φ (affine_row_derivative false p.2.1) (affine_row_derivative true p.2.1)
end
def field_valuation_constraint : Prop := ∀ g r M m n, Lw g M → ∃ C c : ℕ, ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : ExtendedLieSubalgebraData g r M m) c₀ t T₁ T₂ S X Z (T : Fin (n + 1) → 𝕃) ξ ev N,
  IsHypersurfacePresentation I C t S X Z T ξ ev N → EtaleSolution I c₀ T₁ T₂ S → X ^ c ≤ Z → ∃ J 𝒮 Γ ρ, ExtendedAuxiliaryPolynomialBounds I c₀ T ξ c (X ^ c) J 𝒮 Γ ρ ∧
    ∃ p ∈ 𝒮, p.1 = bounded_weighted_family_estimate (fun i => val ev (T i)) ∧ affine_row_derivative false p.2.1 = T₁ ∧ affine_row_derivative true p.2.1 = T₂ ∧ p.2.2 = S
def hypersurface_number_field_valuation_condition : Prop := ∀ g r M m n, Lw g M → ∃ c : ℕ, ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : ExtendedLieSubalgebraData g r M m) c₀ C t S X Z (T : Fin (n + 1) → 𝕃) ξ ev N
  (G : PlaneCurveParametrizationData g r 𝕃) (L : ℕ), IsHypersurfacePresentation I C t S X Z T ξ ev N → Odd L → G.AffineRelationSystem I c₀ ξ → (∀ k, G.ζ L k ∈ mem_valuation_subring_of_over T) ∧
  (∀ a, PolarizedPeriodData L a → ∀ e, (t.isLeft ∨ X ^ c ≤ e) → (2 * N) ^ X ^ c * T 0 ^ e * G.U L a ∈ mem_valuation_subring_of_over T ∧
    (2 * N) ^ X ^ c * T 0 ^ e * G.U' L a ∈ mem_valuation_subring_of_over T) ∧ FiniteDimensional (matrix_submodule T) (G.K L T ξ) ∧
  Module.finrank (matrix_submodule T) (G.K L T ξ) ≤ (X + L) ^ c ∧ (∀ l, l ∣ L → G.K l T ξ ≤ G.K L T ξ) ∧
  ∃ (κ : Type) (_ : Fintype κ) (x : κ → 𝕃), Fintype.card κ ≤ (X + L) ^ c ∧
    G.K L T ξ = IntermediateField.adjoin (matrix_submodule T) (Set.range x) ∧ ∀ i, finite_place_sum T (x i) (X ^ c) (2 ^ X ^ c)
def valuation_height_condition_3 : Prop := ∀ g r M m n, Lw g M → ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : ExtendedLieSubalgebraData g r M m) c₀ C t S X Z (T : Fin (n + 1) → 𝕃) ξ ev N c Y J 𝒮 Γ ρ
  (G : PlaneCurveParametrizationData g r 𝕃) (l : ℕ), IsHypersurfacePresentation I C t S X Z T ξ ev N → ExtendedAuxiliaryPolynomialBounds I c₀ T ξ c Y J 𝒮 Γ ρ → Odd l → G.AffineRelationSystem I c₀ ξ →
    FilteredValuationUnit T (G.K l T ξ) (T 0 * MvPolynomial.aeval T J)
def period_isogeny_automorphism_correspondence : Prop := ∀ g r M m n, Lw g M → ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : ExtendedLieSubalgebraData g r M m) c₀ C t S X Z (T : Fin (n + 1) → 𝕃) ξ ev N c Y J 𝒮 Γ ρ,
  IsHypersurfacePresentation I C t S X Z T ξ ev N → ExtendedAuxiliaryPolynomialBounds I c₀ T ξ c Y J 𝒮 Γ ρ → ∀ p₀ ∈ 𝒮, AlgebraicIndependent ℚ p₀.1 → ∃ (G : PlaneCurveParametrizationData g r 𝕃) (e₀ : ℕ),
    G.AffineRelationSystem I c₀ ξ ∧ G.T = affine_row_derivative false p₀.2.1 ∧ G.T' = affine_row_derivative true p₀.2.1 ∧ p₀.1 = bounded_weighted_family_estimate (fun i => G.j (T i)) ∧ ∀ L, Odd L → ∀ e, e₀ ≤ e →
      (∀ p ∈ 𝒮, ∃ φ : divisor_section_space_1 T →+* ℂ, PeriodIsogenyData G c₀ e L T ξ (val φ) p) ∧
      (∀ p ∈ 𝒮, p.1 = p₀.1 → ∃ σ : 𝕃 ≃ₐ[matrix_submodule T] 𝕃, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ PeriodIsogenyData G c₀ e L T ξ (fun a => G.j (σ a)) p) ∧
      ∀ σ : 𝕃 ≃ₐ[matrix_submodule T] 𝕃, (∀ a, IsAlgebraic ℚ a → σ a = a) → ∃ p ∈ 𝒮, PeriodIsogenyData G c₀ e L T ξ (fun a => G.j (σ a)) p
def branch_neighborhood_and_monodromy : Prop := ∀ g r M m n, Lw g M → ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : ExtendedLieSubalgebraData g r M m) c₀ C t S X Z (T : Fin (n + 1) → 𝕃) ξ ev N c (Y : ℕ) J 𝒮 Γ ρ
  s y k β eve_101 R, IsHypersurfacePresentation I C t S X Z T ξ ev N → ExtendedAuxiliaryPolynomialBounds I c₀ T ξ c Y J 𝒮 Γ ρ → ModularBranchData (complexify_polynomial_1 (rename_option_variables J)) 𝒮 Γ ρ Y s y k β eve_101 R → ∀ i,
    (∀ j, complex_neighborhood_condition s y fun u => (β i u).2 j) ∧ ((∃ q, 0 < q ∧ rational_growth_condition (fun u => (β i u).2 I.z) q) →
      ∃ κ, monodromy_comparison_condition ρ (fun u => (β i u).1) κ (R i) t)
def intertwining_or_congruence_iff_branch_condition : Prop := ∀ g r M m n, Lw g M → ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : ExtendedLieSubalgebraData g r M m) c₀ C t S X Z (T : Fin (n + 1) → 𝕃) ξ ev N c (Y : ℕ) J 𝒮
  (Γ : Subgroup (GermExpressionBound (configuration_permutation_subgroup g r))) ρ s y k β eve_101 R i (γ : Γ) κ u₀ O (l n₀ : ℕ) 𝓗, IsHypersurfacePresentation I C t S X Z T ξ ev N →
  ExtendedAuxiliaryPolynomialBounds I c₀ T ξ c Y J 𝒮 Γ ρ → ModularBranchData (complexify_polynomial_1 (rename_option_variables J)) 𝒮 Γ ρ Y s y k β eve_101 R → valuation_neighborhood_condition s y u₀ O → O.valuation ((β i u₀).2 I.z) < 1 →
  monodromy_comparison_condition ρ (fun u => (β i u).1) κ (R i) t → l.Prime → M + Y < l → (∀ a b, con_103 (l ^ n₀) t.isLeft a b → 𝓗 b → 𝓗 a) →
    let q := exists_rational_matrix_polynomials γ.1 (β i u₀)
    (int_102 (l ^ n₀) 𝓗 (q.2 I.ζ) (q.2 I.z) (lattice_span_locus_mono (l ^ n₀) c₀ (affine_row_derivative false q.1)) (lattice_span_locus_mono (l ^ n₀) c₀ (affine_row_derivative true q.1)) O t ↔
      𝓗 (measure_estimate_of_continuous_graph ρ κ (R i) γ t))
def local_field_valuation_condition : Prop := ∀ g r M m n, Lw g M → ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : ExtendedLieSubalgebraData g r M m) c₀ C t T₁ T₂ S X Z (T : Fin (n + 1) → 𝕃) ξ ev N (L e : ℕ)
  (G : PlaneCurveParametrizationData g r 𝕃) 𝓗 (w : ValuationSubring ℂ) (O : ValuationSubring 𝕃), IsHypersurfacePresentation I C t S X Z T ξ ev N → EtaleSolution I c₀ T₁ T₂ S → Odd L →
  G.AffineRelationSystem I c₀ ξ → G.witt_lift_compatibility_1 c₀ (T 0) e L (val ev) T₁ T₂ → (∀ a, PolarizedPeriodData L a → T 0 ^ e * G.U L a ∈ divisor_section_space_1 T ∧ T 0 ^ e * G.U' L a ∈ divisor_section_space_1 T) →
  val ev (T 0) ≠ 0 → w.valuation (M * N : ℂ) = 1 → (∀ i, S i ∈ w) → intertwining_condition L 𝓗 (S I.ζ) (S I.z) (lattice_span_locus_mono L c₀ T₁) (lattice_span_locus_mono L c₀ T₂) w t →
  scalar_extension_condition_1.Over (eval_int_mv_polynomial T) (MvPolynomial.X 0) O → O.valuation (ξ I.z) < 1 → eval_valuation_subring_compatibility T (G.K L T ξ) ev w O →
  (t.isLeft → uni_109 L (ξ I.ζ) (G.U L) (G.U' L) O M) → int_102 L 𝓗 (ξ I.ζ) (ξ I.z) (G.U L) (G.U' L) O t
def valuation_finiteness_condition_2 : Prop := ∀ g r M m n, Lw g M → ∃ C c : ℕ, ∀ X : ℕ, ∃ B : ℕ, ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : ExtendedLieSubalgebraData g r M m) c₀ t T₁ T₂ S Z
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
def number_field_valuation_condition_143 : Prop := uniform_bound_of_dvd_mv_polynomial → field_valuation_constraint → hypersurface_number_field_valuation_condition → valuation_height_condition_3 → period_isogeny_automorphism_correspondence → branch_neighborhood_and_monodromy → intertwining_or_congruence_iff_branch_condition → coefficient_transformation_condition → SiegelGeometry.weighted_degree_sequence_condition.valuation_extension_neighborhood_hypothesis → SiegelGeometry.weighted_degree_sequence_condition.valued_intermediate_field_condition_1 → SiegelGeometry.weighted_degree_sequence_condition.neighborhood_valuation_extension_condition →
  SiegelGeometry.weighted_degree_sequence_condition.group_image_intersection_density_bound → SiegelGeometry.weighted_degree_sequence_condition.density_bound_on_disjoint_union → valuation_finiteness_condition_2
def number_field_local_condition_of_scalar_extension : Prop := scalar_extension_condition_1.valuation_absolute_value_condition → scalar_extension_condition_1.uniform_valuation_power_relation_condition → scalar_extension_condition_1.binary_polynomial_valuation_condition → SiegelGeometry.weighted_degree_sequence_condition.siegel_family_number_field_valuation_condition → valuation_finiteness_condition_2 → hypersurface_number_field_valuation_condition → local_field_valuation_condition → SiegelGeometry.weighted_degree_sequence_condition.tripotent_valuation_extension_condition → SiegelGeometry.weighted_degree_sequence_condition.prime_field_principle → number_field_valuation_condition_5 → FiniteVariableFamily →
  SiegelGeometry.weighted_degree_sequence_condition.valuation_extension_condition_17 → lattice_spanning_or_differential_height
def valuation_extension_property_1 : Prop := RankedValueSpace → lattice_spanning_or_differential_height → period_intertwining_of_etale_solution → local_valuation_hypothesis_4 → differential_height_or_witt_bound → SiegelGeometry.weighted_degree_sequence_condition.polynomial_arithmetic_valuation_condition → FiniteVariableFamily → admissible_weight → analytic_continuation_condition_4 → valuation_level_without_equivariant_orbit
def valuation_bound_property : Prop := lattice_spanning_or_differential_height → arithmetic_valuation_growth → FiniteVariableFamily → vector_submodule_of_matrix → exists_action_period_matrix_bound → height_or_power_bound_dichotomy
end is_admissible_matrix.galois_equivariant_correspondence_growth
