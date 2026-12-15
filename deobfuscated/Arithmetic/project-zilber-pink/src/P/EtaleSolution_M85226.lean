import P.ValuationNeighborhoodCondition_M17130
import P.NormalizedWeightCoordinates_M20087
import P.PolynomialAtlasHypotheses_M88753

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth
open Matrix Complex SiegelGeometry NumberField Filter Topology
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule sym conjugate_point_condition EquivariantFiltrationFamily InvariantPrincipalOpenData matrix_point_compatibility exists_rational_matrix_polynomials)
open SiegelGeometry.scalar_extension_condition_1 (mem_valuation_subring_of_over divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial ProjectiveImageCriterion FilteredValuationUnit IsSaturated_1)
open SiegelGeometry.weighted_degree_sequence_condition (IntegralLieBracketBasis map_aeval_eq_zero_of_ker_le not_mem_of_residue_relations finite_witness_condition Isr_100 has_normalized_inverse_data Pol_100 complexify_polynomial_1 rename_option_variables bounded_weighted_family_estimate bounded_orbit_condition PolynomialIdentityWitness difference_eq_sum_self_pairings complex_coordinate_bound IsFractionFieldImage exists_residue_specialization exi_101 Inv_100)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M m : ℕ}

def valuation_subspace_2 (r : ℕ) : Sub r := Submodule.span ℚ {S | S.IsSymm}
def arithmetic_lie_lift (𝔲 : Sub r) (T : WittCoordinateLift (g + r)) : Lie (g + r) := (witt_lie_lift 𝔲 T).normalizer ⊓ LieSubalgebra.lieSpan ℚ _ {A | rational_block_condition A}
def level_condition_1 (g M : ℕ) : Prop := ∀ r, ∃ c : ℕ, ∀ (T : WittCoordinateLift (g + r)) (k : Equ_100) [NumberField k] y, TorusCoordinateRealization M T k y →
  ∃ N : ℕ, PolynomialExpressionBound (arithmetic_lie_lift ⊥ T) N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + ht y + 2) ^ c
def uniform_height_bound_condition_2 : Prop := ∀ g, ThresholdIndexedPath (level_condition_1 g)
def Lw (g M : ℕ) : Prop := 64 ∣ M ∧ (∀ G, G = g ∨ G = g + g → ∃ c 𝒯, Num_100 G M c 𝒯 ∧ ∀ U, U ∈ 𝒯 ↔ finite_witness_condition U) ∧ level_condition_1 (g + g) M
def PairedAnticommutationRelations {G : ℕ} (L : ℕ) (𝔥 h_arg_9587 : Lie G) (u : upper_half_plane_relation G ℤ) : Prop :=
  ∀ A, exists_derivation_over_algebraic_extension A ∈ 𝔥 → ∃ B, exists_derivation_over_algebraic_extension B ∈ h_arg_9587 ∧ congruent_at_prime L (u * A) (B * u)
def DeterminantSemiInvariant {G : ℕ} (L : ℕ) (𝔥 : Lie G) (N : upper_half_plane_relation G ℤ) : Prop := ∀ A, exists_derivation_over_algebraic_extension A ∈ 𝔥 → ∃ B, exists_derivation_over_algebraic_extension B ∈ 𝔥 ∧ congruent_at_prime L (N * A - A * N) B
def differential_height_or_witt_bound : Prop := ∀ g r σ (T T' : WittCoordinateLift (g + r)) u (𝔲 : Sub r), ConjugateLiftConditions σ T T' u → OrthogonalMatrixSplitting 𝔲 →
  Module.finrank ℚ (arithmetic_lie_lift 𝔲 T) = Module.finrank ℚ (arithmetic_lie_lift 𝔲 T') ∧ ∀ L, 0 < L → PairedAnticommutationRelations L (arithmetic_lie_lift 𝔲 T) (arithmetic_lie_lift 𝔲 T') (u L)
def CutOutInWeight_1 (N : ℕ) (T : WittCoordinateLift (g + r)) : Prop := ∃ (e : upper_half_plane_relation g ℤ) (𝔨 : Lie g) (B : Submodule ℚ (is_admissible_matrix.is_projective_tensor_power g r ℚ)) (v₀ : is_admissible_matrix.is_projective_tensor_power g r ℤ),
  0 < N ∧ e * e = N • e ∧ eᵀ * J (Fin g) ℤ = J (Fin g) ℤ * e ∧ has_normalized_inverse_data (N ^ 2) e ∧ has_normalized_inverse_data (N ^ 2) v₀ ∧ upper_half_plane_condition_1 𝔨 ∧
  finite_index_span_condition 𝔨.toSubmodule N ∧ finite_index_span_condition B N ∧ (∀ A ∈ 𝔨, exists_derivation_over_algebraic_extension e * A = N • A ∧ ∀ b ∈ B, A * b ∈ B) ∧
  (∀ b ∈ B, exists_derivation_over_algebraic_extension e * b = N • b ∧ bounded_aeval_of_common_denominator 0 0 b 0 ∈ witt_lie_lift (valuation_subspace_2 r) T) ∧ toR (exists_derivation_over_algebraic_extension e) * complex_of_rooted_direction_system (local_component_lifting T) ∈ derivation_residue_set 𝔨 ∧
  toR (exists_derivation_over_algebraic_extension e) * elliptic_quotient_parameter T - v₀.map Int.cast ∈ extend_matrix_subspace ℝ B ∧ SiegelGeometry.analytic_sequence_of_auxiliary_hypotheses 𝔨 (local_component_lifting T) ⊆ SiegelGeometry.analytic_sequence_of_auxiliary_hypotheses (SiegelGeometry.subobject_of_weighted_submodule (local_component_lifting T)) (local_component_lifting T) ∧
  ∃ τ' ∈ SiegelGeometry.analytic_sequence_of_auxiliary_hypotheses 𝔨 (local_component_lifting T), τ' ≠ local_component_lifting T
def witt_coordinate_bound_3 (X : ℝ) (T : WittCoordinateLift (g + r)) : Prop := ∃ (γ : GermExpressionBound (g + r)) (N : ℕ), laurent_series_compatible γ ∧ (N : ℝ) ≤ X ∧ CutOutInWeight_1 N (arithmeticAction_1 γ.1 T)
def height_or_power_bound_dichotomy : Prop := ∀ g M, Lw g M → ∀ r, ∃ c : ℕ, ∀ A : ℝ, 2 ≤ A → ∀ (T : WittCoordinateLift (g + r)) (k : Equ_100) [NumberField k] y,
  TorusCoordinateRealization M T k y → DifferentialHeightData k (fun O => ¬ witt_lift_valuation_level_condition M T O) (ht y / A + A ^ c) ∨ witt_coordinate_bound_3 (A ^ c) T

def lattice_span_locus_mono (L : ℕ) (c₀ : FiniteRelationWitnesses g M) (T : WittCoordinateLift (g + r)) (y : IntegralLieBracketBasis (g + r)) : ℂ :=
  exists_bounded_rational_witness T (fun i => (y i : ℚ) / (4 * L)) / is_admissible_matrix.co M T (none, c₀)
def BranchedFiberData (L : ℕ) (y : IntegralLieBracketBasis (g + r)) : Prop := ∃ (o : analytic_index_space r) (μ : ℤ), |μ| ≤ L ∧ ∀ j, (y (.inr (Fin.natAdd g j)) : ℚ) = μ * exi_110 o j
def PolarizedPeriodData (L : ℕ) (y : IntegralLieBracketBasis (g + r)) : Prop := ∃ a, BranchedFiberData L a ∧ ∀ j, y (.inr (Fin.natAdd g j)) = 4 * a (.inr (Fin.natAdd g j))
def det_rename_update_eq_update_row (η : IntegralLieBracketBasis g) : IntegralLieBracketBasis (g + r) := Sum.elim η 0 ∘ (spe_100 g r).symm
structure ExtendedLieSubalgebraData (g r M m : ℕ) where
  (z ζ χ χ' : Fin m)
  (u u' ρ ρ' : is_admissible_complex_matrix g r M → Fin m)
abbrev coordinate_transform_condition (g r M : ℕ) := (Finset (is_admissible_complex_matrix g r M) × is_admissible_complex_matrix g r M) ⊕ (Finset (is_admissible_complex_matrix g r M) × (is_admissible_complex_matrix g r M → ℕ) × FiniteRelationWitnesses g M)
def admissible_matrix_set_condition (U : Finset (is_admissible_complex_matrix g r M)) : Prop := (∃ U₀, finite_witness_condition U₀ ∧ ∀ c ∈ U₀, (none, c) ∈ U) ∧ ∀ o, ∃ c, (o, c) ∈ U
def Is {F : Type} [CommRing F] (I : ExtendedLieSubalgebraData g r M m) (C X : ℕ) (ξ : Fin m → F) : coordinate_transform_condition g r M → Prop
  | .inl (U, c₁) => admissible_matrix_set_condition U ∧ ξ I.χ * ∏ c ∈ U, ξ (I.u c) = 1 ∧ ξ I.χ' * ∏ c ∈ U, ξ (I.u' c) = 1 ∧
      ξ I.z = ξ (I.u c₁) - ξ (I.u' c₁) ∧ ∀ c, ξ (I.u c) - ξ (I.u' c) = ξ I.z * ξ (I.ρ c)
  | .inr (Z, a, c₁) => (none, c₁) ∉ Z ∧ 0 < a (none, c₁) ∧ (∀ c, a c ≤ X) ∧ ξ I.z = ξ (I.u (none, c₁)) ∧
      (∀ c, ξ (I.u' c) = ξ (I.u c)) ∧ (∀ c ∈ Z, ξ (I.u c) = 0) ∧
      (∀ c ∉ Z, ξ (I.u c) ^ a (none, c₁) = ξ I.z ^ a c * ξ (I.ρ c) ∧ ξ (I.ρ c) * ξ (I.ρ' c) = 1) ∧
      (∃ U, admissible_matrix_set_condition U ∧ Disjoint U Z) ∧ (∃ b : IntegralLieBracketBasis g, ∀ c, SiegelGeometry.weighted_degree_sequence_condition.PolynomialListBounds b c → (none, c) ∈ Z ∨ 0 < a (none, c)) ∧
      ∃ N₀ : ℕ, ∀ c ∉ Z, C * |(a c : ℚ) - N₀ * a (none, c₁) * (exi_110 c.1 ⬝ᵥ exi_110 c.1)| ≤ N₀
def EtaleSolution (I : ExtendedLieSubalgebraData g r M m) (c₀ : FiniteRelationWitnesses g M) (T T' : WittCoordinateLift (g + r)) (ξ : Fin m → ℂ) : Prop :=
  T ∈ theta_coordinate_value_pow_four_transform g r ∧ T' ∈ theta_coordinate_value_pow_four_transform g r ∧ is_admissible_matrix.co M T (none, c₀) ≠ 0 ∧ is_admissible_matrix.co M T' (none, c₀) ≠ 0 ∧ ξ I.ζ = galois_equivariant_correspondence_growth.dou_100 M ∧
    ∀ c, ξ (I.u c) = F.exists_intermediate_field_with_indep_generators (is_admissible_matrix.co M) (none, c₀) T c ∧ ξ (I.u' c) = F.exists_intermediate_field_with_indep_generators (is_admissible_matrix.co M) (none, c₀) T' c
section
variable {F : Type} [Field F] (L : ℕ) (𝓗 : upper_half_plane_relation (g + r) ℤ → Prop) (ω z : F) (U U' : IntegralLieBracketBasis (g + r) → F) (O : ValuationSubring F)
def Bou_100 (a : upper_half_plane_relation (g + r) ℤ) : Prop := ∃ k : ℕ, ∀ x, PolarizedPeriodData L x → O.valuation (U x - ω ^ k * U' (a *ᵥ x)) < 1
def RationalBoxApproximation (M : ℕ) (γ : GermExpressionBound (g + r)) : Prop := γ ∈ iterated_ratio_analytic_criterion g r M ∧ congruent_at_prime 32 (algebraic_descent_of_valuation_tests γ.1) 1
def uni_109 (M : ℕ) : Prop := ∃ γ, RationalBoxApproximation M γ ∧ Bou_100 L ω U U' O γ.1
def growth_ideal (N : upper_half_plane_relation (g + r) ℤ) : Prop :=
  Isr_100 L (Nᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * N) ∧ ∀ j i, (L : ℤ) ∣ (N *ᵥ low ℤ g j) i
def idempotent_valuation_condition (a : IntegralLieBracketBasis (g + r)) (η : IntegralLieBracketBasis g) (D : ℕ) (k : ℤ) : Prop :=
  0 < D ∧ O.valuation (U ((4 : ℤ) • a + (2 * L : ℤ) • det_rename_update_eq_update_row η)) ^ D = O.valuation z ^ k
def integral_transform_congruence (N : upper_half_plane_relation (g + r) ℤ) (s : ℤ) (a : IntegralLieBracketBasis (g + r)) (D : ℕ) (k : ℤ) : Prop :=
  ∃ b t : ℤ, IsCoprime t L ∧ t * (s * L ^ 2 * k - D * map_aeval_eq_zero_of_ker_le (N *ᵥ a) a) = D * L * b
def int_102 : coordinate_transform_condition g r M → Prop
  | .inl _ => ∃ γ, RationalBoxApproximation M γ ∧ Bou_100 L ω U U' O γ.1 ∧ 𝓗 γ.1
  | .inr _ => ∃ N, ∃ s : ℤ, IsCoprime s L ∧ growth_ideal L N ∧ 𝓗 N ∧ ∀ a, BranchedFiberData L a → ∃ η D k, idempotent_valuation_condition L z U' O a η D k ∧ integral_transform_congruence L N s a D k
def intertwining_condition : coordinate_transform_condition g r M → Prop
  | .inl _ => ∀ γ, RationalBoxApproximation M γ → Bou_100 L ω U U' O γ.1 → 𝓗 γ.1
  | .inr _ => ∃ N, ∃ s : ℤ, IsCoprime s L ∧ growth_ideal L N ∧ 𝓗 N ∧ ∀ a η D k, BranchedFiberData L a → idempotent_valuation_condition L z U' O a η D k → integral_transform_congruence L N s a D k
end
def period_comparison_family (L : ℕ) (𝔲 : Sub r) (T T' : WittCoordinateLift (g + r)) : coordinate_transform_condition g r M → upper_half_plane_relation (g + r) ℤ → Prop
  | .inl _ => PairedAnticommutationRelations L (arithmetic_lie_lift 𝔲 T) (arithmetic_lie_lift 𝔲 T')
  | .inr _ => DeterminantSemiInvariant L (arithmetic_lie_lift (valuation_subspace_2 r) T')
def LatticeSpanningWitness (𝔲 : Sub r) (Y : ℝ) (B : ℕ) (T T' : WittCoordinateLift (g + r)) : coordinate_transform_condition g r M → Prop
  | .inl _ => bounded_lift_relation 𝔲 Y T T' ∧ ∃ 𝔫, is_admissible_matrix.lie_subspace_compatible 𝔫 T' ∧ (∀ A ∈ 𝔫, ∀ j, A *ᵥ low ℚ g j = 0) ∧ PolynomialExpressionBound 𝔫 B ∧
      is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔫 T' ⊆ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (witt_lie_lift 𝔲 T') T' ∧ T ∈ mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔫 T')
  | .inr _ => witt_coordinate_bound_3 Y T'
def lattice_spanning_or_differential_height : Prop := ∀ g r M m, Lw g M → ∃ C c : ℕ, ∀ P : ℕ, 2 ≤ P → ∃ B : ℕ, ∀ (I : ExtendedLieSubalgebraData g r M m) (c₀ : FiniteRelationWitnesses g M) t
  (T T' : WittCoordinateLift (g + r)) (𝔲 : Sub r) (k : Equ_100) [NumberField k] (y : Fin m → k), EtaleSolution I c₀ T T' (fun i => y i) → Is I C P y t →
  y I.z ≠ 0 → OrthogonalMatrixSplitting 𝔲 → Module.finrank ℚ (arithmetic_lie_lift 𝔲 T) = Module.finrank ℚ (arithmetic_lie_lift 𝔲 T') → LatticeSpanningWitness 𝔲 (P ^ c) B T T' t ∨
    DifferentialHeightData k (fun O => (∀ i, (y i : ℂ) ∈ O) ∧ O.valuation (y I.z : ℂ) < 1 ∧ ∀ O' : ValuationSubring ℂ,
      O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ) → ∀ l n : ℕ, l.Prime → P + M + 2 * (g + r) < l → 0 < n →
        O'.valuation (l : ℂ) = 1 → intertwining_condition (l ^ n) (period_comparison_family (l ^ n) 𝔲 T T' t) (y I.ζ : ℂ) (y I.z : ℂ) (lattice_span_locus_mono (l ^ n) c₀ T)
          (lattice_span_locus_mono (l ^ n) c₀ T') O' t) (ht y / P + P ^ c)

abbrev configuration_permutation_subgroup (g r : ℕ) := (g + g) + (r + r)
def reindex_sigma_of_admissible (j : Bool) (i : Fin (g + r)) : Fin (configuration_permutation_subgroup g r) := cone_add_add_swap g r g r (cond j (.inr i) (.inl i))
def affine_row_derivative (j : Bool) (v : invariant_forms_submodule (configuration_permutation_subgroup g r)) : WittCoordinateLift (g + r) := (sym v).submatrix (reindex_sigma_of_admissible j) (reindex_sigma_of_admissible j)
structure IterateGrowthBounds {d e : Type} [Fintype d] [Fintype e] (c₀ : ℕ) (X : ℝ) (h : MvPolynomial d ℤ) (S : Set (conjugate_point_condition (configuration_permutation_subgroup g r) d e))
    (Γ : Subgroup (GermExpressionBound (configuration_permutation_subgroup g r))) (ρ : Bool → Γ →* GermExpressionBound (g + r)) : Prop where
  size : Pol_100 X h
  local_orbit_comparison : InvariantPrincipalOpenData (complexify_polynomial_1 h) S Γ
  conn : IsConnected S
  eval_sum_elim_eq_algebra_map_mul : ∀ p ∈ S, sym p.2.1 ∈ theta_coordinate_value_pow_four_transform (g + g) (r + r) ∧ sym p.2.1 = polynomial_sum_bound (affine_row_derivative false p.2.1) (affine_row_derivative true p.2.1)
  grp : ∀ γ : Γ, γ.1.1 = sum_root_multiplicity_eq_degree (ρ false γ).1 (ρ true γ).1 ∧ congruent_at_prime 4 γ.1.1 1 ∧ ∀ j, laurent_series_compatible (ρ j γ)
  finite_set_condition_6 : bounded_orbit_condition X S Γ
  low : ∀ p ∈ S, ∀ R : ℝ, 1 ≤ R → ‖p.1‖ ≤ Real.exp R → ∀ j,
    ((is_semisimple_ad_of_commuting (affine_row_derivative j p.2.1)).map im + (X * R) • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef
  two : ∃ C : ℝ, ∀ p ∈ S, ∀ R : ℝ, 1 ≤ R → ‖p.1‖ ≤ Real.exp R → Real.exp (-R) ≤ ‖MvPolynomial.eval p.1 (complexify_polynomial_1 h)‖ →
    ∀ j i i', |(is_semisimple_ad_of_commuting (affine_row_derivative j p.2.1) i i').im| ≤ C * R
  exists_uniform_integral_span_bound : ∀ Z : ℝ, 0 ≤ Z → ∀ p ∈ S, complex_coordinate_bound Z p.1 → (∃ N : ℕ, PolynomialExpressionBound (arithmetic_lie_lift ⊥ (sym p.2.1 : WittCoordinateLift (configuration_permutation_subgroup g r))) N ∧ (N : ℝ) ≤ (X + Z) ^ c₀) ∧
    ∀ j, ∃ α : GermExpressionBound (g + r), laurent_series_compatible α ∧ has_normalized_inverse_data (Real.exp ((X + Z) ^ c₀)) (transfer_invariant_valuation_predicate (arithmeticAction_1 α.1 (affine_row_derivative j p.2.1)))
def witt_curve_condition (β : ℂ → WittCoordinateLift (g + r)) (b : WittCoordinateLift (g + r)) : Prop := b ∈ theta_coordinate_value_pow_four_transform g r ∧ Tendsto (fun y : ℝ => β (y * I)) atTop (𝓝 b)
def period_curve_condition (β : ℂ → WittCoordinateLift (g + r)) : Prop :=
  ∃ B : ℝ, ∃ᶠ y : ℝ in atTop, ∃ γ : GermExpressionBound (g + r), laurent_series_compatible γ ∧ has_normalized_inverse_data B (transfer_invariant_valuation_predicate (arithmeticAction_1 γ.1 (β (y * I))))
structure ModularBranchData {d e : Type} [Fintype e] (h : MvPolynomial (Option d) ℂ) (S : Set (conjugate_point_condition (configuration_permutation_subgroup g r) (Option d) e))
    (Γ : Subgroup (GermExpressionBound (configuration_permutation_subgroup g r))) (ρ : Bool → Γ →* GermExpressionBound (g + r)) (X s : ℝ) (y : d → ℂ) (n : ℕ)
    (β : Fin n → ℂ → EquivariantFiltrationFamily (configuration_permutation_subgroup g r) e) (eve_101 : Fin n → ℕ) (T : Fin n → Γ) : Prop where
  ind : AlgebraicIndependent ℚ y
  pos : 0 < s
  ne : ∀ u ∈ matrix_point_compatibility, MvPolynomial.eval (difference_eq_sum_self_pairings s y u) h ≠ 0
  card : (n : ℝ) ≤ X
  exists_integral_commutator_expansion : ∀ i, PolynomialIdentityWitness S s y (β i)
  all : ∀ β', PolynomialIdentityWitness S s y β' → ∃ i, ∃ γ ∈ Γ, ∀ u ∈ matrix_point_compatibility, β' u = exists_rational_matrix_polynomials γ (β i u)
  intertwining_operator_comparison : ∀ u ∈ matrix_point_compatibility, ∀ q, (difference_eq_sum_self_pairings s y u, q) ∈ S → ∃ β', PolynomialIdentityWitness S s y β' ∧ β' u = q
  eve_101 : ∀ i, 0 < eve_101 i ∧ (eve_101 i : ℝ) ≤ X ∧ ∀ u ∈ matrix_point_compatibility, β i (u + eve_101 i) = exists_rational_matrix_polynomials (T i).1 (β i u)
  exists_universal_support_polynomial : ∀ i j, ((ρ j (T i)).1 - 1) * ((ρ j (T i)).1 - 1) = 0 ∧ PlaceSpecialization ((ρ j (T i)).1 - 1)
  lim : ∀ i j, (period_curve_condition (fun u => affine_row_derivative j (β i u).1) → ∃ b, witt_curve_condition (fun u => affine_row_derivative j (β i u).1) b) ∧
    (algebraic_descent_of_valuation_tests (ρ j (T i)).1 = 1 → ∃ b ∈ exi_130 g, Tendsto (fun y : ℝ => local_component_lifting (affine_row_derivative j (β i (y * I)).1)) atTop (𝓝 b))
def measure_estimate_of_continuous_graph {Γ : Type} [Group Γ] (ρ : Bool → Γ →* GermExpressionBound (g + r)) (κ : GermExpressionBound (g + r)) (R γ : Γ) : coordinate_transform_condition g r M → upper_half_plane_relation (g + r) ℤ
  | .inl _ => (ρ true γ * κ * (ρ false γ)⁻¹).1
  | .inr _ => (ρ true (γ * R * γ⁻¹)).1 - 1
def con_103 {G : ℕ} (l : ℕ) (b : Bool) (x y : upper_half_plane_relation G ℤ) : Prop := ∃ s : ℤ, IsCoprime s l ∧ (b = true → s = 1) ∧ congruent_at_prime l x (s • y)
def monodromy_comparison_condition {Γ : Type} [Group Γ] (ρ : Bool → Γ →* GermExpressionBound (g + r)) (β : ℂ → invariant_forms_submodule (configuration_permutation_subgroup g r)) (κ : GermExpressionBound (g + r)) (R : Γ) : coordinate_transform_condition g r M → Prop
  | .inl _ => RationalBoxApproximation M κ ∧ ∃ b, witt_curve_condition (fun u => affine_row_derivative false (β u)) b ∧ witt_curve_condition (fun u => affine_row_derivative true (β u)) (arithmeticAction_1 κ.1 b)
  | .inr _ => algebraic_descent_of_valuation_tests (ρ true R).1 ≠ 1
def uniform_bound_of_dvd_mv_polynomial : Prop := ∀ (g r M c₀ : ℕ) (d : Type) [Fintype d], ∃ c : ℕ, ∀ X : ℕ, 2 ≤ X → ∃ B : ℕ, ∀ (e : Type) [Fintype e]
  (h : MvPolynomial (Option d) ℤ) (S : Set (conjugate_point_condition (configuration_permutation_subgroup g r) (Option d) e)) Γ ρ, MvPolynomial.X none ∣ h → IterateGrowthBounds c₀ X h S Γ ρ →
  ∃ s y n β eve_101 T, ModularBranchData (complexify_polynomial_1 h) S Γ ρ X s y n β eve_101 T ∧ ∀ (K : ℕ) (κ : Fin n → GermExpressionBound (g + r)) (t : coordinate_transform_condition g r M), ∃ ScaleDominates : ℕ, 0 < ScaleDominates ∧
    (ScaleDominates : ℝ) ≤ Real.exp ((X + K) ^ c) ∧ ∀ p ∈ S, ∀ 𝔲 : Sub r, OrthogonalMatrixSplitting 𝔲 →
      Module.finrank ℚ (arithmetic_lie_lift 𝔲 (affine_row_derivative false p.2.1)) = Module.finrank ℚ (arithmetic_lie_lift 𝔲 (affine_row_derivative true p.2.1)) →
      LatticeSpanningWitness 𝔲 (X ^ c) B (affine_row_derivative false p.2.1) (affine_row_derivative true p.2.1) t ∨ ∀ l : ℕ, l.Prime → ¬ l ∣ ScaleDominates → ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ i,
        monodromy_comparison_condition ρ (fun u => (β i u).1) (κ i) (T i) t → IsFractionFieldImage K c fun γ : Γ => ∃ γ', con_103 l t.isLeft (measure_estimate_of_continuous_graph ρ (κ i) (T i) γ t)
          (measure_estimate_of_continuous_graph ρ (κ i) (T i) γ' t) ∧ period_comparison_family (l ^ n₀) 𝔲 (affine_row_derivative false p.2.1) (affine_row_derivative true p.2.1) t (measure_estimate_of_continuous_graph ρ (κ i) (T i) γ' t)
end is_admissible_matrix.galois_equivariant_correspondence_growth
