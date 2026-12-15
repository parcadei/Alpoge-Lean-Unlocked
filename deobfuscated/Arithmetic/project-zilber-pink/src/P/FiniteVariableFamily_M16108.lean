import P.FiniteVariableFamily_M33543
import P.EtaleSolution_M85226

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth
open Matrix Complex SiegelGeometry NumberField Filter Topology
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule sym conjugate_point_condition EquivariantFiltrationFamily InvariantPrincipalOpenData matrix_point_compatibility exists_rational_matrix_polynomials)
open SiegelGeometry.scalar_extension_condition_1 (mem_valuation_subring_of_over divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial ProjectiveImageCriterion FilteredValuationUnit IsSaturated_1 finite_place_sum ClosedProjectiveEmbedding)
open SiegelGeometry.weighted_degree_sequence_condition (IntegralLieBracketBasis map_aeval_eq_zero_of_ker_le exists_combined_theta_data weighted_product_bound not_mem_of_residue_relations finite_witness_condition Isr_100 has_normalized_inverse_data Pol_100 complexify_polynomial_1 rename_option_variables bounded_weighted_family_estimate bounded_orbit_condition PolynomialIdentityWitness difference_eq_sum_self_pairings complex_coordinate_bound IsFractionFieldImage exists_residue_specialization exi_101 Inv_100 GeneratedSublattice eval_valuation_subring_compatibility complex_neighborhood_condition rational_growth_condition valuation_neighborhood_condition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M m : ℕ}

def integer_family_congruence_alternative : Prop := ∀ (p : Type) [Fintype p], ∃ c : ℕ, ∀ (G : Type) [Group G] (y : G → p → ℤ) (A : Set G) (K : ℕ) (B : ℝ),
  Submonoid.closure A = ⊤ → SiegelGeometry.weighted_degree_sequence_condition.group_map_condition y → 2 ≤ B → (∀ k γ, GeneratedSublattice A k γ → ∀ i, |(y γ i : ℝ)| ≤ B ^ (k + 1)) →
  ∃ ScaleDominates : ℕ, 0 < ScaleDominates ∧ (ScaleDominates : ℝ) ≤ B ^ (K + 2) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ ScaleDominates → ∀ φ : (p → ℤ) →+ ℤ, (∀ γ, φ (y γ) = 0) ∨
    ∃ j : ℕ, IsFractionFieldImage K c fun γ => ∃ γ', ∃ s : ℤ, (∀ i, (l : ℤ) ∣ y γ i - s * y γ' i) ∧ (l : ℤ) ^ (j + 1) ∣ φ (y γ')
structure PairedSiegelActions {G : Type} [Group G] (ρ : Bool → G →* GermExpressionBound (g + r)) (π : Bool → G →* GermExpressionBound g) (𝒯 : Set (Bool → WittCoordinateLift (g + r))) : Prop where
  mem : ∀ T ∈ 𝒯, ∀ j, T j ∈ theta_coordinate_value_pow_four_transform g r
  admissible_on_group : ∀ j γ, laurent_series_compatible (ρ j γ) ∧ (π j γ).1 = algebraic_descent_of_valuation_tests (ρ j γ).1
  trace_span_of_paired_scalars : ∀ γ, ∀ T ∈ 𝒯, (fun j => arithmeticAction_1 (ρ j γ).1 (T j)) ∈ 𝒯
  pure : Inv_100 π ((fun T j => local_component_lifting (T j)) '' 𝒯)
  mon : ∀ T ∈ 𝒯, ∀ T' ∈ 𝒯, ∃ (n : ℕ) (c : Fin n → ℂ) (γ : Fin n → G), ∀ Y : upper_half_plane_relation (configuration_permutation_subgroup g r) ℚ, rational_block_condition Y →
    let D := transfer_invariant_valuation_predicate (polynomial_sum_bound (T false) (T true)) - transfer_invariant_valuation_predicate (polynomial_sum_bound (T' false) (T' true))
    D * toC Y - toC Y * D = ∑ i, c i • toC (exists_derivation_over_algebraic_extension (sum_root_multiplicity_eq_degree (ρ false (γ i)).1 (ρ true (γ i)).1) * Y *
      exists_derivation_over_algebraic_extension (sum_root_multiplicity_eq_degree (ρ false (γ i))⁻¹.1 (ρ true (γ i))⁻¹.1) - Y)
def local_number_field_condition_2 : Prop := ∀ g r (G : Type) [Group G] (ρ : Bool → G →* GermExpressionBound (g + r)) π 𝒯 (𝔲 : Sub r), PairedSiegelActions ρ π 𝒯 → OrthogonalMatrixSplitting 𝔲 → ∀ s ∈ 𝒯,
  ∃ 𝔞 : Lie (g + r), (∀ A, A ∈ 𝔞 ↔ ∀ γ, exists_derivation_over_algebraic_extension (ρ true γ).1 * A * exists_derivation_over_algebraic_extension (ρ true γ)⁻¹.1 ∈ arithmetic_lie_lift 𝔲 (s true)) ∧
    (∀ T ∈ 𝒯, is_admissible_matrix.lie_subspace_compatible 𝔞 (T true)) ∧ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔞 (s true) ⊆ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (witt_lie_lift 𝔲 (s true)) (s true) ∧
    ∀ A, rational_block_condition A → A ∈ (arithmetic_lie_lift 𝔲 (s true)).normalizer → A ∈ arithmetic_lie_lift 𝔲 (s true)
def valued_field_tower_condition_1 : Prop := ∀ g r (G : Type) [Group G] (ρ : Bool → G →* GermExpressionBound (g + r)) π 𝒯 (𝔲 : Sub r) b, PairedSiegelActions ρ π 𝒯 → OrthogonalMatrixSplitting 𝔲 →
  b ∈ theta_coordinate_value_pow_four_transform g r → (fun _ => b) ∈ closure 𝒯 → ∀ s ∈ 𝒯,
  (∀ γ, SiegelGeometry.RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension (ρ true γ * (ρ false γ)⁻¹).1) (arithmetic_lie_lift 𝔲 (s true)) (arithmetic_lie_lift 𝔲 (s true))) →
    ∀ T ∈ 𝒯, transfer_invariant_valuation_predicate (T true) - transfer_invariant_valuation_predicate (T false) ∈ exists_uniform_bound_of_small_sq_integral (arithmetic_lie_lift 𝔲 (s true))
def paired_action_lattice_spanning_witness : Prop := ∀ g r M (Y : ℕ), ∃ B : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* GermExpressionBound (g + r)) π 𝒯 (𝔲 : Sub r) b
  (κ : GermExpressionBound (g + r)) (N : ℕ) t, PairedSiegelActions ρ π 𝒯 → OrthogonalMatrixSplitting 𝔲 → laurent_series_compatible κ → has_normalized_inverse_data Y κ.1 → b ∈ theta_coordinate_value_pow_four_transform g r →
  (fun j => cond j (arithmeticAction_1 κ.1 b) b) ∈ closure 𝒯 → ∀ a ∈ 𝒯, PolynomialExpressionBound (arithmetic_lie_lift ⊥ (polynomial_sum_bound (a false) (a true))) N →
  finite_index_span_condition (arithmetic_lie_lift ⊥ (polynomial_sum_bound (a false) (a true))).toSubmodule Y → (∀ T ∈ 𝒯, is_admissible_matrix.SmallRangeSequence (arithmetic_lie_lift ⊥ (polynomial_sum_bound (a false) (a true))) (polynomial_sum_bound (T false) (T true))) →
  ∀ s ∈ 𝒯, (∀ γ, SiegelGeometry.RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension (ρ true γ * κ * (ρ false γ)⁻¹).1) (arithmetic_lie_lift 𝔲 (s false)) (arithmetic_lie_lift 𝔲 (s true))) →
    ∀ α : Bool → GermExpressionBound (g + r), (∀ j, laurent_series_compatible (α j)) → (α true)⁻¹ * κ * α false ∈ iterated_ratio_analytic_criterion g r M →
      LatticeSpanningWitness (M := M) 𝔲 N B (arithmeticAction_1 (α false)⁻¹.1 (s false)) (arithmeticAction_1 (α true)⁻¹.1 (s true)) (.inl t)
def polynomial_descent_of_iterate : Prop := ∀ g (𝔥 : Lie g) (τ : WittCoordinateLift g) (ν : upper_half_plane_relation g ℚ), SiegelGeometry.SmallRangeSequence 𝔥 τ → ν ∈ 𝔥.normalizer → PlaceSpecialization ν → IsNilpotent ν → ν ≠ 0 →
  ∃ (𝔰 : Lie g) (ε : upper_half_plane_relation g ℚ), (∀ 𝔞 : Lie g, ν ∈ 𝔞 → SiegelGeometry.subobject_of_weighted_submodule τ ≤ 𝔞.normalizer → SiegelGeometry.dyadic_quadratic_valuation_bound 𝔥 τ = SiegelGeometry.sd τ → 𝔰 ≤ 𝔞) ∧ 𝔰 ≤ 𝔥 ∧
    ε * ε = ε ∧ εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε ∧ ε ∈ Algebra.adjoin ℚ (𝔰 : Set (upper_half_plane_relation g ℚ)) ∧
    (∀ A ∈ 𝔥, A * ε = ε * A) ∧ (∀ A ∈ 𝔰, ε * A = A) ∧
    (∀ (κ : Type) (U : Submodule ℚ (Matrix (power_series_order_ideal g) κ ℚ)), (∀ A ∈ 𝔰, ∀ v ∈ U, A * v ∈ U) → ∀ v ∈ U,
      ε * v ∈ Submodule.span ℚ {x | ∃ A ∈ 𝔰, ∃ w ∈ U, x = A * w}) ∧
    ∀ τ', SiegelGeometry.SmallRangeSequence 𝔥 τ' → 0 < SiegelGeometry.dyadic_quadratic_valuation_bound 𝔰 τ' ∧ ∀ Y ∈ derivation_residue_set 𝔥 ⊓ dist_le_of_approximates_linear τ', toR ε * Y ∈ derivation_residue_set 𝔰
def witt_coordinate_bound_of_normalizer : Prop := ∀ g r, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* GermExpressionBound (g + r)) π 𝒯 (R : G) (N : ℕ), PairedSiegelActions ρ π 𝒯 →
  ((ρ true R).1 - 1) * ((ρ true R).1 - 1) = 0 → PlaceSpecialization ((ρ true R).1 - 1) → algebraic_descent_of_valuation_tests (ρ true R).1 ≠ 1 →
  ∀ a ∈ 𝒯, PolynomialExpressionBound (arithmetic_lie_lift ⊥ (polynomial_sum_bound (a false) (a true))) N → (∀ T ∈ 𝒯, is_admissible_matrix.SmallRangeSequence (arithmetic_lie_lift ⊥ (polynomial_sum_bound (a false) (a true))) (polynomial_sum_bound (T false) (T true))) →
  ∀ s ∈ 𝒯, (∀ γ, exists_derivation_over_algebraic_extension ((ρ true (γ * R * γ⁻¹)).1 - 1) ∈ (arithmetic_lie_lift (valuation_subspace_2 r) (s true)).normalizer) → witt_coordinate_bound_3 ((N + 2) ^ c) (s true)
def linear_dependence_of_minpoly_degree_bound {d e : Type} (S : Set (conjugate_point_condition (configuration_permutation_subgroup g r) d e)) : Set (Bool → WittCoordinateLift (g + r)) := (fun p j => affine_row_derivative j p.2.1) '' S
def modular_branch_and_paired_action_bounds : Prop := ∀ (g r c₀ : ℕ) (d : Type) [Fintype d], ∃ c : ℕ, ∀ (X : ℕ) (e : Type) [Fintype e]
  (h : MvPolynomial (Option d) ℤ) (S : Set (conjugate_point_condition (configuration_permutation_subgroup g r) (Option d) e)) Γ ρ, 2 ≤ X → MvPolynomial.X none ∣ h →
  IterateGrowthBounds c₀ X h S Γ ρ → ∃ s y n β eve_101 T π, ∃ (A : Set Γ) (α : Bool → GermExpressionBound (g + r)), ModularBranchData (complexify_polynomial_1 h) S Γ ρ X s y n β eve_101 T ∧
    PairedSiegelActions ρ π (linear_dependence_of_minpoly_degree_bound S) ∧ Submonoid.closure A = ⊤ ∧ (∀ j, laurent_series_compatible (α j) ∧ ∀ γ ∈ A ∪ Set.range T,
      has_normalized_inverse_data (2 ^ X ^ c) (α j * ρ j γ * (α j)⁻¹).1 ∧ has_normalized_inverse_data (2 ^ X ^ c) (α j * (ρ j γ)⁻¹ * (α j)⁻¹).1) ∧
    (∀ i (κ : GermExpressionBound (g + r)) b, laurent_series_compatible κ → witt_curve_condition (fun u => affine_row_derivative false (β i u).1) b → witt_curve_condition (fun u => affine_row_derivative true (β i u).1) (arithmeticAction_1 κ.1 b) →
      has_normalized_inverse_data (2 ^ X ^ c) (α true * κ * (α false)⁻¹).1) ∧ ∃ a ∈ linear_dependence_of_minpoly_degree_bound S, PolynomialExpressionBound (arithmetic_lie_lift ⊥ (polynomial_sum_bound (a false) (a true))) (X ^ c) ∧
      finite_index_span_condition (arithmetic_lie_lift ⊥ (polynomial_sum_bound (arithmeticAction_1 (α false).1 (a false)) (arithmeticAction_1 (α true).1 (a true)))).toSubmodule (2 ^ X ^ c) ∧
      ∀ P ∈ linear_dependence_of_minpoly_degree_bound S, is_admissible_matrix.SmallRangeSequence (arithmetic_lie_lift ⊥ (polynomial_sum_bound (a false) (a true))) (polynomial_sum_bound (P false) (P true))
def local_valuation_bound_of_extension_and_growth : Prop := SiegelGeometry.weighted_degree_sequence_condition.polynomial_family_property_1 → SiegelGeometry.weighted_degree_sequence_condition.polynomial_relation_condition_16 → analytic_continuity_condition_11 → analytic_continuation_condition_4 → integer_family_congruence_alternative → paired_action_lattice_spanning_witness → witt_coordinate_bound_of_normalizer → modular_branch_and_paired_action_bounds → uniform_bound_of_dvd_mv_polynomial

def FiniteVariableFamily : Prop := ∀ (k : Equ_100) [NumberField k], (∀ (ι : Type) (s : Finset ι) (P : ι → ValuationSubring ℂ → Prop) (t : ι → ℝ) Q,
    (∀ i ∈ s, DifferentialHeightData k (P i) (t i)) → (∀ O, (∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1) → Q O → ∃ i ∈ s, P i O) →
      DifferentialHeightData k Q (∑ i ∈ s, t i)) ∧
  (∀ N : ℕ, 0 < N → DifferentialHeightData k (fun O => O.valuation (N : ℂ) < 1) (Real.log N)) ∧
  (∀ (x : k) (A : ℕ), x ≠ 0 → 0 < A → DifferentialHeightData k (fun O => ∃ π : k, O.valuation (π : ℂ) < 1 ∧
    O.valuation (x : ℂ) ≤ O.valuation (π : ℂ) ^ A) (Height.logHeight₁ x / Module.finrank ℚ k / A)) ∧
  ∀ (k' : Equ_100) [NumberField k'] P t (e : ℕ), k ≤ k' → (DifferentialHeightData k P t → DifferentialHeightData k' P t) ∧
    (Module.finrank ℚ k' ≤ e * Module.finrank ℚ k → DifferentialHeightData k' P t → DifferentialHeightData k P (e * t))
def number_field_valuation_condition_5 : Prop := ∀ (k : Equ_100) [NumberField k] (κ : Type) [Fintype κ] (y : κ → k) (z : k) (x : ℂ) (D M₀ : ℕ) (B : ℝ),
  x ≠ 0 → IsAlgebraic ℚ x → 1 ≤ B → 0 < M₀ →
  (∀ (O : ValuationSubring ℂ) (γ : O.ValueGroup), 1 ≤ γ → (∀ i, O.valuation (y i : ℂ) ≤ γ) → O.valuation x ≤ γ ^ D) →
  (∀ (σ : ℂ ≃+* ℂ) (ρ : ℝ), 1 ≤ ρ → (∀ i, ‖σ (y i)‖ ≤ ρ) → ‖σ x‖ ≤ B * ρ ^ D) →
  DifferentialHeightData k (fun O => O.valuation (z : ℂ) < 1 ∧ ∀ O' : ValuationSubring ℂ, O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ) →
    O'.valuation x ≤ O'.valuation (z : ℂ) ^ M₀) ((Real.log B + D * ht y) / M₀)
def witt_weighted_submodule_membership_condition : Prop := ∀ g M, Lw g M → ∀ r (T : WittCoordinateLift (g + r)) (k : Equ_100) [NumberField k] y (O : ValuationSubring ℂ) (π : k)
  (c : analytic_index_space r → FiniteRelationWitnesses g M) (κ : IteratedIdealBounds r ℚ) (a : InvolutionPreservingRepresentation r → ℤ), TorusCoordinateRealization M T k y → O.valuation (M : ℂ) = 1 → witt_lift_valuation_level_condition M T O →
  O.valuation (π : ℂ) < 1 → π ≠ 0 → κ.IsSymm → (∀ o c', O.valuation (is_admissible_matrix.co M T (o, c')) ≤ O.valuation (is_admissible_matrix.co M T (o, c o))) →
  (∀ o, map_mod_principal κ o = a o ∧ O.valuation (is_admissible_matrix.co M T (some o, c (some o)) / is_admissible_matrix.co M T (none, c none)) = O.valuation (π : ℂ) ^ a o) →
    bounded_aeval_of_common_denominator 0 0 0 κ ∈ is_admissible_matrix.subobject_of_weighted_submodule T
def finite_family_number_field_valuation_condition : Prop := ∀ g r, ∃ c : ℕ, ∀ (X : ℝ) (𝔲 : Sub r), OrthogonalMatrixSplitting 𝔲 → ∀ T ∈ theta_coordinate_value_pow_four_transform g r, witt_coordinate_bound_3 X T → bounded_period_condition 𝔲 (⌊(X + 2) ^ c⌋₊) T
def number_field_valuation_condition_167 : Prop := ∀ g, ThresholdIndexedPath fun M => ∀ r, ∃ c : ℕ, ∀ (X : ℝ) (T : WittCoordinateLift (g + r)) (k : Equ_100) [NumberField k] y, 2 ≤ X →
  TorusCoordinateRealization M T k y → witt_coordinate_bound_3 X T → ∃ g₀ < g, ∃ (T₀ : WittCoordinateLift (g₀ + r)) (admissible_subobject : Sub r) (k₀ : Equ_100) (_ : NumberField k₀) (y₀ : _ → k₀), k ≤ k₀ ∧
    (Module.finrank ℚ k₀ : ℝ) ≤ X ^ c * Module.finrank ℚ k ∧ TorusCoordinateRealization M T₀ k₀ y₀ ∧ ht y₀ ≤ X ^ c * (ht y + 1) ∧ OrthogonalMatrixSplitting admissible_subobject ∧
    ∀ (σ : ℂ ≃+* ℂ) T' h_loc_7208 𝔲 (Y : ℝ), OrthogonalMatrixSplitting 𝔲 → σ (galois_equivariant_correspondence_growth.dou_100 M) = galois_equivariant_correspondence_growth.dou_100 M → F.FilteredMatrixExpansion (theta_coordinate_value_pow_four_transform g r) (is_admissible_matrix.co M) σ T T' →
      F.FilteredMatrixExpansion (theta_coordinate_value_pow_four_transform g₀ r) (is_admissible_matrix.co M) σ T₀ h_loc_7208 → bounded_lift_relation (𝔲 ⊔ admissible_subobject) Y h_loc_7208 T₀ → bounded_lift_relation 𝔲 ((X + Y) ^ c) T' T
def RankedValueSpace : Prop := ∀ g, ThresholdIndexedPath (Lw g)
def number_field_valuation_condition_160 : Prop := RankedValueSpace → FiniteVariableFamily → witt_weighted_submodule_membership_condition → vector_submodule_of_matrix → admissible_weight → exists_action_period_matrix_bound → analytic_continuity_condition_1 → analytic_continuation_condition_5 → analytic_continuation_condition_4 → annihilator_continuity_condition_1 → valuation_level_without_equivariant_orbit → maximal_valuation_coordinate_selection
def number_field_valuation_bound_6 : Prop := RankedValueSpace → FiniteVariableFamily → conjugate_lift_and_filtered_expansion → analytic_number_field_condition_1 → finite_family_number_field_valuation_condition → number_field_valuation_condition_167 → maximal_valuation_coordinate_selection → height_or_power_bound_dichotomy → infinite_place_bound_1
end is_admissible_matrix.galois_equivariant_correspondence_growth
