import P.AnalyticLocalSection_M21610
import P.ExistsIntermediateFieldWithIndepGenera_M07519

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def bounded_polynomial_growth (g M : ℕ) : Prop := ∀ (𝔩 : Lie g) τ, lie_subspace_compatible 𝔩 τ →
  matrix_domain_condition (level_function_space M) (mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ)) ∧ dim (level_function_space M) (mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ)) = dyadic_quadratic_valuation_bound 𝔩 τ
def root_algebra_compatibility (B : Set (WittCoordinateLift g)) : Prop := ∀ M', ∀ f ∈ level_function_space M', ∀ f' ∈ level_function_space M', (∀ τ ∈ B, f τ * f' τ = 0) →
  (∀ τ ∈ B, f τ = 0) ∨ ∀ τ ∈ B, f' τ = 0
def witt_coordinate_set_condition (M : ℕ) (B : Set (WittCoordinateLift g)) : Prop := ∀ M', 0 < M' → M ∣ M' → ∀ f ∈ level_function_space M', ∀ f' ∈ level_function_space M',
  (∀ τ ∈ B, f τ * f' τ = 0) → (∀ τ ∈ B, f τ = 0) ∨ ∀ τ ∈ B, f' τ = 0
def MonotoneSubadditiveFunctional (M : ℕ) (B : Set (WittCoordinateLift g)) (𝔩 : Lie g) : Prop :=
  ∀ A ∈ 𝔩, ∃ (n : ℕ) (c : Fin n → ℚ) (γ : Fin n → GermExpressionBound g),
    (∀ i, γ i ∈ trace_span_of_paired_scalars g M ∧ ∀ τ ∈ B, arithmeticAction_1 (γ i).1 τ ∈ B) ∧ ∀ Y : upper_half_plane_relation g ℚ, PlaceSpecialization Y →
      A * Y - Y * A = ∑ i, c i • (exists_derivation_over_algebraic_extension (γ i).1 * Y * exists_derivation_over_algebraic_extension (γ i)⁻¹.1 - Y)
def genus_polynomial_bound (g M : ℕ) : Prop := ∀ W : Set (WittCoordinateLift g), matrix_domain_condition (level_function_space M) W →
  ∃ (B : Set (WittCoordinateLift g)) (h : WittCoordinateLift g → ℂ) (𝔩 : Lie g), B ⊆ W ∧ h ∈ level_function_space M ∧ (∃ τ ∈ W, h τ ≠ 0) ∧
    (∀ τ ∈ W, h τ ≠ 0 → τ ∈ mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) B) ∧ root_algebra_compatibility B ∧ (∀ τ ∈ B, ultrafilter_bounded 𝔩 τ ∧ B ⊆ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ) ∧ MonotoneSubadditiveFunctional M B 𝔩
theorem valuation_condition_eq_backward_orbit : alg_of_size_of_invariant_siegel_quot = ∀ g, ThresholdIndexedPath (bounded_polynomial_growth g) := rfl
theorem local_approximation_eq_backward_orbit : local_approximation_bound = ∀ g, ThresholdIndexedPath (genus_polynomial_bound g) := rfl
def FilteredNilpotentSystem (g M : ℕ) : Prop := 0 < M ∧ ∀ M', 0 < M' → M ∣ M' → ∃ 𝒯, Sig_100 g M' 𝒯
def conjugate_orbit_condition (σ : ℂ ≃+* ℂ) (u : ℕ → upper_half_plane_relation g ℤ) (N : ℕ) (τ τ' : WittCoordinateLift g) : Prop :=
  ∃ u₁, GaloisLevelCompatibility σ τ τ' u₁ ∧ congruent_at_prime N (u₁ N) (u N)
def analytic_set_comparison (σ : ℂ ≃+* ℂ) (u : ℕ → upper_half_plane_relation g ℤ) (B X : Set (WittCoordinateLift g)) : Prop :=
  ∀ N, 0 < N → ∀ τ ∈ B, ∃ τ' ∈ X, conjugate_orbit_condition σ u N τ τ'
def GeneralPosition_1 (X : Set (WittCoordinateLift g)) (x : WittCoordinateLift g) : Prop := x ∈ X ∧ ∀ γ : GermExpressionBound g, arithmeticAction_1 γ.1 x ∈ X → arithmeticAction_1 γ.1 '' X = X

def polynomial_growth_condition_1 : Prop := ∀ g σ (τ τ' : WittCoordinateLift g) u, GaloisLevelCompatibility σ τ τ' u → ∀ N, 0 < N → ∀ τ₁ ∈ exi_130 g, ∃ τ₁', conjugate_orbit_condition σ u N τ₁ τ₁'
def mv_polynomial_growth_condition_1 : Prop := ∀ g, (∀ (τ : WittCoordinateLift g) (y : power_series_order_ideal g → ℚ) (m : power_series_order_ideal g → ℤ), exists_rational_intertwiner_of_weight_vanishing τ (fun i => y i + m i) =
    ex ((∑ j, ((y (.inl j) : ℂ) * m (.inr j) - y (.inr j) * m (.inl j) + m (.inl j) * m (.inr j))) / 2) * exists_rational_intertwiner_of_weight_vanishing τ y) ∧
  ∀ M M', 0 < M' → M ∣ M' → (level_function_space M : Set (WittCoordinateLift g → ℂ)) ⊆ level_function_space M' ∧ trace_span_of_paired_scalars g M' ≤ trace_span_of_paired_scalars g M
def uniform_valuative_condition : Prop := ∀ g M 𝒯, Sig_100 g M 𝒯 → F.ProjectiveImageCriterion (exi_130 g) (number_field_evaluation_estimate M) 𝒯
def multivariate_polynomial_system_condition : Prop := ∀ g M 𝒯, Sig_100 g M 𝒯 → bounded_polynomial_growth g M ∧ ∀ (𝔩 : Lie g) τ, lie_subspace_compatible 𝔩 τ → ∀ f ∈ level_function_space M, ∀ f' ∈ level_function_space M,
  (∀ x ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ, f x * f' x = 0) → (∀ x ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ, f x = 0) ∨ ∀ x ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ, f' x = 0
theorem valuation_condition_of_polynomial_system (h : smoothness_condition) (h' : multivariate_polynomial_system_condition) : alg_of_size_of_invariant_siegel_quot := fun g =>
  let ⟨M₀, h₀, h₁⟩ := h g
  ⟨M₀, h₀, fun M a b => let ⟨𝒯, h₂⟩ := h₁ M a b; (h' g M 𝒯 h₂).1⟩
def uniformized_torsion_subgroup : Prop := ∀ g σ (τ τ' : WittCoordinateLift g) u, GaloisLevelCompatibility σ τ τ' u →
  (∃ u', GaloisLevelCompatibility σ.symm τ' τ u' ∧ ∀ N, 0 < N → congruent_at_prime N (u' N * u N) 1 ∧ congruent_at_prime N (u N * u' N) 1 ∧
    ∀ x x', conjugate_orbit_condition σ u N x x' ↔ conjugate_orbit_condition σ.symm u' N x' x) ∧
  ∀ (γ : GermExpressionBound g) τ'' u'', GaloisLevelCompatibility σ (arithmeticAction_1 γ.1 τ) τ'' u'' → ∃ β : GermExpressionBound g, τ'' = arithmeticAction_1 β.1 τ' ∧
    ∀ N, 0 < N → congruent_at_prime N (u'' N * γ.1) (β.1 * u N)
def exists_dvd_of_box_dimension : Prop := ∀ g σ (τ τ' : WittCoordinateLift g) u (M N : ℕ), GaloisLevelCompatibility σ τ τ' u → 0 < N → 2 * M ^ 2 ∣ N →
  F.SubspaceCorrespondence (exi_130 g) (level_function_space M) (conjugate_orbit_condition σ u N)
def automorphic_period_and_dual_lattice_laws : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (T : Matrix κ κ ℤ) (v : κ → ℤ) (n : ℕ),
  (∀ i j, (4 : ℤ) ∣ (T - 1) i j) → 0 < n → (T ^ n) *ᵥ v = v → T *ᵥ v = v
def card_common_zeros_le_of_not_dvd : Prop := ∀ g (𝔩 : Lie g) τ (β : GermExpressionBound g), ultrafilter_bounded 𝔩 τ → arithmeticAction_1 β.1 '' analytic_sequence_of_auxiliary_hypotheses 𝔩 τ = analytic_sequence_of_auxiliary_hypotheses 𝔩 τ → RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension β.1) 𝔩 𝔩 ∧
  (congruent_at_prime 4 β.1 1 ∨ congruent_at_prime 4 β.1 (-1) → ∀ z : upper_half_plane_relation g ℚ, (∀ A ∈ 𝔩, z * A = A * z) → exists_derivation_over_algebraic_extension β.1 * z = z * exists_derivation_over_algebraic_extension β.1)
def polynomial_comparison_principle_1 : Prop := ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] (L : Matrix κ' κ ℤ), ∃ D : ℕ, 0 < D ∧
  ∀ (N : ℕ) (x : κ → ℤ), (∀ i, ((D * N : ℕ) : ℤ) ∣ (L *ᵥ x) i) → ∃ y, L *ᵥ y = 0 ∧ ∀ j, (N : ℤ) ∣ x j - y j
def vanishing_of_many_curve_points_2 : Prop := ∀ g (u : ℕ → upper_half_plane_relation g ℤ), (∀ N N', 0 < N' → N ∣ N' → congruent_at_prime N (u N) (u N')) →
  (∀ N, 0 < N → ∃ v, congruent_at_prime N (u N * v) 1) → ∀ U U' : Submodule ℚ (upper_half_plane_relation g ℚ), FinitePrefixPermutation u U U' →
    Module.finrank ℚ U ≤ Module.finrank ℚ U' ∧
    (∀ h_arg_1029 : Submodule ℚ (upper_half_plane_relation g ℚ), FinitePrefixPermutation u U h_arg_1029 → FinitePrefixPermutation u U (U' ⊓ h_arg_1029 : Submodule ℚ (upper_half_plane_relation g ℚ))) ∧
    FinitePrefixPermutation u (Submodule.span ℚ {C | ∃ A ∈ U, ∃ B ∈ U, C = A * B - B * A} : Submodule ℚ (upper_half_plane_relation g ℚ))
      (Submodule.span ℚ {C | ∃ A ∈ U', ∃ B ∈ U', C = A * B - B * A} : Submodule ℚ (upper_half_plane_relation g ℚ))
def exists_small_kernel_vector_3 : Prop := ∀ g M ρ (x' x : WittCoordinateLift g) u (𝔩 : Lie g) τ₀ (B : Set (WittCoordinateLift g)), FilteredNilpotentSystem g M → GaloisLevelCompatibility ρ x' x u → lie_subspace_compatible 𝔩 τ₀ →
  x' ∈ B → witt_coordinate_set_condition M B → (∀ τ' ∈ B, ∃ τ ∈ mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀), conjugate_orbit_condition ρ u (2 * M ^ 2) τ' τ) →
    ∃ γ ∈ trace_span_of_paired_scalars g M, x ∈ arithmeticAction_1 γ.1 '' analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀ ∧ analytic_set_comparison ρ u B (arithmeticAction_1 γ.1 '' analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀)
def curve_point_bound_3 : Prop := ∀ g M 𝒯 ρ (x' x : WittCoordinateLift g) u (𝔩 h_arg_6425 : Lie g) (B : Set (WittCoordinateLift g)), Sig_100 g M 𝒯 → GaloisLevelCompatibility ρ x' x u →
  ultrafilter_bounded 𝔩 x → GeneralPosition_1 (analytic_sequence_of_auxiliary_hypotheses 𝔩 x) x → x' ∈ B → analytic_set_comparison ρ u B (analytic_sequence_of_auxiliary_hypotheses 𝔩 x) → ultrafilter_bounded h_arg_6425 x' → MonotoneSubadditiveFunctional M B h_arg_6425 → FinitePrefixPermutation u h_arg_6425 𝔩
def degree_bound_of_mem_box_1 : Prop := ∀ g M ρ (y' y : WittCoordinateLift g) u₀ (𝔩 : Lie g) τ₀, FilteredNilpotentSystem g M → genus_polynomial_bound g M → GaloisLevelCompatibility ρ y' y u₀ → ultrafilter_bounded 𝔩 τ₀ →
  ∃ (h_arg_6425 : Lie g) (x' x : WittCoordinateLift g) (u : ℕ → upper_half_plane_relation g ℤ), ultrafilter_bounded h_arg_6425 x' ∧ GeneralPosition_1 (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀) x ∧ GaloisLevelCompatibility ρ x' x u ∧ FinitePrefixPermutation u h_arg_6425 𝔩 ∧
    F.prime_degree_bounds_map_cast_int_matrix (flip (conjugate_orbit_condition ρ u₀ (2 * M ^ 2))) (mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀)) ⊆ mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) (analytic_sequence_of_auxiliary_hypotheses h_arg_6425 x')
def exists_small_irreducible_factor_set_1 : Prop := ∀ g M σ (τ τ' : WittCoordinateLift g) u (𝔩 : Lie g), FilteredNilpotentSystem g M → genus_polynomial_bound g M → GaloisLevelCompatibility σ τ τ' u → ultrafilter_bounded 𝔩 τ →
  ∃ h_arg_6425 : Lie g, ultrafilter_bounded h_arg_6425 τ' ∧ Module.finrank ℚ h_arg_6425 = Module.finrank ℚ 𝔩 ∧ dyadic_quadratic_valuation_bound h_arg_6425 τ' = dyadic_quadratic_valuation_bound 𝔩 τ ∧
    analytic_set_comparison σ u (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ) (analytic_sequence_of_auxiliary_hypotheses h_arg_6425 τ')
def curve_critical_locus_bound : Prop := ∀ g M σ (τ τ' : WittCoordinateLift g) u (𝔩 h_arg_6425 : Lie g), FilteredNilpotentSystem g M → genus_polynomial_bound g M → GaloisLevelCompatibility σ τ τ' u → ultrafilter_bounded 𝔩 τ →
  ultrafilter_bounded h_arg_6425 τ' → Module.finrank ℚ h_arg_6425 = Module.finrank ℚ 𝔩 → analytic_set_comparison σ u (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ) (analytic_sequence_of_auxiliary_hypotheses h_arg_6425 τ') → FinitePrefixPermutation u 𝔩 h_arg_6425 ∧
    ∀ τ₁ ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ, ∃ τ₁' ∈ analytic_sequence_of_auxiliary_hypotheses h_arg_6425 τ', ∃ u₁, GaloisLevelCompatibility σ τ₁ τ₁' u₁ ∧ ∀ N, 0 < N → ∃ γ : GermExpressionBound g,
      congruent_at_prime 4 γ.1 1 ∧ arithmeticAction_1 γ.1 '' analytic_sequence_of_auxiliary_hypotheses h_arg_6425 τ' = analytic_sequence_of_auxiliary_hypotheses h_arg_6425 τ' ∧ congruent_at_prime N (u₁ N) (γ.1 * u N)
def polynomial_elimination_condition_11 : Prop := ∀ g σ (τ τ' : WittCoordinateLift g) u, GaloisLevelCompatibility σ τ τ' u → complex_matrix_function_condition τ → complex_matrix_function_condition τ'
def unlikely_intersection_height_reduction : Prop := smoothness_condition → local_approximation_bound → exponential_coordinate_list → polynomial_continuity_condition_17 → lie_normalizer_reduction_2 → small_range_lie_subspace_laws → polynomial_continuity_condition_4 → continuous_polynomial_condition_17 → uniformized_torsion_subgroup → vanishing_of_many_curve_points_2 → exists_small_irreducible_factor_set_1 → curve_critical_locus_bound → polynomial_elimination_condition_11 → unlikely_intersection_height_bound_3

end SiegelGeometry
