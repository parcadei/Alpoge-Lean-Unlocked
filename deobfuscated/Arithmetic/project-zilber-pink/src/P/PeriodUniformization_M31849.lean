import P.TrdegOfIndependentCoordinatePolynomial_M43630

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition
open Matrix NumberField
open L (SurjectiveParabolicLieEndomorphism affine_map_intertwines)
open multivariate_polynomial_analytic_hypothesis (polynomial_ideal_point_set_condition)
open E (Equ_100)
open indexed_polynomial_row (scaled_matrix_product_expansion SubmoduleLimitModel admissible_matrix_sequence Sig_100 coordinate_set_bound exists_large_orbit_image_subset matrix_transform_compatible valuation_size_condition uniform_number_field_property_2 bounded_hypersurface_condition_2)
open polynomial_differentiation_condition_1 (com_124 quadratic_forms_eq_sum_embeddings)
open W (aeval_eq_zero_iff_of_prime_relation bifiltration_and_deriv_compatibility_of_over)

def LieStructureConstants {D : IsHypersurfacePresentation} {Γ : Type} [Group Γ] (ρ : Γ → ℕ → transform_compatible D.n ℤ) {l : ℕ} [Fact l.Prime] (ϱ : Γ →* rational_transform_condition_1 D.n l) : Prop :=
  ∀ g, ϱ g ∈ prime_level_subgroup_1 D.L l ∧ ∀ N : ℕ, 0 < N → SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) ‖(N : ℚ_[l])‖ ((ϱ g).1 - finite_type_countable_fibre_relations _ (ρ g N))
def paired_orbit_test_and_nontriviality : Prop := ∀ (D : IsHypersurfacePresentation) (Γ : Type) [Group Γ] ρ (l : ℕ) [Fact l.Prime] (v : PadicComplexValuation l), SubmoduleLimitModel D ρ → ∃ ϱ : Γ →* rational_transform_condition_1 D.n l, LieStructureConstants ρ ϱ ∧
  ∀ g, bounded_analytic_chart_of_prime v (ϱ g) ∈ bounded_linear_family D.L v.toVal 1 ∧ ∀ U, (admissible_matrix_sequence U (ρ g) → ∀ a ∈ exists_uniform_bound_of_small_sq_integral U, bounded_analytic_chart_of_prime v (ϱ g) ∈ projection_sum_smul_eq_self a) ∧
    (FinitePrefixPermutation (ρ g) U U → ∀ a ∈ exists_uniform_bound_of_small_sq_integral U, (bounded_analytic_chart_of_prime v (ϱ g)).1 *ᵥ a ∈ exists_uniform_bound_of_small_sq_integral U) ∧ ∀ (D' : IsHypersurfacePresentation) ρ' (h_loc_11591 : Γ →* rational_transform_condition_1 D'.n l) β, LieStructureConstants ρ' h_loc_11591 →
      fib_100.root_coroot_transform_condition (ρ g) (ρ' g) U β β → ∀ a ∈ exists_uniform_bound_of_small_sq_integral U, (bounded_analytic_chart_of_prime v (h_loc_11591 g)).1 *ᵥ com_124 β *ᵥ a = com_124 β *ᵥ (bounded_analytic_chart_of_prime v (ϱ g)).1 *ᵥ a
def compatible_group_actions {D D' : IsHypersurfacePresentation} (i : GeneratedFunctionAlgebra D D') {Γ : Type} [Group Γ] (ρ : Γ → ℕ → transform_compatible D.n ℤ) (ρ' : Γ → ℕ → transform_compatible D'.n ℤ) : Prop := SubmoduleLimitModel D ρ ∧
  ((∀ g, admissible_matrix_sequence i.𝔱 (ρ g)) ∨ (∀ g, admissible_matrix_sequence i.h_arg_1795 (ρ g)) ∨ (SubmoduleLimitModel D' ρ' ∧
    ∀ g, FinitePrefixPermutation (ρ g) i.U i.U ∧ admissible_matrix_sequence (scaled_matrix_product_expansion D i.U i.t) (ρ g) ∧ fib_100.root_coroot_transform_condition (ρ g) (ρ' g) i.U i.β i.β))
def local_matrix_subgroup {D D' : IsHypersurfacePresentation} {i : GeneratedFunctionAlgebra D D'} {c q : ℕ} {s : AbelianUniformizationData_1 i c q} (τ : LocalModelCompatibility s) (l : IntegralFieldRealization) : Subgroup (GL (Fin D.n) ℂ) :=
  G D.L ℂ ⊓ smooth_mollifier_commutator_deriv_bound (Set.range fun σ : ℂ ≃+* ℂ => i.e.map σ) ⊓ (⨅ a ∈ exists_uniform_bound_of_small_sq_integral (scaled_matrix_product_expansion D i.U i.t), projection_sum_smul_eq_self a) ⊓ preserves_product_and_polynomial D.L (τ.v l).toVal τ.h (τ.r l)
def hypersurface_field_condition_1 : Prop := universal_height_condition fun C D _ i _ _ s => ∀ τ : LocalModelCompatibility s, ∀ l ∈ τ.𝓛, ∀ (Γ : Type) [Group Γ] ρ ρ' (ϱ : Γ →* rational_transform_condition_1 D.n l), compatible_group_actions i ρ ρ' →
  LieStructureConstants ρ ϱ → let Γ₁ := (local_matrix_subgroup τ l).comap ((bounded_analytic_chart_of_prime (τ.v l)).comp ϱ); Γ₁.index ≠ 0 ∧ Γ₁.index ≤ C
def subfield_generation_condition_2 : Prop := local_section_map_property fun _ D _ _ _ _ _ τ _ C _ q₁ κ => ∀ l ∈ τ.𝓛, ∀ k ∈ bounded_linear_family D.L (exists_homogeneous_polynomial_over_algebra l) (l.1 ^ (C * q₁.factorization l))⁻¹,
  bounded_analytic_chart_of_prime (τ.v l) k ∈ local_matrix_subgroup τ l → ∀ k₁ ∈ G κ.D₁.L ℚ_[l], k₁.1 = κ.b.ext _ k.1 → k₁ ∈ κ.g.P l
def scalar_field_descent_condition : Prop := ∀ C₃ : ℕ, local_section_map_property fun k D _ i _ _ _ τ _ _ _ q₁ κ => ∃ 𝒢, (∀ R : Finset _, ↑R ⊆ κ.g.Adj_101 →
    (∀ q ∈ κ.g.Adj_101, ∃ q' ∈ R, q'⁻¹ * q ∈ κ.g.Γ.map exists_factorial_unit_threshold_of_std) → matrix_transform_compatible κ.g.Γ κ.M (κ.b.trdeg_of_independent_coordinate_polynomials R) 𝒢) ∧
  ∀ (Γ : Type) [Group Γ] ρ, SubmoduleLimitModel D ρ → (∀ l ∈ τ.𝓛, ∀ ϱ : Γ →* rational_transform_condition_1 D.n l, LieStructureConstants ρ ϱ →
      let Γ₁ := (local_matrix_subgroup τ l).comap ((bounded_analytic_chart_of_prime (τ.v l)).comp ϱ); Γ₁.index ≠ 0 ∧ Γ₁.index ≤ C₃) → ∃ Γ₁ : Subgroup Γ, Γ₁.index ≠ 0 ∧
    Γ₁.index ≤ (q₁ * i.N.divisors.card) ^ k ∧ ∀ g ∈ Γ₁, (ρ g (κ.M ^ 3)).map (Int.cast : ℤ → ZMod (κ.M ^ 3)) ∈ 𝒢
def signed_level_valuation_size : Prop := derivation_tower_condition fun {_ D₁ _ _ q} b => ∀ Γ (M n : ℕ) (R : Finset (growth_subalgebra D₁.n)) (X : ℝ), D₁.n ≤ n → Sig_100 D₁ Γ M →
  (∀ a ∈ R, a ∈ Q D₁ ∧ polynomial_ideal_point_set_condition M a.1) → 2 ≤ X → q ≤ X → Real.log M ≤ X → Real.log R.card ≤ X → valuation_size_condition Γ M (b.trdeg_of_independent_coordinate_polynomials R) n X

def power_series_lift_of_generators (D : IsHypersurfacePresentation) (x : complex_coordinate_condition D.n ℝ) (g : growth_subalgebra D.n) : ℝ := (affine_map_intertwines D.L x * bifiltration_and_deriv_compatibility_of_over g⁻¹.1 * affine_map_intertwines D.L x * bifiltration_and_deriv_compatibility_of_over g.1).trace
def polynomial_atlas_prime_condition : Prop := ∀ (D : IsHypersurfacePresentation) (g : growth_subalgebra D.n) (π π₀ θ : transform_compatible D.n ℂ), ∀ x ∈ D.X, SurjectiveParabolicLieEndomorphism D.L g.1 → θ = (affine_map_intertwines D.L x).map (↑) →
  (∀ a ∈ [π, π₀], a * a = a ∧ aᴴ * scaled_mul_mem_filtration D.L ℂ = scaled_mul_mem_filtration D.L ℂ * a ∧ (θ * a = a ∨ θ * a = -a)) →
  let ξ := (π * com_124 g.1 * π₀ * com_124 g⁻¹.1).trace; ‖ξ‖ ≤ power_series_lift_of_generators D x g ∧ (ξ = 0 → π * com_124 g.1 * π₀ = 0)
def polynomial_method_hypothesis_1 : Prop := ∀ n, ∃ c : ℕ, ∀ D : IsHypersurfacePresentation, D.n ≤ n → ∀ y ∈ D.X, ∀ g : growth_subalgebra D.n, D.Hom D g.1 →
  (quadratic_forms_eq_sum_embeddings D y (aeval_eq_zero_iff_of_prime_relation g.1 y - y) ≤ 1 → ∀ j ≤ n, power_series_lift_of_generators D y (g ^ j) ≤ c) ∧ ∀ Z : ℕ, g ∈ (D.norm_kronecker_eq_mul 3).map exists_factorial_unit_threshold_of_std →
    (Z + (scaled_mul_mem_filtration D.L ℤ).det.natAbs + 2) ^ c * quadratic_forms_eq_sum_embeddings D y (aeval_eq_zero_iff_of_prime_relation g.1 y - y) < 1 → ∃ a, IsNilpotent (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)) ∧
      ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) ∈ Submodule.span ℚ {A | ∃ j ≤ n, A = (g ^ j).1} ∧ Z * quadratic_forms_eq_sum_embeddings D y (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)) < 1 ∧ (a = 0 → g = 1)
section
variable {D D' : IsHypersurfacePresentation} {i : GeneratedFunctionAlgebra D D'} {c q c₁ C C' q₁ : ℕ} {s : AbelianUniformizationData_1 i c q} {τ : LocalModelCompatibility s} (κ : IntegralHypersurfaceExtension τ c₁ C C' q₁)
def IntegralHypersurfaceExtension.x' : complex_coordinate_condition κ.D₁.n ℝ := aeval_eq_zero_iff_of_prime_relation (finite_type_countable_fibre_relations ℚ κ.b.ι) i.x'
def IntegralHypersurfaceExtension.PeriodUniformization (q₂ : ℕ) (a : growth_subalgebra κ.D₁.n) : Prop := a ∈ Q κ.D₁ ∧ 0 < q₂ ∧ ∀ l : IntegralFieldRealization, (l ∉ τ.𝓛 → has_normalized_inverse_data (exists_homogeneous_polynomial_over_algebra l) ‖(q₂ : ℚ_[l])‖⁻¹ (admissible_polynomial_family_estimate l a)) ∧
  (l ∈ τ.𝓛 → ∃ k ∈ κ.g.P l, (k * κ.g.t l)⁻¹ * admissible_polynomial_family_estimate l a ∈ κ.g.K' l)
def IntegralHypersurfaceExtension.has_bounded_polynomial_representation (A : transform_compatible κ.D₁.n ℚ) : Prop := ∀ j, ad D.L ℂ (s.R'.z j) * i.e ≠ 0 → ∀ a ∈ exists_uniform_bound_of_small_sq_integral i.h_arg_1795,
  (s.R'.π j * κ.b.J' * com_124 A * κ.b.J) *ᵥ a = 0
end
def number_field_subextension_condition : Prop := local_section_map_property fun k D _ i _ _ s τ _ _ _ q₁ κ => ∀ q₂ a a', κ.PeriodUniformization q₂ a → κ.PeriodUniformization q₂ a' → ∀ j, s.R'.z j ∈ lo D.L (-τ.hw) (-1) →
  ∀ l ∈ τ.𝓛, ∀ σ : ℂ ≃+* ℂ, let ξ := (τ.v l).ν (σ (s.R'.π j * κ.b.J' * com_124 (a * a'⁻¹).1 * κ.b.J * (1 - ∑ j, s.R'.π j) * κ.b.J' *
      com_124 (a * a'⁻¹)⁻¹.1 * κ.b.J).trace * q₁ ^ k)
    ξ ≤ l.1 ^ (8 * τ.a l) ∧ ((¬ ∃ ρ, (τ.v l).DirectSumDecomposition ρ ∧ characters_agree_on_domain i.F σ ρ) → ξ ≤ 1 ∧
      (characters_agree_on_domain (s.L ⊔ s.L') σ (.refl ℂ) → ξ ≤ max (τ.r l) (l.1 ^ τ.a l)⁻¹))
def complex_transform_relation : Prop := local_section_map_property fun k _ _ i c _ _ τ _ _ _ q₁ κ => 20 * c ^ 6 ≤ Module.finrank ℚ i.F → ∀ (q₂ H : ℕ) a a', κ.PeriodUniformization q₂ a → κ.PeriodUniformization q₂ a' →
  power_series_lift_of_generators κ.D₁ κ.x' (a * a'⁻¹) ≤ H → (q₁ + q₂ + H) ^ k < τ.N → κ.has_bounded_polynomial_representation (a * a'⁻¹).1
def matrix_action_bound : Prop := local_section_map_property fun k _ _ i _ _ _ _ _ _ _ _ κ => ∀ N : ℕ, 0 < N →
  {A | ∃ d ∈ Q κ.D₁, polynomial_ideal_point_set_condition N d.1 ∧ κ.has_bounded_polynomial_representation d.1 ∧ A = com_124 d⁻¹.1 * κ.b.J * i.e}.encard ≤ ((2 * N.divisors.card) ^ k : ℕ)
def scalar_extension_condition_1 : Prop := local_section_map_property fun k _ _ _ _ _ _ _ _ _ _ q₁ κ => ∀ (q₂ : ℕ) a y y', κ.PeriodUniformization q₂ a → y' = a.1 *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero y →
  IsNilpotent (ad κ.D₁.L ℚ y') → κ.has_bounded_polynomial_representation (ad κ.D₁.L ℚ y') → (q₁ + q₂) ^ k * quadratic_forms_eq_sum_embeddings κ.D₁ κ.x' (cartier_operator_of_perfect_field y') < 1 → y = 0
def local_coordinate_bound_of_large_subset : Prop := local_section_map_property fun k _ _ i c _ _ τ _ _ _ q₁ κ => 20 * c ^ 6 ≤ Module.finrank ℚ i.F → ∀ (E Z r : ℕ) (R R' : Finset _), R' ⊆ R →
  κ.g.FilteredValuationUnit R' → (q₁ + E) ^ k < τ.N → (q₁ + E) ^ k ≤ Z → r * ((q₁ + E) * i.N.divisors.card) ^ k ≤ R'.card →
  exists_large_orbit_image_subset κ.g.Γ κ.M (κ.b.trdeg_of_independent_coordinate_polynomials R) i.p i.p' E Z r i.x'
def arithmetic_polynomial_hypothesis_2 : Prop := ∀ S, polynomial_differentiation_condition_1.even_theta_size_condition S → hypersurface_size_condition_2 → sized_field_extension_condition → sized_field_height_bound → scale_step_realization → scalar_field_extension_condition → signed_level_valuation_size → hypersurface_field_condition_1 → scalar_field_descent_condition → local_coordinate_bound_of_large_subset → polynomial_scale_condition → bounded_hypersurface_condition_2
end finite_scale_index.finitary_prime_condition
