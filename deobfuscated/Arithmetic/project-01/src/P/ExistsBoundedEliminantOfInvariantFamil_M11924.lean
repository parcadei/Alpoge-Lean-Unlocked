import P.CompatibleLevelOperators_M30598
import P.IteratedIdealBounds_M43741
import P.ExistsNonzeroMinorAndLargerVanish_M35146

set_option autoImplicit false
noncomputable section
namespace Ana_100.V
open MvPolynomial Filter Topology Classical DynamicalSetting_1 Ana_100.A
open Function (Bijective)
open Complex (exp)
open Module (finrank)

def differential_regularity : Prop := ∀ g (q : (Fin g → ℂ) → ℝ), admissible_support_index q → (∀ q' (c c' : ℝ), admissible_support_index q' → admissible_support_index fun z => q z + c * q' z + c') ∧ Continuous q ∧
  (∀ φ : (Fin g → ℂ) →ₗ[ℂ] Fin g → ℂ, admissible_support_index (q ∘ φ)) ∧ (∀ (s : ℝ) v, mem_weight_subgroup_of_block_diagonal q (s • v) = s ^ 2 * mem_weight_subgroup_of_block_diagonal q v) ∧ (∀ b : AnalyticParametrization g, (∀ l z, q (z + b l) = q z) → ∀ z, q z = q 0) ∧
  ∀ z v, ∃ a c : ℝ, ∀ s : ℝ, q (z + s • v) = q z + s * a + s ^ 2 * c
def smooth_period_condition : Prop := ∀ g b β, ∀ η ∈ EvenAutomorphicFunctionConditions (g := g) b β, η ≠ 0 → ∃ q, admissible_support_index q ∧ (∀ l z, q (z + b l) = q z + (β l z).re) ∧ (∀ v, 0 ≤ mem_weight_subgroup_of_block_diagonal q v) ∧
  ∀ v, mem_weight_subgroup_of_block_diagonal q v = 0 → ∃ (a : (Fin g → ℂ) →ᵃ[ℂ] ℂ) (c : ℂ), (∀ η' ∈ EvenAutomorphicFunctionConditions b β, ∀ z (s : ℂ), η' (z + s • v) = exp (s * a z + c * s ^ 2) * η' z) ∧
    ∀ z (s : ℂ), (s * a z + c * s ^ 2).re = q (z + s • v) - q z
theorem exists_sign_labeling (h : smooth_period_condition) : lattice_affine_shift_membership_iff := fun g b β η m n => (h g b β η m n).imp fun _ ⟨a, b, c, d⟩ => ⟨a, b, c, fun v e => (d v e).imp fun _ => .imp fun _ => And.left⟩
def automorphic_log_norm_vanishing_condition : Prop := ∀ g b β, ∀ η ∈ EvenAutomorphicFunctionConditions (g := g) b β, (∀ z, η z ≠ 0) → admissible_support_index (fun z => Real.log ‖η z‖) ∧ ∀ v, mem_weight_subgroup_of_block_diagonal (fun z => Real.log ‖η z‖) v = 0
def continuous_differential_condition : Prop := affine_embedding_principle fun E _ _ _ => ∀ (ι : Type) [Fintype ι] (h : E → ι → ℂ) (Q : Polynomial (PadicComplexValuation ι)) (W : ℕ → E → ℂ), Differentiable ℂ h → (∀ i, Differentiable ℂ (W i)) →
  (∃ x, Q.map (eval (h x)) ≠ 0) → (∀ i x, Q.eval₂ (eval (h x)) (W i x) = 0) → ∃ i i', i < i' ∧ W i = W i'
def coordinate_transform_condition {t : ℕ} (n : ℕ) (s : Fin t → ℂ) : Prop := ∀ j, exp (n * s j) = 1

section hom
variable {M D : ℕ} {θ : ProjectiveEndomorphismData ℂ M D} {B : Set (Fin (M + 1) → ℂ)} (H : Homogeneous_1 θ B)
abbrev V := Fin H.g → ℂ
abbrev U := Fin H.t → ℂ
def period_lattice (l : V H) (a : V H → U H) : Prop := ∀ z u, ∃ c : ℂ, H.Φ (z + l, u + a z) = c • H.Φ (z, u)
def ZeroFreePolydisc (l : V H) (a : V H → U H) (b : V H → ℂ) : Prop := ∀ z u, H.Φ (z + l, u + a z) = exp (b z) • H.Φ (z, u)
def OrderedFamilyIso (p : V H × U H) : Prop := ∀ᶠ p' in 𝓝 p, (∃ c : ℂ, H.Φ p' = c • H.Φ p) → p' = p
def EventuallyRingHom (p : V H × U H) : V H × U H := (H.φ p.1, (D : ℂ) • p.2)
def subspace_weight (p : V H × (Option (Fin H.t) → ℂ)) : Fin (M + 1) → ℂ := exp (p.2 none) • H.Φ (p.1, p.2 ∘ some)
def exists_bounded_eliminant_of_invariant_family (i : Fin (M + 1)) (o : Option (Fin H.t)) : ℤ := o.elim 1 (H.χ i)
def ArithmeticProjectorData (z : V H) : Prop := ∃ n : ℕ, 0 < n ∧ n • z ∈ exists_kernel_vector_or_bounded_multiplier H
variable (q : V H → ℝ) (κ : V H → Fin H.t → ℝ)
def real_coordinate (i : Fin (M + 1)) (z : V H) : ℝ := q z - ∑ j, H.χ i j * κ z j
def eventually_zero_of_wronskian_eq_zero : Prop := admissible_support_index q ∧ (∀ j, admissible_support_index (κ · j)) ∧ (∀ l ∈ exists_kernel_vector_or_bounded_multiplier H, ∀ (a : V H →ᵃ[ℂ] U H) (b : V H →ᵃ[ℂ] ℂ), ZeroFreePolydisc H l a b → ∀ z, q (z + l) = q z + (b z).re ∧ ∀ j, κ (z + l) j = κ z j + (a z j).re) ∧
  (∀ i, H.ϑ i ≠ 0 → ∀ v, 0 ≤ mem_weight_subgroup_of_block_diagonal (real_coordinate H q κ i) v) ∧ ∀ v ≠ 0, ∃ i, H.ϑ i ≠ 0 ∧ 0 < mem_weight_subgroup_of_block_diagonal (real_coordinate H q κ i) v
def singleton_height_bound_iff : Prop := eventually_zero_of_wronskian_eq_zero H q κ ∧ (∀ z, κ (H.φ z) = (D : ℝ) • κ z) ∧ (∀ v, mem_weight_subgroup_of_block_diagonal q (H.φ v) = D * mem_weight_subgroup_of_block_diagonal q v) ∧
  ∀ z u, ∃ c : ℂ, θ.cont_diff_at_complex_linear_apply (H.Φ (z, u)) = c • H.Φ (EventuallyRingHom H (z, u)) ∧ ‖c‖ = Real.exp (D * q z - q (H.φ z))
variable (S : Set (Fin (M + 1) → ℂ)) (p₀ : V H × U H) (L : Submodule ℂ (V H × U H))
def Gal_100 : Prop := H.Φ p₀ ∈ θ.card_le_degree_pow ∧ ProperIntegralVariety S ∧ (∀ v ∈ L, H.Φ (p₀ + v) ∈ S) ∧ point_set_relation {x | ∃ v ∈ L, ∃ c : ℂ, x = c • H.Φ (p₀ + v)} S ∧ dim S = finrank ℂ L + 1
def linear_projection_condition (L' : Submodule ℂ (V H)) (σ : V H →ₗ[ℂ] U H) {r : ℕ} (N : ℕ) (n m : Fin r → Fin H.t → ℤ) : Prop := 0 < N ∧ (∀ k k', ∑ j, n k j * m k' j = if k = k' then (N : ℤ) else 0) ∧
  (∀ z u, (z, u) ∈ L ↔ z ∈ L' ∧ ∀ k, ∑ j, n k j * (u - σ z) j = 0) ∧ finrank ℂ L + r = finrank ℂ L' + H.t
end hom

def hypersurface_family_eq_and_minimal : Prop := ∀ M (T : Set (Fin (M + 1) → ℂ)), hypersurface_coefficient_family T = IsSymplecticLatticeComparison {x | ∃ y ∈ T, ∃ c : ℂ, x = exp c • y} \ {0} ∧ ∀ S, ProperIntegralVariety S → T ⊆ S → hypersurface_coefficient_family T ⊆ S
def smooth_continuity_condition_2 : Prop := homogeneous_family_principle fun {_ _ θ B} H => DifferentialValuationCut H.basis (exists_bounded_eliminant_of_invariant_family H) (subspace_weight H) ∧ Set.range (subspace_weight H) = {x | ∃ p, ∃ c : ℂ, c ≠ 0 ∧ x = c • H.Φ p} ∧ IsSymplecticLatticeComparison (Set.range (subspace_weight H)) = insert 0 B ∧
  dim (Set.range (subspace_weight H)) = H.g + H.t + 1 ∧ Differentiable ℂ H.Φ ∧ (∀ p, H.Φ p ≠ 0) ∧ (∀ l ∈ exists_kernel_vector_or_bounded_multiplier H, H.φ l ∈ exists_kernel_vector_or_bounded_multiplier H ∧ ∃ (a : V H →ᵃ[ℂ] U H) (b : V H →ᵃ[ℂ] ℂ), ZeroFreePolydisc H l a b) ∧
  (∀ s, coordinate_transform_condition 1 s → ZeroFreePolydisc H 0 (fun _ => s) 0) ∧ (∀ k p, ∃ c : ℂ, c ≠ 0 ∧ θ.cont_diff_at_complex_linear_apply^[k] (H.Φ p) = c • H.Φ ((EventuallyRingHom H)^[k] p)) ∧ ∀ x ∈ θ.card_le_degree_pow, ∀ c : ℂ, c • x ∈ θ.card_le_degree_pow
def homogeneous_family_bijective_dense_condition : Prop := homogeneous_family_principle fun H => (∃ p₀, (∀ᶠ p in 𝓝 p₀, OrderedFamilyIso H p) ∧ ∀ v (c : ℂ), fderiv ℂ H.Φ p₀ v = c • H.Φ p₀ → v = 0) ∧
  (∀ (w : U H) (c : ℂ), (∀ i, H.ϑ i ≠ 0 → ∑ j, H.χ i j * w j = c) → w = 0) ∧ Bijective H.φ ∧ Dense {z | ∀ i, H.ϑ i ≠ 0 → H.ϑ i z ≠ 0}
def continuous_derivative_condition_7 : Prop := analytic_differentiability_condition_5 → analytic_differential_condition_101 → analytic_period_property → smooth_continuity_condition_2 → homogeneous_family_bijective_dense_condition
def even_theta_relations_condition_5 : Prop := homogeneous_family_principle fun {_ D _ _} H => ∃ N > 0, ∀ l ∈ exists_kernel_vector_or_bounded_multiplier H, ∀ a : V H →ᵃ[ℂ] U H, period_lattice H l a → (∃ b : V H →ᵃ[ℂ] ℂ, ZeroFreePolydisc H l a b) ∧
  (∀ a' : V H →ᵃ[ℂ] U H, period_lattice H l a' → ∃ s, coordinate_transform_condition N s ∧ ∀ z, a' z = a z + s) ∧ ∃ a' : V H →ᵃ[ℂ] U H, period_lattice H (H.φ l) a' ∧ ∀ z, a' (H.φ z) = (D : ℂ) • a z
def differentiability_hypothesis : Prop := smooth_continuity_condition_2 → homogeneous_family_bijective_dense_condition → even_theta_relations_condition_5
def continuous_differential_bound : Prop := homogeneous_family_principle fun H => ∃ q κ, eventually_zero_of_wronskian_eq_zero H q κ
def differentiability_condition_23 : Prop := differential_regularity → smooth_period_condition → smooth_continuity_condition_2 → homogeneous_family_bijective_dense_condition → continuous_differential_bound
def exists_nonvanishing_differentiable_multiplier : Prop := homogeneous_family_principle fun {_ _ θ _} H => ∃ c : V H → ℂ, Differentiable ℂ c ∧ ∀ z, c z ≠ 0 ∧ ∀ u, θ.cont_diff_at_complex_linear_apply (H.Φ (z, u)) = c z • H.Φ (EventuallyRingHom H (z, u))
def continuous_derivative_condition_11 : Prop := smooth_continuity_condition_2 → homogeneous_family_bijective_dense_condition → exists_nonvanishing_differentiable_multiplier
def continuous_derivative_condition_6 : Prop := homogeneous_family_principle fun H => ∃ q κ, singleton_height_bound_iff H q κ
def local_differentiability_condition_5 : Prop := differential_regularity → automorphic_log_norm_vanishing_condition → smooth_continuity_condition_2 → even_theta_relations_condition_5 → continuous_differential_bound → exists_nonvanishing_differentiable_multiplier → continuous_derivative_condition_6
def differentiable_continuity_condition_4 : Prop := homogeneous_family_principle fun {_ D _ _} H => (∀ X : Set (V H), X.Nonempty → (∀ z ∈ X, ∀ l ∈ exists_kernel_vector_or_bounded_multiplier H, z + l ∈ X) → (∀ z, H.φ z ∈ X → z ∈ X) → Dense X) ∧
  (∀ m > 0, ∀ z, H.φ^[m] z = z → z = 0) ∧ ∀ z, H.φ z = (D : ℂ) • z → z = 0
def derivative_continuity_condition_3 : Prop := differential_regularity → homogeneous_family_bijective_dense_condition → continuous_derivative_condition_6 → differentiable_continuity_condition_4
def smooth_action_condition_1 : Prop := homogeneous_family_principle fun H => (∀ z (w : Fin H.t → ℝ) i, H.ϑ i ≠ 0 → ∃ i', H.ϑ i' z ≠ 0 ∧ ∑ j, H.χ i j * w j ≤ ∑ j, H.χ i' j * w j) ∧ ∀ p, has_normalized_inverse_data (exists_bounded_eliminant_of_invariant_family H) (subspace_weight H) (H.Φ p)
def differentiable_family_condition_3 : Prop := continuous_measure_bound_1 → smooth_continuity_condition_2 → homogeneous_family_bijective_dense_condition → exists_nonvanishing_differentiable_multiplier → differentiable_continuity_condition_4 → smooth_action_condition_1
def continuous_linearization_condition : Prop := continuous_measure_bound_1 → differential_regularity → smooth_continuity_condition_2 → homogeneous_family_bijective_dense_condition → continuous_derivative_condition_6 → smooth_action_condition_1 → exists_quadratic_coordinate_data
def eliminant_differential_continuity_condition : Prop := homogeneous_family_principle fun H => ∀ p, OrderedFamilyIso H p
def differential_bound_condition_3 : Prop := analytic_period_property → smooth_continuity_condition_2 → homogeneous_family_bijective_dense_condition → differentiable_continuity_condition_4 → eliminant_differential_continuity_condition
def differentiable_lattice_condition : Prop := hypersurface_family_eq_and_minimal → continuous_differential_condition_4 → analytic_estimate_condition → differential_estimate_1 → analytic_lattice_property → smooth_continuity_condition_2 → eliminant_differential_continuity_condition → weierstrass_rational_function_3
def continuous_derivative_condition_16 : Prop := homogeneous_family_principle fun H => ∀ p₀, ∃ F : Set (V H × U H), F.Finite ∧ ∀ z u (c : ℂ), H.Φ (z, u) = c • H.Φ p₀ →
  ∃ l ∈ exists_kernel_vector_or_bounded_multiplier H, ∃ a : V H →ᵃ[ℂ] U H, period_lattice H l a ∧ (z + l, u + a z) ∈ F
def uniform_differentiability_condition_1 : Prop := minor_vanishing_differential_condition → smooth_continuity_condition_2 → smooth_action_condition_1 → eliminant_differential_continuity_condition → continuous_derivative_condition_16
def bilinear_period_lattice_decomposition : Prop := homogeneous_family_principle fun H => ∃ (β : V H →ₗ[ℝ] V H →ₗ[ℝ] U H) (ℓ : V H →ₗ[ℝ] U H) (A : V H →ₗ[ℝ] V H →ₗ[ℂ] U H), ∀ l ∈ exists_kernel_vector_or_bounded_multiplier H,
  period_lattice H l (fun z => A l z + (β l l + ℓ l)) ∧ ∀ l' ∈ exists_kernel_vector_or_bounded_multiplier H, period_lattice H 0 fun _ => β l l' + β l' l - A l l'
def derivative_extension_condition : Prop := smooth_continuity_condition_2 → bilinear_period_lattice_decomposition
def period_lattice_shift_condition : Prop := homogeneous_family_principle fun {_ D _ _} H => ∃ α : V H → U H, (∀ j, admissible_support_index (fun z => (α z j).re) ∧ admissible_support_index fun z => (α z j).im) ∧ α 0 = 0 ∧
  (∀ l ∈ exists_kernel_vector_or_bounded_multiplier H, ∃ a : V H →ₗ[ℂ] U H, (∀ z u, ∃ c : ℂ, H.Φ (z + l, u + a z + α l) = c • H.Φ (z, u)) ∧
    (∀ j, IsOfFinOrder (exp ((α l - α (-l)) j))) ∧ ∀ l' ∈ exists_kernel_vector_or_bounded_multiplier H, ∀ j, IsOfFinOrder (exp ((α (l + l') - α l - α l' - a l') j))) ∧
  ∀ n > 0, ∃ N > 0, ∀ z, n • z ∈ exists_kernel_vector_or_bounded_multiplier H → coordinate_transform_condition N (α (H.φ z) - (D : ℂ) • α z) ∧ ∀ l ∈ exists_kernel_vector_or_bounded_multiplier H, ∀ a : V H →ᵃ[ℂ] U H, period_lattice H l a → coordinate_transform_condition N (α (z + l) - α z - a z)
def continuous_differential_condition_10 : Prop := exists_nsmul_of_injective_preserver → smooth_continuity_condition_2 → even_theta_relations_condition_5 → differentiable_continuity_condition_4 → bilinear_period_lattice_decomposition → period_lattice_shift_condition
def local_derivative_bound_condition : Prop := exists_nsmul_of_injective_preserver → smooth_continuity_condition_2 → homogeneous_family_bijective_dense_condition → differentiable_continuity_condition_4 → continuous_derivative_condition_16 → period_lattice_shift_condition → lattice_exponential_torsion_criterion
def differentiability_condition_6 : Prop := homogeneous_family_principle fun H => ∀ S p₀ L, Gal_100 H S p₀ L → ∃ L' σ r N, ∃ n m : Fin r → _, linear_projection_condition H L L' σ N n m
def differentiable_composition_condition : Prop := hypersurface_family_eq_and_minimal → continuous_differential_condition_4 → minor_analytic_derivative_condition → minor_analytic_derivative_condition_1 → smooth_continuity_condition_2 → weierstrass_rational_function_3 → differentiability_condition_6
def local_section_map_property (P : ∀ {M D : ℕ} {θ : ProjectiveEndomorphismData ℂ M D} {B : Set (Fin (M + 1) → ℂ)} (H : Homogeneous_1 θ B), V H × U H → Submodule ℂ (V H × U H) → Submodule ℂ (V H) →
    (V H →ₗ[ℂ] U H) → ∀ {r : ℕ}, (Fin r → Fin H.t → ℤ) → Prop) : Prop :=
  homogeneous_family_principle fun H => ∀ S p₀ L L' σ r N (n m : Fin r → _), Gal_100 H S p₀ L → linear_projection_condition H L L' σ N n m → P H p₀ L L' σ n
def differentiable_map_condition_3 : Prop := local_section_map_property fun H p₀ _ L' σ _ n => dim (hypersurface_coefficient_family ((H.Φ <| p₀ + ·) '' {v | v.1 ∈ L'})) ≤ finrank ℂ L' + H.t + 1 ∧
  ∀ k, is_dependent_over_set (fun x : L' × U H × ℂ => exp x.2.2 • H.Φ (p₀ + (x.1.1, x.2.1))) fun x => exp (∑ j, n k j * (x.2.1 - σ x.1) j)
def continuous_partial_derivatives_condition : Prop := hypersurface_family_eq_and_minimal → continuous_differential_condition_4 → analytic_lattice_property → smooth_continuity_condition_2 → weierstrass_rational_function_3 → differentiable_map_condition_3
def differential_continuity_condition_7 : Prop := homogeneous_family_principle fun H => ∀ p₀ (L' : Submodule ℂ (V H)), dim (hypersurface_coefficient_family ((H.Φ <| p₀ + ·) '' {v | v.1 ∈ L'})) ≤ finrank ℂ L' + H.t + 1 →
  L'.restrictScalars ℝ ≤ .span ℝ ((L' : Set _) ∩ exists_kernel_vector_or_bounded_multiplier H)
def derivative_limit_condition : Prop := hypersurface_family_eq_and_minimal → continuous_differential_condition_4 → analytic_differentiability_condition_5 → theta_valuation_condition → smooth_continuity_condition_2 → weierstrass_rational_function_3 → differential_continuity_condition_7
def analytic_valuation_criterion : Prop := local_section_map_property fun {_ _ θ _} H p₀ L L' _ _ _ => ∀ z ∈ L', ArithmeticProjectorData H z → ∃ u, (z, u) ∈ L ∧ ∀ s, ∀ N > 0, coordinate_transform_condition N s → H.Φ (p₀ + (z, u + s)) ∈ θ.card_le_degree_pow
def differential_compatibility_condition_5 : Prop := differential_regularity → continuous_differential_condition → smooth_continuity_condition_2 → lattice_exponential_torsion_criterion → differentiable_map_condition_3 → analytic_valuation_criterion
def continuous_derivative_estimate_1 : Prop := analytic_differentiability_condition_5 → smooth_continuity_condition_2 → differentiability_condition_6 → differentiable_map_condition_3 → differential_continuity_condition_7 → analytic_valuation_criterion → differential_continuity_condition_35
def differential_continuity_of_continuation : Prop := continuous_differential_condition_4 → polynomial_relation_condition_16 → analytic_differential_condition_101 → analytic_continuation_condition_3 → differential_continuity_condition_36
def differentiable_restriction_condition : Prop := minor_vanishing_differential_condition → analytic_continuation_condition_3 → smooth_continuity_condition_2 → continuous_differential_condition_3
def differential_regularity_condition_2 : Prop := intermediate_field_continuity → analytic_period_property → minor_analytic_differential_bound → number_field_polynomial_condition_47 → minor_analytic_regularity_condition → analytic_derivative_estimate → differential_continuity_condition_35 → continuous_subfield_condition_2

theorem all (group_preserves_bilinear_form : intermediate_field_continuity) (dom : local_conjugate_weight_compatibility) (determinant_equations_of_frame : continuous_measure_bound_1) (rat : theta_valuation_condition) (conn : Z.cocharacter_continuation_condition) (dim : continuous_differential_condition_4) (det_pow_mul_prod_det_eq : analytic_differentiability_condition_5) (fact : analytic_differentiability_condition_5 → analytic_estimate_condition) (graded_domain_degree_bound : analytic_differentiability_condition_5 → continuous_differential_condition_4 → differential_estimate_1) (h_loc_17727 : analytic_differentiability_condition_5 → continuous_differential_condition_4 → analytic_lattice_property)
    (exists_unique_adic_variable_lift : Z.cocharacter_continuity_condition) (exists_finite_valuation_neighborhood : Z.cocharacter_continuity_condition → intermediate_field_valuation_bound_7) (frobenius_semilinear_generation : polynomial_relation_condition_16)
    (homogeneous_span_bound_of_nullstellensatz : analytic_differential_relation_1) (thm : analytic_differentiability_condition_32) (h_arg_240 : analytic_differentiability_condition_5 → analytic_derivative_compatibility_1) (homogeneous_dehomogenization_bound : minor_vanishing_differential_condition) (analytic_immersion_algebraic_dependence : analytic_derivative_condition_18) (exists_common_integral_basis : exists_nsmul_of_injective_preserver) (h_arg_13371 : minor_analytic_derivative_condition) (char : minor_analytic_derivative_condition_1) (h_integrable_47 : analytic_period_property) (core : bounded_hypersurface_condition_2) (isi_100 : matrix_descent_1) (g_of_lefschetz_and_symmetric_operators : polynomial_pair_relation)
    (h_arg_13860 : analytic_extension_condition_43) (val_period_multiple : intermediate_field_continuity → minor_analytic_differentiability_condition) (coordinate_eq_zero_of_single_mem_span : analytic_differential_bound_7) (derivation_height_gap_bound : intermediate_field_continuity → bounded_hypersurface_condition_2 → minor_analytic_differential_bound) (vanishing_of_homogeneous_saturation : intermediate_field_continuity → local_conjugate_weight_compatibility → number_field_polynomial_condition_47) (ideal_prime_bound_of_galois_estimate : analytic_differentiability_hypothesis_2) (exists_matrix_of_integral_pairing : analytic_regularity_condition) (quadratic_form_eq_neg_trace : differential_regularity) 
    (definable_formula_exists_arrays : differential_regularity → analytic_differentiability_condition_5 → smooth_period_condition) (triv : differential_regularity → smooth_period_condition → automorphic_log_norm_vanishing_condition) (root : analytic_differentiability_condition_5 → continuous_differential_condition)
    (zc : hypersurface_family_eq_and_minimal) (cone : polynomial_relation_condition_16 → continuous_differential_condition_4 → smooth_continuity_condition_2) (scalar_eq_zero_of_tangent_relation : continuous_derivative_condition_7) (grp : differentiability_hypothesis) (exists_definable_point : differentiability_condition_23) (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero : continuous_derivative_condition_11) (functional_vanishes_on_subspace : local_differentiability_condition_5) (smul_aeval_mul_prod_eq_sum : derivative_continuity_condition_3) (hz : differentiable_family_condition_3) (h_arg_2500 : continuous_linearization_condition) (scaled_ball_mean_le_integral : differential_bound_condition_3) (rk : differentiable_lattice_condition)
    (differential_condition_of_matrix_identities : uniform_differentiability_condition_1) (scaling_eq_zero_of_mul_vec_eq_zero : derivative_extension_condition) (finite_evaluation_model : continuous_differential_condition_10) (pre : local_derivative_bound_condition) (exists_compatible_valuation_family_1 : differentiable_composition_condition) (orthogonal_parity_of_theta_base : continuous_partial_derivatives_condition) (fiber_coordinate_result : derivative_limit_condition) (h_arg_726 : differential_compatibility_condition_5) (matrix_reduction_of_auxiliary_bounds : continuous_derivative_estimate_1) (analytic_condition_of_graded_generators : differential_continuity_of_continuation)
    (h_arg_11606 : differentiable_restriction_condition) (conv : differential_regularity_condition_2) : lattice_affine_shift_membership_iff ∧ exists_quadratic_coordinate_data ∧ weierstrass_rational_function_3 ∧ lattice_exponential_torsion_criterion ∧ differential_continuity_condition_35 ∧ continuous_subfield_condition_2 ∧ differential_continuity_condition_36 ∧ continuous_differential_condition_3 ∧ continuous_field_extension_condition_4 := by
  have fact := fact det_pow_mul_prod_det_eq
  have h_loc_17727 := h_loc_17727 det_pow_mul_prod_det_eq dim
  have definable_formula_exists_arrays := definable_formula_exists_arrays quadratic_form_eq_neg_trace det_pow_mul_prod_det_eq
  have cone := cone frobenius_semilinear_generation dim
  have thm := thm dim det_pow_mul_prod_det_eq fact homogeneous_span_bound_of_nullstellensatz
  have analytic_immersion_algebraic_dependence := analytic_immersion_algebraic_dependence dim det_pow_mul_prod_det_eq h_loc_17727 (exists_finite_valuation_neighborhood exists_unique_adic_variable_lift) thm (h_arg_240 det_pow_mul_prod_det_eq) homogeneous_dehomogenization_bound conn
  have scalar_eq_zero_of_tangent_relation := scalar_eq_zero_of_tangent_relation det_pow_mul_prod_det_eq thm h_integrable_47 cone
  have grp := grp cone scalar_eq_zero_of_tangent_relation
  have prime_dvd_of_deriv_eq_zero_of_residue_eq_zero := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero cone scalar_eq_zero_of_tangent_relation
  have functional_vanishes_on_subspace := functional_vanishes_on_subspace quadratic_form_eq_neg_trace (triv quadratic_form_eq_neg_trace definable_formula_exists_arrays) cone grp (exists_definable_point quadratic_form_eq_neg_trace definable_formula_exists_arrays cone scalar_eq_zero_of_tangent_relation) prime_dvd_of_deriv_eq_zero_of_residue_eq_zero
  have smul_aeval_mul_prod_eq_sum := smul_aeval_mul_prod_eq_sum quadratic_form_eq_neg_trace scalar_eq_zero_of_tangent_relation functional_vanishes_on_subspace
  have hz := hz determinant_equations_of_frame cone scalar_eq_zero_of_tangent_relation prime_dvd_of_deriv_eq_zero_of_residue_eq_zero smul_aeval_mul_prod_eq_sum
  have scaled_ball_mean_le_integral := scaled_ball_mean_le_integral h_integrable_47 cone scalar_eq_zero_of_tangent_relation smul_aeval_mul_prod_eq_sum
  have rk := rk zc dim fact (graded_domain_degree_bound det_pow_mul_prod_det_eq dim) h_loc_17727 cone scaled_ball_mean_le_integral
  have pre := pre exists_common_integral_basis cone scalar_eq_zero_of_tangent_relation smul_aeval_mul_prod_eq_sum (differential_condition_of_matrix_identities homogeneous_dehomogenization_bound cone hz scaled_ball_mean_le_integral) (finite_evaluation_model exists_common_integral_basis cone grp smul_aeval_mul_prod_eq_sum (scaling_eq_zero_of_mul_vec_eq_zero cone))
  have orthogonal_parity_of_theta_base := orthogonal_parity_of_theta_base zc dim h_loc_17727 cone rk
  have matrix_reduction_of_auxiliary_bounds := matrix_reduction_of_auxiliary_bounds det_pow_mul_prod_det_eq cone (exists_compatible_valuation_family_1 zc dim h_arg_13371 char cone rk) orthogonal_parity_of_theta_base (fiber_coordinate_result zc dim det_pow_mul_prod_det_eq rat cone rk) (h_arg_726 quadratic_form_eq_neg_trace (root det_pow_mul_prod_det_eq) cone pre orthogonal_parity_of_theta_base)
  exact ⟨exists_sign_labeling definable_formula_exists_arrays, h_arg_2500 determinant_equations_of_frame quadratic_form_eq_neg_trace cone scalar_eq_zero_of_tangent_relation functional_vanishes_on_subspace hz, rk, pre, matrix_reduction_of_auxiliary_bounds, 
    conv group_preserves_bilinear_form h_integrable_47 (derivation_height_gap_bound group_preserves_bilinear_form core) (vanishing_of_homogeneous_saturation group_preserves_bilinear_form dom) (h_arg_13860 group_preserves_bilinear_form dom isi_100 g_of_lefschetz_and_symmetric_operators) (coordinate_eq_zero_of_single_mem_span group_preserves_bilinear_form dom core (val_period_multiple group_preserves_bilinear_form)) matrix_reduction_of_auxiliary_bounds, analytic_condition_of_graded_generators dim frobenius_semilinear_generation thm analytic_immersion_algebraic_dependence,
    h_arg_11606 homogeneous_dehomogenization_bound analytic_immersion_algebraic_dependence cone, exists_matrix_of_integral_pairing ideal_prime_bound_of_galois_estimate⟩
end Ana_100.V
