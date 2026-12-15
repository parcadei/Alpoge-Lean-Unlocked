import P.RationalBoxApproximation_M64158
import P.SeparatingFormFamily_M30595

set_option autoImplicit false
noncomputable section
namespace Sym_100
open Matrix Complex differential_continuity_condition differential_continuity_condition.OrthogonalCoordinateConditions
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation GermExpressionBound Lie arithmeticAction_1 den is_compatible_complex_structure_1 exists_uniform_specialization_bounds exi_130 complex_of_rooted_direction_system toR exists_derivation_over_algebraic_extension SmallRangeSequence dyadic_quadratic_valuation_bound)
open finite_scale_index (IntegralLieBracket ad scaled_mul_mem_filtration homogeneous_system_of_integral_extension prime_quotient_substitution_relations mollify_support_and_fderiv DifferentialGeneratingSystem IntegralDifferentialBasis real_matrix_condition is_arithmetic_subgroup)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def hom_200 (τ : WittCoordinateLift g) : ℝ := 1 + ((complex_of_rooted_direction_system τ)ᵀ * complex_of_rooted_direction_system τ).trace
def affine_pullback_mem (𝔥 : Lie g) : Set (WittCoordinateLift g → ℂ) := {f | DifferentiablePointGerm (exists_uniform_specialization_bounds 𝔥) f ∧ ∃ (C : ℝ) (n : ℕ), ∀ τ ∈ exists_uniform_specialization_bounds 𝔥, ‖f τ‖ ≤ C * hom_200 τ ^ n}
def vanishes_on_lifts (𝔥 : Lie g) : Subgroup (GermExpressionBound g) := Subgroup.closure {δ | NormalizedWeightCoordinates 𝔥 (graph_coordinates δ)}
section
variable (𝔥 : Lie g) {G : Type} [Group G] (a : G → WittCoordinateLift g → WittCoordinateLift g) (j : G → WittCoordinateLift g → ℂ) (ν : WittCoordinateLift g → ℝ)
def bounded_lattice_pairs_of_mem : Prop := ∃ G₀ : Subgroup G, G₀.FiniteIndex ∧ ∀ γ ∈ G₀, ∃ δ ∈ vanishes_on_lifts 𝔥, ∀ τ ∈ exists_uniform_specialization_bounds 𝔥, a γ τ = arithmeticAction_1 δ.1 τ
def polynomial_ideal_point_set_condition : Prop := ∃ Λ : Subgroup (vanishes_on_lifts 𝔥), Λ.FiniteIndex ∧ ∀ δ ∈ Λ, ∃ γ, ∀ τ ∈ exists_uniform_specialization_bounds 𝔥, a γ τ = arithmeticAction_1 δ.1.1 τ
def NilpotentPeriodMap : Prop := ∃ (C : ℝ) (n : ℕ), 0 < n ∧ ∀ τ ∈ exists_uniform_specialization_bounds 𝔥, 0 < ν τ ∧ 1 ≤ C * ν τ * hom_200 τ ^ n ∧ ν τ ^ n * hom_200 τ ≤ C
structure ModularDivisibilityData : Prop where
  sp : SiegelGeometry.upper_half_plane_condition_1 𝔥
  ne : (exists_uniform_specialization_bounds 𝔥).Nonempty
  mul : ∀ τ ∈ exists_uniform_specialization_bounds 𝔥, a 1 τ = τ ∧ ∀ γ, a γ τ ∈ exists_uniform_specialization_bounds 𝔥 ∧
    ∀ δ, a (δ * γ) τ = a δ (a γ τ) ∧ j (δ * γ) τ = j δ (a γ τ) * j γ τ
  integral_of_derivation_valuation_bounds : ∀ γ, DifferentiablePointGerm (exists_uniform_specialization_bounds 𝔥) (j γ) ∧ ∀ p q, DifferentiablePointGerm (exists_uniform_specialization_bounds 𝔥) fun τ => a γ τ p q
  rat : ∀ γ, ∃ (φ : 𝔥 ≃ₗ⁅ℚ⁆ 𝔥) (ψ : upper_half_plane_relation g ℝ →ₗ[ℝ] upper_half_plane_relation g ℝ), (∀ A : 𝔥, ψ (toR A.1) = toR (φ A).1) ∧
    ∀ τ ∈ exists_uniform_specialization_bounds 𝔥, complex_of_rooted_direction_system (a γ τ) = ψ (complex_of_rooted_direction_system τ)
  exists_universal_support_polynomial : ∀ γ, ∀ τ ∈ exists_uniform_specialization_bounds 𝔥, ‖j γ τ‖ ^ 2 * ν (a γ τ) = ν τ
  nu : NilpotentPeriodMap 𝔥 ν
  ker : {γ | ∀ τ ∈ exists_uniform_specialization_bounds 𝔥, a γ τ = τ}.Finite
  up : bounded_lattice_pairs_of_mem 𝔥 a
def automorphic_forms_2 (Γ : Subgroup G) : Set (WittCoordinateLift g → ℂ) := {f | ∃ k : ℕ, DifferentiablePointGerm (exists_uniform_specialization_bounds 𝔥) f ∧
  (∀ γ ∈ Γ, ∀ τ ∈ exists_uniform_specialization_bounds 𝔥, f (a γ τ) = j γ τ ^ k * f τ) ∧ ∃ C : ℝ, ∀ τ ∈ exists_uniform_specialization_bounds 𝔥, ‖f τ‖ ^ 2 * ν τ ^ k ≤ C}
end

def analytic_derivative_criterion : Prop := ∀ g (𝔥 : Lie g) τ₀, SmallRangeSequence 𝔥 τ₀ → (∀ f, DifferentiablePointGerm (exists_uniform_specialization_bounds 𝔥) f →
    AnalyticOn ℂ (fun τ : Fin g → Fin g → ℂ => f (Matrix.of τ)) {τ | Matrix.of τ ∈ exists_uniform_specialization_bounds 𝔥}) ∧
  ∀ (ι : Type) (f : ι → WittCoordinateLift g → ℂ), (∀ i, DifferentiablePointGerm (exists_uniform_specialization_bounds 𝔥) (f i)) →
    (∀ R : ℝ, ∃ u : ι → ℝ, Summable u ∧ ∀ i, ∀ τ ∈ exists_uniform_specialization_bounds 𝔥, hom_200 τ ≤ R → ‖f i τ‖ ≤ u i) →
      DifferentiablePointGerm (exists_uniform_specialization_bounds 𝔥) fun τ => ∑' i, f i τ
def analytic_differential_condition_15 : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → WittCoordinateLift g → WittCoordinateLift g) j ν, ModularDivisibilityData 𝔥 a j ν → ∀ Γ W,
  Closed_1 (exists_uniform_specialization_bounds 𝔥) (automorphic_forms_2 𝔥 a j ν Γ) W ↔ Closed_1 (exists_uniform_specialization_bounds 𝔥) (affine_pullback_mem 𝔥) W ∧ exists_nsmul_mem_lattice_span a Γ W = W
def analytic_derivative_condition_26 : Prop := analytic_derivative_criterion → analytic_differential_condition_15
def analytic_matrix_condition_5 : Prop := ∀ g (𝔥 : Lie g) τ₀, SmallRangeSequence 𝔥 τ₀ →
  ApproximateRootTranslations 𝔥 (fun δ : vanishes_on_lifts 𝔥 => arithmeticAction_1 δ.1.1) (fun δ τ => (den δ.1.1 τ).det) 1 ∧ ∀ Γ W,
    Closed_1 (exists_uniform_specialization_bounds 𝔥) (filtered_piece_le_homogeneous_image 𝔥 (fun δ : vanishes_on_lifts 𝔥 => arithmeticAction_1 δ.1.1) (fun δ τ => (den δ.1.1 τ).det) 1 Γ) W ↔
      Closed_1 (exists_uniform_specialization_bounds 𝔥) (affine_pullback_mem 𝔥) W ∧ exists_nsmul_mem_lattice_span (fun δ : vanishes_on_lifts 𝔥 => arithmeticAction_1 δ.1.1) Γ W = W
def analytic_matrix_bound_of_iteration : Prop := complex_tuple_arithmetic_condition → analytic_differential_condition_15 → analytic_matrix_condition_5
def ControlledDifferentialFactorization : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → WittCoordinateLift g → WittCoordinateLift g) j w, ApproximateRootTranslations 𝔥 a j w →
  ∀ Λ : Subgroup G, Λ.FiniteIndex → SiegelGeometry.F.NoetherianHeightHypotheses (exists_uniform_specialization_bounds 𝔥) (filtered_piece_le_homogeneous_image 𝔥 a j w Λ) ∧ ∀ τ ∈ exists_uniform_specialization_bounds 𝔥,
    SmallParameterValuation (exists_uniform_specialization_bounds 𝔥) (filtered_piece_le_homogeneous_image 𝔥 a j w Λ) (dyadic_derivation_condition 𝔥 a Λ) (fun p q => ∃ γ ∈ Λ, q = a γ p) (dyadic_quadratic_valuation_bound 𝔥 τ)
def extension_separator_and_filtration_conditions : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → WittCoordinateLift g → WittCoordinateLift g) j ν, ModularDivisibilityData 𝔥 a j ν → polynomial_ideal_point_set_condition 𝔥 a →
  ∀ τ ∈ exists_uniform_specialization_bounds 𝔥, SmallParameterValuation (exists_uniform_specialization_bounds 𝔥) (automorphic_forms_2 𝔥 a j ν ⊤) (dyadic_derivation_condition 𝔥 a ⊤) (fun p q => ∃ γ, q = a γ p) (dyadic_quadratic_valuation_bound 𝔥 τ)
def rational_witness_intermediate_field_matrix_cond : Prop := analytic_differential_condition_15 → analytic_matrix_condition_5 → ControlledDifferentialFactorization → extension_separator_and_filtration_conditions

namespace SeparatingFormFamily
variable {n m : ℕ} {L : IntegralLieBracket n} {J₀ : Fin n → ℝ} (c : SeparatingFormFamily L J₀ g m)
def lie_representation_of_adjoint_generation (R : Type) [Field R] (x : Fin n → R) : upper_half_plane_relation g R := ∑ i, x i • (c.ρ i).map (Rat.cast : ℚ → R)
def mul_vec_mem_ideal (x : Fin n → ℝ) : upper_half_plane_relation g ℝ := (2 : ℝ) • c.lie_representation_of_adjoint_generation ℝ x + ∑ k, c.t k • toR (c.z k)
def transfer_derivation_bounds : Lie g := LieSubalgebra.lieSpan ℚ _ (Set.range c.ρ ∪ Set.range c.z)
def LocalAutomorphismCompatibility (τ : WittCoordinateLift g) (x : Fin n → ℝ) : Prop := τ ∈ exists_uniform_specialization_bounds c.transfer_derivation_bounds ∧ SiegelGeometry.complex_of_rooted_direction_system τ = c.mul_vec_mem_ideal x
def AdmissibleSubobjectAction {Γ : Subgroup (GL (Fin n) ℤ)} (a : Γ → WittCoordinateLift g → WittCoordinateLift g) : Prop := ∀ γ τ x, c.LocalAutomorphismCompatibility τ x → c.LocalAutomorphismCompatibility (a γ τ) (finite_scale_index.arithmeticAction_1 γ.1 x)
end SeparatingFormFamily
def box_parametrization_principle (P : ∀ {g n m : ℕ} {L : IntegralLieBracket n} {J₀ : Fin n → ℝ}, SeparatingFormFamily L J₀ g m → Prop) : Prop :=
  ∀ g n m (L : IntegralLieBracket n) J₀ (c : SeparatingFormFamily L J₀ g m), J₀ ∈ homogeneous_system_of_integral_extension L → P c

def field_valuation_condition_2 : Prop := box_parametrization_principle fun {_ n m L J₀} c => SmallRangeSequence c.transfer_derivation_bounds c.τ₀ ∧ c.LocalAutomorphismCompatibility c.τ₀ J₀ ∧ mollify_support_and_fderiv L J₀ = dyadic_quadratic_valuation_bound c.transfer_derivation_bounds c.τ₀ ∧ (scaled_mul_mem_filtration L ℚ).det ≠ 0 ∧
  (∀ A, A ∈ c.transfer_derivation_bounds ↔ ∃ (x : Fin n → ℚ) (y : Fin m → ℚ), A = c.lie_representation_of_adjoint_generation ℚ x + ∑ k, y k • c.z k) ∧
  ∀ (R : Type) [Field R] [CharZero R], Function.Injective (c.lie_representation_of_adjoint_generation R) ∧ Function.Injective (ad L R) ∧ ∀ x y,
    c.lie_representation_of_adjoint_generation R (ad L R x *ᵥ y) = c.lie_representation_of_adjoint_generation R x * c.lie_representation_of_adjoint_generation R y - c.lie_representation_of_adjoint_generation R y * c.lie_representation_of_adjoint_generation R x ∧
    ad L R (ad L R x *ᵥ y) = ad L R x * ad L R y - ad L R y * ad L R x ∧
    x ⬝ᵥ scaled_mul_mem_filtration L R *ᵥ y = (ad L R x * ad L R y).trace ∧ (ad L R x)ᵀ * scaled_mul_mem_filtration L R + scaled_mul_mem_filtration L R * ad L R x = 0
def etale_solution_specialization_lift : Prop := box_parametrization_principle fun {_ _ _ L J₀} c => ∀ τ ∈ exists_uniform_specialization_bounds c.transfer_derivation_bounds, ∃ x ∈ prime_quotient_substitution_relations L J₀, c.LocalAutomorphismCompatibility τ x
def local_automorphism_compatibility_criterion : Prop := box_parametrization_principle fun {_ _ _ L J₀} c => ∀ x ∈ prime_quotient_substitution_relations L J₀, ∃ τ, c.LocalAutomorphismCompatibility τ x
def dehomogenization_coeff_spec_1 : Prop := box_parametrization_principle fun {g _ _ L J₀} c => ∃ (B : WittCoordinateLift g → DifferentialGeneratingSystem L J₀) (T : DifferentialGeneratingSystem L J₀ → Fin g → Fin g → ℂ) (d : DifferentialGeneratingSystem L J₀ → ℂ),
  (∀ p q, DifferentiablePointGerm (exists_uniform_specialization_bounds c.transfer_derivation_bounds) fun τ => B τ p q) ∧ AnalyticOn ℂ T {F | ∃ x, IntegralDifferentialBasis L J₀ x F} ∧
  AnalyticOn ℂ d {F | ∃ x, IntegralDifferentialBasis L J₀ x F} ∧ ∀ τ x, c.LocalAutomorphismCompatibility τ x → IntegralDifferentialBasis L J₀ x (B τ) ∧
    (of (B c.τ₀))ᴴ * scaled_mul_mem_filtration L ℂ * of (B τ) = (of (B c.τ₀))ᴴ * scaled_mul_mem_filtration L ℂ * of (B c.τ₀) ∧
    ∀ F, IntegralDifferentialBasis L J₀ x F → of (T F) = τ ∧ ∃ u : Matrix _ _ ℂ, u.det ≠ 0 ∧ of F = of (B τ) * u ∧ d F = u.det
def nilpotent_period_map_det_norm_criterion : Prop := box_parametrization_principle fun {g _ _ L J₀} c => ∀ B : WittCoordinateLift g → DifferentialGeneratingSystem L J₀, (∀ τ x, c.LocalAutomorphismCompatibility τ x → IntegralDifferentialBasis L J₀ x (B τ) ∧
    (of (B c.τ₀))ᴴ * scaled_mul_mem_filtration L ℂ * of (B τ) = (of (B c.τ₀))ᴴ * scaled_mul_mem_filtration L ℂ * of (B c.τ₀)) →
  NilpotentPeriodMap c.transfer_derivation_bounds fun τ => ‖((of (B τ))ᴴ * scaled_mul_mem_filtration L ℂ * of (B τ)).det‖
def analytic_matrix_condition_1 : Prop := box_parametrization_principle fun {g n _ L J₀} c => ∀ (Γ : Subgroup (GL (Fin n) ℤ)) (a : Γ → WittCoordinateLift g → WittCoordinateLift g),
  (∀ γ ∈ Γ, real_matrix_condition L J₀ γ) → c.AdmissibleSubobjectAction a → bounded_lattice_pairs_of_mem c.transfer_derivation_bounds a ∧ {γ | ∀ τ ∈ exists_uniform_specialization_bounds c.transfer_derivation_bounds, a γ τ = τ}.Finite
def intermediate_field_ideal_condition_3 : Prop := box_parametrization_principle fun {g n _ L J₀} c => ∀ (Γ : Subgroup (GL (Fin n) ℤ)) (a : Γ → WittCoordinateLift g → WittCoordinateLift g),
  is_arithmetic_subgroup L J₀ Γ → c.AdmissibleSubobjectAction a → polynomial_ideal_point_set_condition c.transfer_derivation_bounds a
def extension_valuation_hypothesis : Prop := box_parametrization_principle fun {g n _ L J₀} c => (∀ U : Submodule ℚ (Fin n → ℚ), (∀ x ∈ U, ∀ y ∈ U, ad L ℚ x *ᵥ y ∈ U) →
    ∃ 𝔨 ≤ c.transfer_derivation_bounds, ∀ τ x, c.LocalAutomorphismCompatibility τ x → (τ ∈ exists_uniform_specialization_bounds 𝔨 ↔ x ∈ finite_scale_index.exists_uniform_specialization_bounds L J₀ U)) ∧
  (∀ 𝔨 ≤ c.transfer_derivation_bounds, (exists_uniform_specialization_bounds 𝔨).Nonempty → ∃ U : Submodule ℚ (Fin n → ℚ), (∀ x ∈ U, ∀ y ∈ U, ad L ℚ x *ᵥ y ∈ U) ∧
    ∀ τ x, c.LocalAutomorphismCompatibility τ x → (τ ∈ exists_uniform_specialization_bounds 𝔨 ↔ x ∈ finite_scale_index.exists_uniform_specialization_bounds L J₀ U)) ∧
  ∀ γ, real_matrix_condition L J₀ γ → ∃ (φ : c.transfer_derivation_bounds ≃ₗ⁅ℚ⁆ c.transfer_derivation_bounds) (ψ : upper_half_plane_relation g ℝ →ₗ[ℝ] upper_half_plane_relation g ℝ), (∀ A : c.transfer_derivation_bounds, ψ (toR A.1) = toR (φ A).1) ∧
    ∀ x, c.mul_vec_mem_ideal (finite_scale_index.arithmeticAction_1 γ x) = ψ (c.mul_vec_mem_ideal x)
def analytic_matrix_condition_25 : Prop := analytic_derivative_criterion → extension_separator_and_filtration_conditions → field_valuation_condition_2 → etale_solution_specialization_lift → local_automorphism_compatibility_criterion → dehomogenization_coeff_spec_1 → nilpotent_period_map_det_norm_criterion → analytic_matrix_condition_1 → intermediate_field_ideal_condition_3 → extension_valuation_hypothesis → matrix_differential_hypothesis_1

end Sym_100
