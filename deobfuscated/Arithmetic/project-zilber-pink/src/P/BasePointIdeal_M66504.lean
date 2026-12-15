import P.BlockDiagonalAdjoint_M76958
import P.ExistsBoundedRationalWitness_M26497

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.U
open finite_scale_index finite_scale_index.IsHypersurfacePresentation MvPolynomial
open PolynomialMatrix_4 (is_relative_polynomial_zero_locus)

def degree_growth_of_unit_ratios : Prop := ∀ F, EffectiveMatrixTransfer F → ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) R, HeightGrowthBounds D R → UnitRatioConditions C → polynomial_vanishing_on_lower_defect_sets D (C.θ 3) fun d => mem_succ_of_bounded_iteration F (d + R)
def auxiliary_polynomial_criterion : Prop := auxiliary_coefficient_polynomial → combined_theta_image_and_orbit_condition → polynomial_identity_condition_1 → arithmetic_family_specialization_condition → PolynomialMethods.F.field_matrix_condition → PolynomialMethods.F.projective_image_growth_condition_1 → degree_growth_of_unit_ratios
def uniform_genus_of_coordinate_control : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) b (c : ℕ → ℕ) (r : ℕ) (θ' : Fin r → DifferentialGeneratingSystem D.L D.y₀ → ℂ) ζ a, ContainsSpecialLinear_1 b → NormalizedWeightCoordinates C 3 b → a ≤ b → Monotone c →
  ProjectiveImageCriterion D.L D.y₀ θ' 3 b ζ → PolynomialMethods.F.CompatibleLevelOperators D (C.θ 3) θ' ζ a → (∀ δ V, is_relative_polynomial_zero_locus D.X (C.θ 3) Set.univ δ V → complex_coordinate_control D (C.θ 3) Set.univ (c δ) V) →
  uniform_genus_bound D.L D.y₀ (norm_kronecker_eq_mul D.L D.y₀ 3) fun δ => A 1 (c δ + b)
def base_point_ideal : Prop := ∀ n (L : IntegralLieBracket n), ∀ J ∈ homogeneous_system_of_integral_extension L, ∀ Λ Γ i (c : ℕ → ℕ), ContainsSpecialLinear_1 i → sta_100 L J Λ i → sta_100 L J Γ i → Monotone c →
  uniform_genus_bound L J Λ c → uniform_genus_bound L J Γ fun δ => A 1 (c (A 1 (δ + i)) + i)
def rational_witness_intermediate_field_matrix_cond : Prop := degree_growth_of_unit_ratios → arithmetic_family_polynomial_lifting → uniform_genus_of_coordinate_control → base_point_ideal → intermediate_field_matrix_condition_2 → ∀ F, EffectiveMatrixTransfer F → exists_compatible_level_operators F → genus_bound_core_condition

end PolynomialMethods.U
