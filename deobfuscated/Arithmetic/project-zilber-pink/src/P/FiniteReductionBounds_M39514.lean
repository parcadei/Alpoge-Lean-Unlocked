import P.DenominatorNumberFieldValuationConditi_M11866
import P.ExistsBoundedRationalWitness_M26497
import P.LocalSubgroupData_M31581

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.Q
open finite_scale_index finite_scale_index.IsHypersurfacePresentation Matrix MvPolynomial

def FiniteReductionBounds {B κ : Type} (b : ℕ) (X : Set B) (θ : B → κ → ℂ) (S : Set B) : Prop :=
  ∃ 𝒢 : Set (MvPolynomial κ ℂ), (∀ P ∈ 𝒢, ZeroFreePolydisc b P) ∧ S = {y ∈ X | ∀ P ∈ 𝒢, ∀ s : ℂ, eval (s • θ y) P = 0}
variable (F : ℕ → ℕ)
def bounded_affine_hypersurface_realization : Prop := ∀ (D : IsHypersurfacePresentation) R U, HeightGrowthBounds D R → prime_finset_condition_6.InvariantLieSubalgebra R U → D.Sub U → (exists_uniform_specialization_bounds D.L D.y₀ U).Nonempty → ∃ (H : IsHypersurfacePresentation) (α : _) (z : _),
  HeightGrowthBounds H (F R) ∧ IteratedIdealBounds (F R) α ∧ dependent_automorphy_entries ℝ (F R) z ∧ ThetaOrbitSeparation H D α z ∧ exists_uniform_specialization_bounds D.L D.y₀ U = (exists_positive_trace_ratio α *ᵥ · + z) '' H.X
def valuation_restriction_neighborhood_condition : Prop := local_section_map_property fun D C M R => ∀ Γ, D.norm_kronecker_eq_mul M ≤ Γ → Γ ≤ D.norm_kronecker_eq_mul 1 → ∀ S, subgroup_growth_condition_1 D.L D.y₀ Γ R S → FiniteReductionBounds (F R) D.X (C.θ M) S
def exists_compatible_level_operators : Prop := local_section_map_property fun D C M R => ∃ a ≤ F R, ∃ (r : ℕ) (θ' : Fin r → DifferentialGeneratingSystem D.L D.y₀ → ℂ) (ζ' : ℂ),
  C.ζ M ∈ IntermediateField.adjoin ℚ {ζ'} ∧ ProjectiveImageCriterion D.L D.y₀ θ' M (F R) ζ' ∧ PolynomialMethods.F.CompatibleLevelOperators D (C.θ M) θ' ζ' a ∧
    ∀ b S, ContainsSpecialLinear_1 b → FiniteReductionBounds b D.X (C.θ M) S → has_bounded_height_1 D.L D.y₀ θ' (A 9 b) S
def general_type_finite_sup_condition : Prop := ∀ (D : IsHypersurfacePresentation) M Γ, 0 < M → D.norm_kronecker_eq_mul M ≤ Γ → Γ ≤ D.norm_kronecker_eq_mul 1 → ∀ S V W, domain_pair_condition D.L D.y₀ Γ V W →
  IsLeast {S | dyadic_derivation_condition D.L D.y₀ Γ S ∧ W ⊆ S} S → ValuationExtensionWithFrame D.L D.y₀ Γ W (V ∩ S)
def intermediate_field_polynomial_condition_108 : Prop := ∀ F, GradedFractionGenerators F → prime_finset_condition_6.rel_101 F → prime_finset_condition_6.integral_polynomial_condition_21 F → bounded_affine_hypersurface_realization (mem_succ_of_bounded_iteration F)
def polynomial_extension_condition_42 : Prop := ∀ F, FixedFieldGeneratorBounds F → valuation_reduction_principle F → bounded_affine_hypersurface_realization F → valuation_restriction_neighborhood_condition (mem_succ_of_bounded_iteration F)
def polynomial_filtration_condition_2 : Prop := PolynomialMethods.F.field_matrix_condition → PolynomialMethods.F.projective_image_growth_condition_1 → general_type_finite_sup_condition → ∀ F, EffectiveMatrixTransfer F → exists_compatible_level_operators F → valuation_restriction_neighborhood_condition F → denominator_number_field_valuation_condition

end PolynomialMethods.Q
