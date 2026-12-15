import P.CutOutInWeight_M59887
import P.FieldRangeLeOfRatiosGenerate_M06243
import P.PolynomialGrowthFiltration_M74762

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.WeightedAutomorphyFactor
open SiegelGeometry.F (exists_valuation_comparison_family ProjectiveImageCriterion)

abbrev separates_subsets {A : Type} (X : Set A) (𝓕 : Set (A → ℂ)) (Z W : Set A) : Prop := Maximal (fun Y => SiegelGeometry.F.matrix_domain_condition X 𝓕 Y ∧ Y ⊆ Z) W
def height_bound_condition_3 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 is_subalgebra_orbit_image sp BoundedCoefficientFamily ζ, ProjectiveImageCriterion X θ 𝒯 →
  SiegelGeometry.F.Spec X θ is_subalgebra_orbit_image sp BoundedCoefficientFamily ζ → (∀ δ, ∃ c, ∀ V, CutOutInWeight_1 X θ δ V → subgroup_growth_condition θ c {p ∈ V | ¬ SiegelGeometry.F.theta_locus_at X θ sp V p}) →
    ∀ δ, ∃ N, ∀ V, CutOutInWeight_1 X θ δ V → ∀ W, SiegelGeometry.F.domain_pair_condition X (exists_valuation_comparison_family θ) is_subalgebra_orbit_image V W → ∃ Z, CutOutInWeight_1 X θ N Z ∧ separates_subsets X (exists_valuation_comparison_family θ) Z W
def height_bound_of_valuation_bound : Prop := RationalMatrixAlgebraConditions → height_bound_condition_3
def finite_group_action_condition : Prop := ∀ (A G : Type) [Group G] (a : G → A → A) (Λ : Subgroup G) (X : Set A) (𝓕 𝓕' : Set (A → ℂ))
  (is_subalgebra_orbit_image h_arg_2979 : Set A → Prop), differential_continuity_condition.ControlledDifferentialFactorization.SeparatingFormFamily a Λ X 𝓕 𝓕' → SiegelGeometry.F.NoetherianHeightHypotheses X 𝓕 → (∀ S, is_subalgebra_orbit_image S → ∀ γ, is_subalgebra_orbit_image (a γ '' S)) →
  (∀ S', h_arg_2979 S' ↔ ∃ S, is_subalgebra_orbit_image S ∧ S' = SiegelGeometry.F.exists_nsmul_mem_lattice_span a ⊤ S) → SiegelGeometry.F.zilber_pink_height_bound_2 X 𝓕 is_subalgebra_orbit_image →
    (∀ V W, SiegelGeometry.F.Closed_1 X 𝓕' V → SiegelGeometry.F.domain_pair_condition X 𝓕' h_arg_2979 V W → ∃ Y, SiegelGeometry.F.domain_pair_condition X 𝓕 is_subalgebra_orbit_image V Y ∧ SiegelGeometry.F.exists_nsmul_mem_lattice_span a ⊤ Y = W) ∧
    (∀ 𝒦 : Set (Set A), (∀ V ∈ 𝒦, SiegelGeometry.F.Closed_1 X 𝓕 V ∧ (∀ γ, a γ '' V ∈ 𝒦) ∧ ∀ V' ∈ 𝒦, V ∩ V' ∈ 𝒦) → ∀ V ∈ 𝒦, ∀ W,
      SiegelGeometry.F.domain_pair_condition X 𝓕 is_subalgebra_orbit_image V W → ∃ V' ∈ 𝒦, SiegelGeometry.F.domain_pair_condition X 𝓕' h_arg_2979 (SiegelGeometry.F.exists_nsmul_mem_lattice_span a ⊤ V') (SiegelGeometry.F.exists_nsmul_mem_lattice_span a ⊤ W)) ∧
    (∀ Z W, SiegelGeometry.F.Closed_1 X 𝓕' Z → SiegelGeometry.F.matrix_domain_condition X 𝓕 W → separates_subsets X 𝓕' Z (SiegelGeometry.F.exists_nsmul_mem_lattice_span a ⊤ W) → separates_subsets X 𝓕 Z W) ∧
    ∀ Z W, SiegelGeometry.F.Closed_1 X 𝓕 Z → separates_subsets X 𝓕 Z W →
      ∃ s : Set (G ⧸ Λ), separates_subsets X 𝓕' (SiegelGeometry.F.exists_nsmul_mem_lattice_span a ⊤ (Z ∩ ⋂ q ∈ s, a q.out '' Z)) (SiegelGeometry.F.exists_nsmul_mem_lattice_span a ⊤ W)
def finite_group_condition_4 : Prop := SiegelGeometry.F.exists_symplectic_action_with_shift → finite_group_action_condition
def finite_group_orbit_condition : Prop := ∀ (D : IsHypersurfacePresentation) Γ (κ : Type) [Fintype κ] (θ : complex_coordinate_condition D.n ℝ → κ → ℂ) 𝒯, is_arithmetic_subgroup D.L D.y₀ Γ → D.Base 3 θ 𝒯 →
  ∀ (N : ℕ) (ι : Type) [Finite ι] (γ : ι → Γ) (s : Set ι), ∃ C, ∀ Z, CutOutInWeight_1 D.X θ N Z →
    is_bounded_polynomial_ideal D.L D.y₀ Γ C (mem_of_iterate_smul_relation Γ (Z ∩ ⋂ q ∈ s, arithmeticAction_1 (γ q).1 '' Z))
def finite_group_condition_6 : Prop := RationalMatrixAlgebraConditions → form_zero_locus_characterization → finite_group_orbit_condition

end finite_scale_index.WeightedAutomorphyFactor
