import P.GradedFractionGenerators_M58596
import P.FgAdjoinAndIsTranscendenceBasis_M18852

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.WeightedAutomorphyFactor
open Matrix MvPolynomial finite_scale_index.RationalBoxApproximation
open SiegelGeometry (HomogeneousEliminationData)
open SiegelGeometry.F (exists_valuation_comparison_family ProjectiveImageCriterion)
open finite_scale_index.analytic_on_complex_ball (has_normalized_inverse_data)

section
variable {A κ : Type} (X : Set A) (θ : A → κ → ℂ)
def CutOutInWeight_1 (δ : ℕ) (V : Set A) : Prop :=
  ∃ T : Set (MvPolynomial κ ℂ), (∀ P ∈ T, P.IsHomogeneous δ) ∧ V = {x ∈ X | ∀ P ∈ T, eval (θ x) P = 0}
def subgroup_growth_condition (c : ℕ) (V : Set A) : Prop :=
  ∀ S : Finset A, ↑S ⊆ V → (∀ p ∈ S, ∀ q ∈ S, HomogeneousEliminationData (θ p) (θ q) → p = q) → S.card ≤ c
end
def analytic_continuation_hypothesis_1 : Prop := ∀ (A A' B κ κ' : Type) [Fintype κ] [Fintype κ'] (X : Set A) (X' : Set A') (Y : Set B) (j : A → A' → B)
  (θ : A → κ → ℂ) (θ' : A' → κ' → ℂ) (η : B → κ × κ' → ℂ) 𝒯 h_arg_14064, ProjectiveImageCriterion X θ 𝒯 → ProjectiveImageCriterion X' θ' h_arg_14064 →
  (∀ z, ∃ x y, z = j x y) → (∀ x y, (j x y ∈ Y ↔ x ∈ X ∧ y ∈ X') ∧ ∀ p, η (j x y) p = θ x p.1 * θ' y p.2) →
  ∀ Z W, SiegelGeometry.F.matrix_domain_condition X (exists_valuation_comparison_family θ) Z → SiegelGeometry.F.matrix_domain_condition Y (exists_valuation_comparison_family η) W → (∀ x y, j x y ∈ W → x ∈ Z) →
    ∃ (m c : ℕ) (W' : Set B), SiegelGeometry.F.Closed_1 Y (exists_valuation_comparison_family η) W' ∧ ¬ W ⊆ W' ∧ SiegelGeometry.F.dim Y (exists_valuation_comparison_family η) W ≤ SiegelGeometry.F.dim X (exists_valuation_comparison_family θ) Z + m ∧
      (∀ x y, j x y ∈ W \ W' → ∃ F, SiegelGeometry.F.matrix_domain_condition X' (exists_valuation_comparison_family θ') F ∧ y ∈ F ∧ (∀ t ∈ F, j x t ∈ W) ∧
        m ≤ SiegelGeometry.F.dim X' (exists_valuation_comparison_family θ') F) ∧ (m = 0 → ∀ x, subgroup_growth_condition θ' c {y | j x y ∈ W \ W'})
def multivariate_polynomial_compatibility : Prop := SiegelGeometry.F.coordinate_field → SiegelGeometry.F.projective_image_homogenization_principle → SiegelGeometry.F.zilber_pink_height_conjecture → analytic_continuation_hypothesis_1
def field_valuation_compatibility : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 is_subalgebra_orbit_image sp BoundedCoefficientFamily ζ, ProjectiveImageCriterion X θ 𝒯 →
  SiegelGeometry.F.Spec X θ is_subalgebra_orbit_image sp BoundedCoefficientFamily ζ → (∀ δ, ∃ c, ∀ V, CutOutInWeight_1 X θ δ V → subgroup_growth_condition θ c {p ∈ V | ¬ SiegelGeometry.F.theta_locus_at X θ sp V p}) →
    ∀ δ, ∃ c : ℕ, ∀ V, CutOutInWeight_1 X θ δ V → {W | SiegelGeometry.F.domain_pair_condition X (exists_valuation_comparison_family θ) is_subalgebra_orbit_image V W}.encard ≤ c
def polynomial_specialization_condition_62 : Prop := SiegelGeometry.F.zilber_pink_height_bound_13 → SiegelGeometry.F.complex_automorphism_orbit_laws → SiegelGeometry.F.exists_symplectic_action_with_shift → SiegelGeometry.F.zilber_pink_height_conjecture → SiegelGeometry.F.prime_level_subgroup_1 → SiegelGeometry.F.BinaryPolynomial_1 → SiegelGeometry.F.finite_place_chordal_distance_properties → SiegelGeometry.F.is_admissible_complex_tuple → field_valuation_compatibility
def matrix_growth_condition_1 : Prop := ∀ (A G : Type) [Group G] (a : G → A → A) (Λ : Subgroup G) (X : Set A) (𝓕 𝓕' : Set (A → ℂ))
  (is_subalgebra_orbit_image h_arg_2979 : Set A → Prop), differential_continuity_condition.ControlledDifferentialFactorization.SeparatingFormFamily a Λ X 𝓕 𝓕' → SiegelGeometry.F.NoetherianHeightHypotheses X 𝓕 → (∀ S, is_subalgebra_orbit_image S → ∀ γ, is_subalgebra_orbit_image (a γ '' S)) →
  (∀ S', h_arg_2979 S' ↔ ∃ S, is_subalgebra_orbit_image S ∧ S' = SiegelGeometry.F.exists_nsmul_mem_lattice_span a ⊤ S) → SiegelGeometry.F.zilber_pink_height_bound_2 X 𝓕 is_subalgebra_orbit_image →
    (∀ V, SiegelGeometry.F.Closed_1 X 𝓕' V → {W | SiegelGeometry.F.domain_pair_condition X 𝓕' h_arg_2979 V W}.encard ≤ {W | SiegelGeometry.F.domain_pair_condition X 𝓕 is_subalgebra_orbit_image V W}.encard) ∧
    ∀ c : ℕ, ∃ c' : ℕ, ∀ 𝒦 : Set (Set A), (∀ V ∈ 𝒦, SiegelGeometry.F.Closed_1 X 𝓕 V ∧ (∀ γ, a γ '' V ∈ 𝒦) ∧ (∀ V' ∈ 𝒦, V ∩ V' ∈ 𝒦) ∧
      {W | SiegelGeometry.F.domain_pair_condition X 𝓕' h_arg_2979 (SiegelGeometry.F.exists_nsmul_mem_lattice_span a ⊤ V) W}.encard ≤ c) → ∀ V ∈ 𝒦, {W | SiegelGeometry.F.domain_pair_condition X 𝓕 is_subalgebra_orbit_image V W}.encard ≤ c'
def multivariate_polynomial_relation_13 : Prop := SiegelGeometry.F.exists_symplectic_action_with_shift → matrix_growth_condition_1
def matrix_descent_1 : Prop := indexed_box_principle fun D M κ _ θ => ∀ Λ w, coordinate_expansion_condition D M Λ → ∃ N : ℕ, ∀ (ι : Type) [Fintype ι] (u : ι → complex_coordinate_condition D.n ℝ → ℂ),
  (∀ i, u i ∈ D.affine_pullback_mem ∧ AdicLiftingConditions D Λ w (u i)) → ∃ P : MvPolynomial ι (MvPolynomial κ ℂ), (∀ m, (P.coeff m).IsHomogeneous N) ∧
    ∀ a, ∀ y ∈ D.X, eval a (map (eval (θ y)) P) = 0 ↔ ∃ γ ∈ D.norm_kronecker_eq_mul M, ∑ i, a i * u i (arithmeticAction_1 γ y) = 0
def matrix_descent_of_integrality : Prop := F.CanonicalHeights_1 → analytic_differential_condition_7 → finite_fiber_closure → matrix_descent_1
def form_zero_locus_characterization : Prop := ∀ D : IsHypersurfacePresentation, ∃ B : complex_coordinate_condition D.n ℝ → DifferentialGeneratingSystem D.L D.y₀, (∀ y ∈ D.X, IntegralDifferentialBasis D.L D.y₀ y (B y)) ∧
  (∀ y F, IntegralDifferentialBasis D.L D.y₀ y F → ∃ s : ℂ, s ≠ 0 ∧ ∀ Γ k f, IsForm_1 D.L D.y₀ Γ k f → f F = s ^ k * f (B y)) ∧
  ∀ Γ ≤ D.norm_kronecker_eq_mul 1, ∀ k, (∀ f, IsForm_1 D.L D.y₀ Γ k f → D.DifferentiablePointGerm (f ∘ B) ∧ AdicLiftingConditions D Γ k (f ∘ B) ∧ has_normalized_inverse_data D k (f ∘ B)) ∧
    ∀ u, D.DifferentiablePointGerm u → AdicLiftingConditions D Γ k u → has_normalized_inverse_data D k u → ∃ f, IsForm_1 D.L D.y₀ Γ k f ∧ ∀ y ∈ D.X, f (B y) = u y
def number_field_bound_of_point_direction : Prop := F.CanonicalHeights_1 → weighted_irreducibility_automorphism_condition → analytic_differential_condition_7 → form_zero_locus_characterization
structure SeparatingLiftFamily (D : IsHypersurfacePresentation) (Γ : Subgroup (matrix_transformation_group D.n)) (k : ℕ) {ι : Type} (u : complex_coordinate_condition D.n ℝ → ι → ℂ) : Prop where
  dyadic_quadratic_valuation_bound : ∀ i, (fun y => u y i) ∈ D.affine_pullback_mem ∧ AdicLiftingConditions D Γ k fun y => u y i
  ne : ∀ y ∈ D.X, u y ≠ 0
  sep : ∀ x ∈ D.X, ∀ y ∈ D.X, HomogeneousEliminationData (u x) (u y) → y ∈ mem_of_iterate_smul_relation Γ {x}
def graded_vanishing_filtration_bound_1 : Prop := fib_100.derivation_bound_principle fun D D' E e => ∃ c : ℕ, ∀ (G : RootCorootAxioms E.n) (X : ℕ), fib_100.finite_index_span_condition G X →
  (∀ b, fib_100.thi_100 e 0 b ∈ G → fib_100.killing_pairing_ne_zero D' b b = 0 → b = 0) → ∃ N : ℕ, 0 < N ∧ N ≤ (X + 2) ^ c ∧ ∀ (a : complex_coordinate_condition D.n ℤ) (b : complex_coordinate_condition D'.n ℚ),
    fib_100.thi_100 e (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) b ∈ G → (∀ z, fib_100.thi_100 e 0 z ∈ G → fib_100.killing_pairing_ne_zero D' b z = 0) → ∃ t, (N : ℚ) • b = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t

end finite_scale_index.WeightedAutomorphyFactor
