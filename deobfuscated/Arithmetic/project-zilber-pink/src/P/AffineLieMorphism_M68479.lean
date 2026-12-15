import P.FiniteVariableFamily_M10465
import P.CompatibleTorsionAction_M24247

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.H
open Matrix Complex MvPolynomial finite_scale_index.IsHypersurfacePresentation
abbrev differential_coefficient_eval {n : ℕ} (γ : transform_compatible n ℤ) : transform_compatible n ℚ := γ.map Int.cast

def polynomial_vanishing_transfer_1 : Prop := indexed_box_principle fun D M _ _ θ => (∀ x ∈ D.X, ∀ P : MvPolynomial (Fin D.n) ℂ,
    (∀ γ ∈ D.norm_kronecker_eq_mul M, eval (D.co D.y₀ (arithmeticAction_1 γ x)) P = 0) → ∀ y ∈ D.X, eval (D.co D.y₀ y) P = 0) ∧
  ∀ W, SiegelGeometry.F.matrix_domain_condition D.X (SiegelGeometry.F.exists_valuation_comparison_family θ) W → ∃ (B : Set (complex_coordinate_condition D.n ℝ)) (h : complex_coordinate_condition D.n ℝ → ℂ) (U : RootCorootAxioms D.n), B ⊆ W ∧ h ∈ SiegelGeometry.F.exists_valuation_comparison_family θ ∧
    (∃ y ∈ W, h y ≠ 0) ∧ (∀ y ∈ W, h y ≠ 0 → y ∈ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) B) ∧
    (∀ f f', D.DifferentiablePointGerm f → D.DifferentiablePointGerm f' → (∀ y ∈ B, f y * f' y = 0) → (∀ y ∈ B, f y = 0) ∨ ∀ y ∈ B, f' y = 0) ∧
    ∀ y ∈ B, D.ultrafilter_bounded U y ∧ B ⊆ D.analytic_sequence_of_auxiliary_hypotheses U y ∧ (∀ f, D.DifferentiablePointGerm f → (∀ᶠ x in nhdsWithin y B, f x = 0) → ∀ x ∈ B, f x = 0) ∧
      ∀ P : MvPolynomial (Fin D.n) ℂ, (∀ x ∈ B, eval (D.co D.y₀ x) P = 0) → ∀ x ∈ D.analytic_sequence_of_auxiliary_hypotheses U y, eval (D.co D.y₀ x) P = 0
def period_tuple_condition : Prop := ∀ (D : IsHypersurfacePresentation) (c : D.CompactDomainData), ∃ π : Fin 5 → transform_compatible D.n ℚ, (∀ j, π 4 *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (c.N j) = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (c.N j)) ∧
  (∀ a b, π a * π b = if a = b then π a else 0) ∧ ∑ a, π a = 1 ∧
  ∀ s : ℚ, 0 < s → D.OrderedFamilyIso D (∑ a : Fin 5, s ^ (2 - (a.val : ℤ)) • π a)
def multivariate_relation_condition_11 : Prop := ∀ (D : IsHypersurfacePresentation) (κ : Type) [Fintype κ] (θ : complex_coordinate_condition D.n ℝ → κ → ℂ) 𝒯, D.Base 3 θ 𝒯 → ∀ c : D.CompactDomainData,
  ∃ C : ℝ, ∀ y ∈ c.set, Real.exp (-(C * (1 + ‖y‖))) ≤ theta_family_height D θ 𝒯 y
def arithmetic_polynomial_of_analytic_continuation : Prop := period_tuple_condition → multivariate_relation_condition_11 → polynomial_condition_over_number_field

variable {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily)
structure AffineLieMorphism (k j l q Y : ℕ) (ζ : ℂ) (𝒜 : Set (transform_compatible D.n ℚ)) {m : ℕ} (b : Fin m → transform_compatible D.n ℚ → complex_coordinate_condition D.n ℝ → ℂ) : Prop where
  den : ∀ α ∈ 𝒜, BoundedPolynomialData D q α ∧ BoundedPolynomialData D q α⁻¹ ∧ ∀ a, D.OrthogonalTripotentDecomposition (3 * q ^ 2) (k * j) (b a α)
  eventually_analytic_orbit_relation : ∀ α ∈ 𝒜, ∀ γ ∈ D.norm_kronecker_eq_mul 3, α * differential_coefficient_eval γ.1 ∈ 𝒜 ∧ differential_coefficient_eval γ.1 * α ∈ 𝒜 ∧ ∀ a, ∀ x ∈ D.X, b a (differential_coefficient_eval γ.1 * α) x = b a α x ∧
    b a α (arithmeticAction_1 γ x) = D.automorphy_factor_pow_ne_zero_and_continuous (γ.1.map Int.cast) x ^ (k * j) * b a (α * differential_coefficient_eval γ.1) x
  exists_independent_descent : ∀ σ x x' u, σ ζ = ζ → C.GaloisLevelCompatibility σ x x' u → ∀ α ∈ 𝒜, ∃ β ∈ 𝒜, (∃ x'' u'', C.GaloisLevelCompatibility σ (aeval_preserves_congruence D α x) x'' u'' ∧ ScaledFiltrationCompatibility u u'' α β) ∧
    ∀ a i, σ (b a α x / C.θ 3 x i ^ j) = b a β x' / C.θ 3 x' i ^ j
  small : ∀ a, ∃ p : Polynomial (MvPolynomial (Fin (C.r 3)) ℤ), p.Monic ∧ p.natDegree ≤ Y ∧
    (∀ e, (p.coeff e).IsHomogeneous (j * (p.natDegree - e)) ∧ ∀ ν, |(p.coeff e).coeff ν| ≤ 2 ^ Y) ∧
    ∀ α ∈ 𝒜, ∀ x ∈ D.X, p.eval₂ (aeval (C.θ 3 x)).toRingHom (b a α x) = 0
  sep : ∀ U, D.ultrafilter_bounded U D.y₀ → ∀ α ∈ 𝒜, ∀ β ∈ 𝒜, ∀ x ∈ D.X, (∀ a, b a α x = b a β x) →
    ∃ δ ∈ D.norm_kronecker_eq_mul 3, ∀ v ∈ U, β *ᵥ v = (differential_coefficient_eval δ.1 * α) *ᵥ v
  core : ∀ U, D.ultrafilter_bounded U D.y₀ → ∀ w : transform_compatible D.n ℤ, IsCoprime w.det q →
    (∀ x, ConjugatePeriodLattice (q ^ 2) (w * ad D.L ℤ x) (ad D.L ℤ (w *ᵥ x) * w)) →
    (∀ α ∈ 𝒜, ∀ v, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero v ∈ U.map α.mulVecLin → ∃ v', (α * differential_coefficient_eval w * α⁻¹) *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero v = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero v') →
      D.analytic_sequence_of_auxiliary_hypotheses U D.y₀ = D.X → ∀ v, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero v ∈ U → ∀ i, (l : ℤ) ∣ (w *ᵥ v - v) i
def bounded_affine_lie_morphism_for_even_theta (S : DerivationEmbeddingInvariance) : Prop := ∀ D : IsHypersurfacePresentation, ∃ (c k j m : ℕ) (ζ : ℂ), IsAlgebraic ℚ ζ ∧ (∀ i, D.OrthogonalTripotentDecomposition 3 k fun y => (S.C D).θ 3 y i) ∧
  ∀ (Z : ℕ) (N : ℤ), 2 ≤ Z → N ≠ 0 → |N| ≤ 2 ^ Z → ∃ (l q : ℕ) (𝒜 : Set (transform_compatible D.n ℚ)) (b : Fin m → _), l.Prime ∧ Z ≤ l ∧
    ¬ (l : ℤ) ∣ N ∧ l ∣ q ∧ 0 < q ∧ q ≤ Z ^ c ∧ AffineLieMorphism (S.C D) k j l q (Z ^ c) ζ 𝒜 b
def polynomial_relation_hypothesis_aux : Prop := galois_level_hom_compatibility → polynomial_vanishing_transfer_1 → large_prime_divisor_of_bounded_eval → N.intermediate_field_elimination_condition_1 → N.analytic_matrix_criterion_2 → ∀ S, bounded_affine_lie_morphism_for_even_theta S
def polynomial_relation_criterion : Prop := valuation_reduction_principle → analytic_differentiability_condition_2 → galois_level_hom_compatibility → polynomial_vanishing_transfer_1 → polynomial_condition_over_number_field → ∀ S, even_theta_relations_valuation_condition S
def polynomial_relation_property_1 : Prop := valuation_reduction_principle → analytic_differentiability_condition_2 → unlikely_intersection_height_bound → bounded_relation_of_valuation_cover → local_approximation_bound → galois_level_hom_compatibility → unlikely_intersection_height_bound_3 → polynomial_family_property_1 → multivariate_relation_condition_11 → N.valuation_extension_condition_62 → N.valuation_extension_condition_16 → N.bounded_finset_enlargement_of_alg_indep →
  ∀ S, bounded_affine_lie_morphism_for_even_theta S → is_admissible_theta_system S → theta_bounded_subalgebra_condition S
end finite_scale_index.H
