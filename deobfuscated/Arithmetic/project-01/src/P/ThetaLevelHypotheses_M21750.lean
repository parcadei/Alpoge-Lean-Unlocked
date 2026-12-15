import P.PadicComplexValuation_M64480

set_option autoImplicit false
noncomputable section
namespace PolynomialMatrix_4
open SiegelGeometry MvPolynomial
structure ThetaLevelHypotheses : Prop where
  matrix_nondegenerate : SiegelGeometry.nondegenerate_matrix_conditions
  lie_trace_nondegenerate_1 : SiegelGeometry.lie_trace_nondegeneracy
  siegel_polynomial_continuity : SiegelGeometry.polynomial_continuity_condition_17
  siegel_matrix_data : SiegelGeometry.small_range_lie_subspace_laws
  siegel_group_condition : SiegelGeometry.continuous_polynomial_condition_36
  siegel_integer_condition : SiegelGeometry.average_norm_continuous_polynomial_condition
  siegel_intermediate_differential : SiegelGeometry.unlikely_intersection_height_bound
  binary_map_property_1 : SiegelGeometry.binary_lie_comparison_property
  siegel_differentiability : SiegelGeometry.smoothness_condition
  siegel_field_condition : SiegelGeometry.F.special_locus_height_condition
  complex_norm_data : SiegelGeometry.F.coordinate_field
  siegel_field : SiegelGeometry.F.projective_image_homogenization_principle
  level_subgroup_1 : SiegelGeometry.F.prime_level_subgroup_1
  siegel_finiteness : SiegelGeometry.F.zilber_pink_height_conjecture
  symplectic_shift : SiegelGeometry.F.exists_symplectic_action_with_shift
  binary_polynomial_1 : SiegelGeometry.F.BinaryPolynomial_1
  finite_place_chordal_laws : SiegelGeometry.F.finite_place_chordal_distance_properties
  siegel_dedekind_data : SiegelGeometry.F.is_admissible_complex_tuple
  siegel_algebra_condition : SiegelGeometry.F.zilber_pink_height_bound_13
  siegel_algebra_condition_1 : SiegelGeometry.F.complex_automorphism_orbit_laws
  siegel_finite_family : SiegelGeometry.uniform_valuative_condition
  siegel_polynomial_condition_8 : SiegelGeometry.extension_polynomial_atlas_condition
  adjoint_translation : SiegelGeometry.adjoint_translation_formula
  adjoint_generators : SiegelGeometry.AdjointGeneratingTriple
  siegel_polynomial_condition_7 : SiegelGeometry.filtered_matrix_differential_conditions
  siegel_polynomial_condition : SiegelGeometry.PadicIsometricAction

variable {A κ : Type} (X : Set A) (θ : A → κ → ℂ)

def is_relative_polynomial_zero_locus (K : Set ℂ) (δ : ℕ) (V : Set A) : Prop :=
  ∃ 𝒢 : Set (MvPolynomial κ ℂ), (∀ P ∈ 𝒢, CommonFormallyEtaleHypersurfaceChart K δ P) ∧ V = {τ ∈ X | ∀ P ∈ 𝒢, eval (θ τ) P = 0}
def span_complexity_bound (sp : A → Set A) (BoundedCoefficientFamily : Set A → ℕ → Prop) (δ n C : ℕ) : Prop := ∀ V, is_relative_polynomial_zero_locus X θ Set.univ δ V →
  ∀ (r T : ℕ) (S : Finset A), 1 ≤ T → (∀ p ∈ S, p ∈ V ∧ F.dim X (F.exists_valuation_comparison_family θ) (sp p) = r ∧ ∃ N ≤ T, BoundedCoefficientFamily (sp p) N) →
  (∀ p ∈ S, ∀ q ∈ S, HomogeneousEliminationData (θ p) (θ q) → p = q) → (∀ p ∈ S, ¬ F.theta_locus_at X θ sp V p) → S.card ^ n ≤ C ^ n * T

variable {X θ}
theorem is_relative_polynomial_zero_locus.ofl_100 {K K' : Set ℂ} {δ : ℕ} {V : Set A} (h : is_relative_polynomial_zero_locus X θ K δ V) (hK : K ⊆ K') :
    F.Closed_1 X (F.complex_point_set θ K') V := by
  obtain ⟨𝒢, h1, rfl⟩ := h
  refine ⟨(fun P τ => eval (θ τ) P) '' 𝒢, ?_, by simp⟩
  rintro _ ⟨P, hP, rfl⟩
  obtain ⟨⟨k, -, hk⟩, hc⟩ := h1 P hP
  exact ⟨k, P, hk, fun m => hK (hc m), rfl⟩

theorem is_relative_polynomial_zero_locus.exists_nearby_value_with_bounded_finset {K : Set ℂ} {δ : ℕ} {V : Set A} (h : is_relative_polynomial_zero_locus X θ K δ V) (E : Subfield ℂ) (hK : K ⊆ E) (c₀ : κ) {w : ℕ}
    (j : Fin w → κ) (t : Fin w → ℂ) (ht : ∀ i, t i ∈ E) : is_relative_polynomial_zero_locus X θ E (δ + 1) {τ ∈ V | ∀ i, θ τ (j i) = t i * θ τ c₀} := by
  classical
  obtain ⟨𝒢, h1, rfl⟩ := h
  refine ⟨𝒢 ∪ Set.range fun i => MvPolynomial.X (j i) - C (t i) * MvPolynomial.X c₀, ?_, ?_⟩
  · rintro P (hP | ⟨i, rfl⟩)
    · obtain ⟨⟨k, hk, hk'⟩, hc⟩ := h1 P hP
      exact ⟨⟨k, by omega, hk'⟩, fun m => hK (hc m)⟩
    · refine ⟨⟨1, by omega, (isHomogeneous_X ℂ _).sub (isHomogeneous_C_mul_X _ _)⟩, fun m => ?_⟩
      rw [coeff_sub, coeff_C_mul, coeff_X, coeff_X]
      refine E.sub_mem ?_ (E.mul_mem (ht i) ?_) <;> split_ifs
      all_goals first | exact E.one_mem | exact E.zero_mem
  · ext τ
    simp [or_imp, forall_and, sub_eq_zero, and_assoc]

end PolynomialMatrix_4
