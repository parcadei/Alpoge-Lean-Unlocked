import P.CompatibleLevelOperators_M07053

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis
open Matrix Complex
open W hiding affine_embedding_principle has_valuation_pullback_bounds matrix_extension_hypothesis hypersurface_valuation_condition even_theta_size_condition coordinate_field_generation polynomial_method_hypothesis AffineLieMorphism differential_integrality_condition_2 parametric_polynomial_prime_condition even_theta_independence valuation_frame_condition_3 valuation_extension_assumption even_theta_relations_compatible differential_valuation_condition_3 valuation_differentiability_condition differential_valuation_bound local_derivation_condition_3 signed_level_compact_cover_criterion
open analytic_on_complex_ball (has_normalized_inverse_data local_parameter differential_height_family_condition sum_100 exists_bounded_integer_kernel_generators)
open polynomial_differentiation_condition_1 hiding differential_integrality_property cocharacter_analytic_continuation differential_integrality_condition_2 even_theta_independence polynomial_filtration_condition_2 weighted_pullback_formula
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation)

section
variable {D : IsHypersurfacePresentation} {m : ℕ} (ρ : Fin D.n → transform_compatible m ℚ) (ψ a : transform_compatible m ℚ) (z : transform_compatible m ℝ)
def optional_sum_weight (x : complex_coordinate_condition D.n ℝ) : transform_compatible m ℝ := ∑ k, x k • bifiltration_and_deriv_compatibility_of_over (ρ k)
def Lift (h : transform_compatible D.n ℝ) (A : transform_compatible m ℝ) : Prop := Aᵀ * bifiltration_and_deriv_compatibility_of_over ψ * A = bifiltration_and_deriv_compatibility_of_over ψ ∧ A * bifiltration_and_deriv_compatibility_of_over a = bifiltration_and_deriv_compatibility_of_over a * A ∧ ∀ x, A * optional_sum_weight ρ x = optional_sum_weight ρ (h *ᵥ x) * A
structure LieRepresentationData (y : complex_coordinate_condition D.n ℝ) (t : Fin 2 → transform_compatible D.n ℚ) (e : Fin 2 → transform_compatible m ℚ) (X : ℕ) (q : ℚ) : Prop where
  cut : valuative_differential_condition D ∧ y ∈ D.X ∧ |(scaled_mul_mem_filtration D.L ℤ).det| ≤ X ∧ ∀ i, aeval_eq_zero_iff_of_prime_relation (t i) y = y
  pair : Pair D m ρ ψ a z t e ∧ a ≠ 0 ∧ AlgebraicCoordinateData ρ ψ z y
  congruent_up_to_unit_transfer : ∀ c : transform_compatible m ℚ, c * a = a * c → (∀ i, c * ρ i = ρ i * c) → c ∈ Algebra.adjoin ℚ {a}
  exists_common_valuation_denominator : ∀ i (c : transform_compatible m ℚ), c * a = a * c → (∀ x, t i *ᵥ x = x → c * ∑ k, x k • ρ k = (∑ k, x k • ρ k) * c) → c * e i = e i * c
  den : (∀ k, rational_matrix_bound_2 X (ρ k)) ∧ rational_matrix_bound_2 X ψ ∧ rational_matrix_bound_2 X ψ⁻¹ ∧ rational_matrix_bound_2 1 a ∧ -(a * a).trace ≤ X ∧ ∀ i, rational_matrix_bound_2 X (t i) ∧ rational_matrix_bound_2 X (e i)
  fraction_field_evaluation : 0 < q ∧ (∀ i, ∀ v ∈ D.pp y, aeval_eq_zero_iff_of_prime_relation (t i) v = v → (optional_sum_weight ρ v ^ 2 * bifiltration_and_deriv_compatibility_of_over (e i)).trace = q * quadratic_forms_eq_sum_embeddings D y v) ∧
    ∀ v, |(optional_sum_weight ρ v ^ 2).trace| ≤ X * quadratic_forms_eq_sum_embeddings D y v
def ProjectiveBoxChart {D₀ : IsHypersurfacePresentation} {m₀ : ℕ} (ι : Matrix (Fin D.n) (Fin D₀.n) ℚ) (ρ₀ : Fin D₀.n → transform_compatible m₀ ℚ) (h_loc_16503 a₀ : transform_compatible m₀ ℚ) (z₀ : transform_compatible m₀ ℝ)
    (e₀ : Fin 2 → transform_compatible m₀ ℚ) (e : Fin 2 → transform_compatible m ℚ) (X : ℕ) : Prop := ∃ (κ : Algebra.adjoin ℚ (insert a₀ (Set.range ρ₀)) →ₐ[ℚ] transform_compatible m ℚ),
  (∀ b, κ b * a = a * κ b ∧ (rational_matrix_bound_2 1 b.1 → rational_matrix_bound_2 X (κ b)) ∧ (∀ k, b.1 = ρ₀ k → κ b = ∑ i, ι i k • ρ i) ∧ (∀ i, b.1 = e₀ i → κ b = e i) ∧
    (∀ b', b.1ᵀ * h_loc_16503 = h_loc_16503 * b'.1 → (κ b)ᵀ * ψ = ψ * κ b') ∧ (b.1 = a₀ → κ b ∈ Algebra.adjoin ℚ {a} ∧
      ∀ P : Polynomial ℝ, z₀ = Polynomial.aeval (bifiltration_and_deriv_compatibility_of_over a₀) P → z = Polynomial.aeval (bifiltration_and_deriv_compatibility_of_over (κ b)) P)) ∧ m * D₀.n = m₀ * D.n
def PeriodUniformization (h : transform_compatible D.n ℝ) (e e' : transform_compatible m ℚ) : Prop := ∃ A, Lift ρ ψ a h A ∧ bifiltration_and_deriv_compatibility_of_over e' * A = A * bifiltration_and_deriv_compatibility_of_over e
def real_coordinate_matrix_1 (y : complex_coordinate_condition D.n ℝ) : transform_compatible m ℝ := (2 : ℝ) • optional_sum_weight ρ y + z
def matrix_transform_condition {k : ℕ} (φ : Matrix (Fin D.n) (Fin k) ℚ) (e : transform_compatible m ℚ) (d : ℕ) : Prop := ∀ (N : ℕ) (g : transform_compatible m ℤ), 0 < N → 3 ∣ N →
  ConjugatePeriodLattice (d * N) g 1 → (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le g)ᵀ * ψ * multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le g = ψ → multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le g * (1 - e) = 1 - e →
  (∀ c, com_124 c ∈ com_120 ρ a φ → e * c * e * multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le g = multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le g * (e * c * e)) → ∃ (G : transform_compatible m ℤ) (γ : matrix_transformation_group D.n), ConjugatePeriodLattice N G 1 ∧ ConjugatePeriodLattice N γ.1 1 ∧
    Lift ρ ψ a (bifiltration_and_deriv_compatibility_of_over (pairing_condition_of_abs_det_le γ)) (bifiltration_and_deriv_compatibility_of_over (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le G)) ∧ multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le G * e = multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le g * e ∧ (∀ c ∈ com_120 ρ a φ, c * com_124 (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le G) = com_124 (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le G) * c) ∧
      ∃ γ', pairing_condition_of_abs_det_le γ * φ = φ * γ'
end
def representation_family_condition (P : ℕ → ∀ (D : IsHypersurfacePresentation) {m : ℕ}, (Fin D.n → transform_compatible m ℚ) → transform_compatible m ℚ → transform_compatible m ℚ → transform_compatible m ℝ → complex_coordinate_condition D.n ℝ → (Fin 2 → transform_compatible D.n ℚ) →
    (Fin 2 → transform_compatible m ℚ) → ℕ → ℚ → Prop) : Prop := ∀ n m, ∃ c : ℕ, ∀ (D : IsHypersurfacePresentation) ρ ψ a z y t e X q, D.n ≤ n →
  LieRepresentationData (m := m) ρ ψ a z y t e X q → P c D ρ ψ a z y t e X q

def matrix_differential_condition_3 : Prop := ∀ D₀ m₀ ρ₀ h_loc_16503 a₀ z₀ y₀ t₀ e₀, ModularDivisibilityData (D := D₀) (m := m₀) ρ₀ h_loc_16503 a₀ y₀ z₀ t₀ e₀ → AlgebraicCoordinateData ρ₀ h_loc_16503 z₀ y₀ → ∀ n, ∃ (c : ℕ) (q : ℚ),
  ∀ D ι X t, valuative_differential_condition D → D.n ≤ n → bounded_presentation_embedding D₀ D ι X X → determinant_product_equations D ι t₀ t → ∃ m ρ ψ a z e, LieRepresentationData (m := m) ρ ψ a z (aeval_eq_zero_iff_of_prime_relation ι y₀) t e ((X + 2) ^ c) q ∧
    ProjectiveBoxChart ρ ψ a z ι ρ₀ h_loc_16503 a₀ z₀ e₀ e ((X + 2) ^ c)
def algebraic_dependence_condition_2 : Prop := representation_family_condition fun c D m ρ ψ a z _ t e X _ => (∀ h ∈ BoundedCentralizerWitness D, ∃ A, Lift ρ ψ a h A) ∧ (∀ y ∈ D.X, AlgebraicCoordinateData ρ ψ z y) ∧
  (∀ B α i, LieEndomorphismCompatibility D B α → ∃ e', PeriodUniformization ρ ψ a (bifiltration_and_deriv_compatibility_of_over α) (e i) e' ∧ rational_matrix_bound_2 ((X + B + 2) ^ c) e' ∧ ∀ γ ∈ D.norm_kronecker_eq_mul 3,
    pairing_condition_of_abs_det_le γ * α * t i * α⁻¹ = α * t i * α⁻¹ * pairing_condition_of_abs_det_le γ → PeriodUniformization ρ ψ a (bifiltration_and_deriv_compatibility_of_over (pairing_condition_of_abs_det_le γ * α)) (e i) e') ∧
  ∀ γ ∈ D.norm_kronecker_eq_mul 3, ∃ A : transform_compatible m ℤ, A.det ≠ 0 ∧ (ψ⁻¹ * (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le A)ᵀ * ψ * multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le A).trace ≤ (X + 2) ^ c ∧ multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le A * a = a * multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le A ∧
    ∀ x, bifiltration_and_deriv_compatibility_of_over (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le A) * optional_sum_weight ρ x = optional_sum_weight ρ (arithmeticAction_1 γ x) * bifiltration_and_deriv_compatibility_of_over (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le A)
def minimal_polynomial_condition_7 : Prop := prime_power_residue_ring → finite_fiber_closure → adjoint_differential_measure_condition → power_series_evaluation_valuation_condition → wronskian_bounded_approximation → differential_integrality_property → algebraic_dependence_condition_2
def polynomial_minpoly_condition : Prop := ∀ D₀ m₀ ρ₀ h_loc_16503 a₀ z₀ y₀ t₀ e₀, ModularDivisibilityData (D := D₀) (m := m₀) ρ₀ h_loc_16503 a₀ y₀ z₀ t₀ e₀ → ∃ η > 0, ∀ D ι X t m ρ ψ a z e q,
  bounded_presentation_embedding D₀ D ι X X → determinant_product_equations D ι t₀ t → LieRepresentationData (m := m) ρ ψ a z (aeval_eq_zero_iff_of_prime_relation ι y₀) t e X q → ProjectiveBoxChart ρ ψ a z ι ρ₀ h_loc_16503 a₀ z₀ e₀ e X →
  ∀ B T (α l : Fin 2 → _) (e' : Fin 2 → _) x, (∀ i, LieEndomorphismCompatibility D B (α i) ∧ l i * α i = α i * t i ∧ PeriodUniformization ρ ψ a (bifiltration_and_deriv_compatibility_of_over (α i)) (e i) (e' i)) →
    paired_transform_approximation D (aeval_eq_zero_iff_of_prime_relation ι y₀) t η T l x → (e' 0).rank ≤ (e' 1 * e' 0).rank + (minpoly ℚ a).natDegree
def minpoly_condition : Prop := prime_power_residue_ring → polynomial_extension_criterion → algebraic_dependence_condition_2 → polynomial_minpoly_condition
def SelfAdjointLieProjection {m : ℕ} (a : transform_compatible m ℚ) (u : Fin 2 → transform_compatible m ℝ) (j : transform_compatible m ℝ) (e : Fin 2 → transform_compatible m ℚ) : Prop :=
  (u 0 = u 1 ∧ ∀ b ∈ Algebra.adjoin ℚ {a}, (bifiltration_and_deriv_compatibility_of_over (b * (e 0 - e 1)) * j).trace = 0) ∨ (e 1 * e 0).rank < (e 0).rank ∧
    ∀ i v, bifiltration_and_deriv_compatibility_of_over (e i) *ᵥ v = v → bifiltration_and_deriv_compatibility_of_over (e (i + 1)) *ᵥ v = 0 → j *ᵥ v = u (i + 1) *ᵥ v
def polynomial_support_condition_2 : Prop := representation_family_condition fun _ D m ρ ψ a z y t e _ _ => (∀ v ∈ D.pp y, (∀ i, aeval_eq_zero_iff_of_prime_relation (t i) v = -v) → v = 0) → ∃ u : Fin 2 → transform_compatible m ℝ,
  (∀ i, u i ∈ Algebra.adjoin ℝ {bifiltration_and_deriv_compatibility_of_over a} ∧ u i ^ 2 = -1) ∧ ∀ (h : Fin 2 → _) (e' : Fin 2 → _) x, (∀ i, h i ∈ BoundedCentralizerWitness D ∧ h i *ᵥ y = x ∧
    PeriodUniformization ρ ψ a (h i) (e i) (e' i)) → (e' 0).rank ≤ (e' 1 * e' 0).rank + (minpoly ℚ a).natDegree → SelfAdjointLieProjection a u (real_coordinate_matrix_1 ρ z x) e'
def minpoly_bound : Prop := prime_power_residue_ring → algebraic_dependence_condition_2 → polynomial_support_condition_2
def intermediate_field_polynomial_condition_85 : Prop := ∀ m, ∃ c : ℕ, ∀ (ψ a : transform_compatible m ℚ) (X : ℕ) (u : Fin 2 → transform_compatible m ℝ), ψᵀ = -ψ → ψ.det ≠ 0 → aᵀ * ψ + ψ * a = 0 →
  Irreducible (minpoly ℚ a) → rational_matrix_bound_2 X ψ → rational_matrix_bound_2 X ψ⁻¹ → rational_matrix_bound_2 1 a → -(a * a).trace ≤ X →
  (∀ i, u i ∈ Algebra.adjoin ℝ {bifiltration_and_deriv_compatibility_of_over a} ∧ u i ^ 2 = -1) → (∃ Q : transform_compatible m ℝ, Q.PosDef ∧ (bifiltration_and_deriv_compatibility_of_over a)ᵀ * Q = -(Q * bifiltration_and_deriv_compatibility_of_over a)) →
  ∃ g ≤ m, ∃ (τ : Fin 2 → WittCoordinateLift g) (Z : Fin 2 → Set (upper_half_plane_relation g ℤ)), (∀ i, τ i ∈ SiegelGeometry.exi_130 g ∧
    SiegelGeometry.complex_of_rooted_direction_system (τ i) ∈ Submodule.span ℝ (SiegelGeometry.real_matrix_of_int '' Z i) ∧ ∀ A ∈ Z i, eval_ratio_field_descent A ≤ (X + 2) ^ c ∧ SiegelGeometry.PlaceSpecialization A ∧ ∀ A' ∈ Z i, A * A' = A' * A) ∧
    ∀ (Q j : transform_compatible m ℝ) (e : Fin 2 → transform_compatible m ℚ) (B : ℕ), Q.PosDef → j * bifiltration_and_deriv_compatibility_of_over a = bifiltration_and_deriv_compatibility_of_over a * j → jᵀ * bifiltration_and_deriv_compatibility_of_over ψ + bifiltration_and_deriv_compatibility_of_over ψ * j = 0 →
      (∀ i, e i * e i = e i ∧ (e i)ᵀ * ψ = ψ * e i ∧ a * e i = e i * a ∧ rational_matrix_bound_2 B (e i) ∧ j * bifiltration_and_deriv_compatibility_of_over (e i) = bifiltration_and_deriv_compatibility_of_over (e i) * j ∧
        j ^ 2 * bifiltration_and_deriv_compatibility_of_over (e i) = -bifiltration_and_deriv_compatibility_of_over (e i) ∧ Q * bifiltration_and_deriv_compatibility_of_over (e i) = bifiltration_and_deriv_compatibility_of_over ψ * j * bifiltration_and_deriv_compatibility_of_over (e i)) → (e 0).rank = (e 1).rank →
      (e 0).rank ≤ (e 1 * e 0).rank + (minpoly ℚ a).natDegree → SelfAdjointLieProjection a u j e →
      ∃ φ φ' : Matrix (Fin m ⊕ SiegelGeometry.power_series_order_ideal g) (Fin m ⊕ SiegelGeometry.power_series_order_ideal g) ℚ, auxiliary_matrix_minor ((X + B + 2) ^ c) φ ∧ φ' * φ = fromBlocks (e 0) 0 0 1 ∧
        φ = fromBlocks (e 1) 0 0 1 * φ * fromBlocks (e 0) 0 0 1 ∧ φ.map Rat.cast * fromBlocks j 0 0 (SiegelGeometry.complex_of_rooted_direction_system (τ 0)) =
          fromBlocks j 0 0 (SiegelGeometry.complex_of_rooted_direction_system (τ 1)) * φ.map Rat.cast ∧ ((fromBlocks ψ 0 0 (-J (Fin g) ℚ))⁻¹ * φᵀ *
            fromBlocks ψ 0 0 (-J (Fin g) ℚ) * φ).trace ≤ (X + B + 2) ^ c
def intermediate_field_matrix_condition_4 : Prop := ∀ D₀ m₀ ρ₀ h_loc_16503 a₀ z₀ y₀ t₀ e₀ i H₀ φ₀ c₀ y' s₀ j H₁ φ₁ c₁ e₁, ModularDivisibilityData (D := D₀) (m := m₀) ρ₀ h_loc_16503 a₀ y₀ z₀ t₀ e₀ →
  RationalLieEmbedding D₀ (t₀ i) H₀ φ₀ c₀ → CutOutInWeight_1 H₀ y' s₀ → RationalLieEmbedding H₀ (s₀ j) H₁ φ₁ c₁ → e₁ * e₀ i = e₁ → (∀ b ∈ com_120 ρ₀ a₀ φ₀, b * com_124 e₁ = com_124 e₁ * b) →
  EquivariantThetaMap ρ₀ h_loc_16503 a₀ (aeval_eq_zero_iff_of_prime_relation φ₀ y' + c₀) (φ₀ * φ₁) e₁ → ∀ n, ∃ c : ℕ, ∀ D ι X t m ρ ψ a z e q α l e' H φ ι' s l' H' φ' z', D.n ≤ n →
    bounded_presentation_embedding D₀ D ι X X → determinant_product_equations D ι t₀ t → LieRepresentationData (m := m) ρ ψ a z (aeval_eq_zero_iff_of_prime_relation ι y₀) t e X q → ProjectiveBoxChart ρ ψ a z ι ρ₀ h_loc_16503 a₀ z₀ e₀ e X → LieEndomorphismCompatibility D X α →
    l * α = α * t i → PeriodUniformization ρ ψ a (bifiltration_and_deriv_compatibility_of_over α) (e i) e' → RationalLieEmbedding D l H φ (aeval_eq_zero_iff_of_prime_relation (α * ι) c₀) → rational_matrix_bound_2 1 φ → φ * ι' = α * ι * φ₀ → bounded_presentation_embedding H₀ H ι' X X →
    determinant_product_equations H ι' s₀ s → AffineLieMorphism H X (s j) l' → RationalLieEmbedding H l' H' φ' z' → ∃ e'' d, 0 < d ∧ d ≤ (X + 2) ^ c ∧ rational_matrix_bound_2 d e'' ∧ e'' * e' = e'' ∧
      e'' * e'' = e'' ∧ e''ᵀ * ψ = ψ * e'' ∧ com_124 e'' ∈ com_120 ρ a (φ * φ') ∧ (∀ x, eval_comp_const ρ (com_124 (φ * φ') *ᵥ x) * com_124 e'' = 0 → x = 0) ∧
      matrix_transform_condition ρ ψ a (φ * φ') e'' d ∧ ∀ x ∈ ThetaLevelHypotheses H (bifiltration_and_deriv_compatibility_of_over l'), ∀ b ∈ com_120 ρ a (φ * φ'), com_124 e'' * b * com_124 e'' * eval_comp_const ρ (block_mem_lie_algebra_iff (aeval_eq_zero_iff_of_prime_relation φ x + aeval_eq_zero_iff_of_prime_relation (α * ι) c₀)) =
        eval_comp_const ρ (block_mem_lie_algebra_iff (aeval_eq_zero_iff_of_prime_relation φ x + aeval_eq_zero_iff_of_prime_relation (α * ι) c₀)) * (com_124 e'' * b * com_124 e'')
def minpoly_compatibility : Prop := power_series_evaluation_valuation_condition → measure_differentiability_condition → algebraic_dependence_condition_2 → intermediate_field_matrix_condition_4
def minpoly_hypothesis : Prop := prime_power_residue_ring → finite_fiber_closure → adjoint_differential_measure_condition → power_series_evaluation_valuation_condition → wronskian_bounded_approximation → differential_integrality_property → substitution_intermediate_valuation_condition → signed_level_modular_matrix_condition → matrix_differential_condition_3 → algebraic_dependence_condition_2 → polynomial_minpoly_condition → polynomial_support_condition_2 → intermediate_field_polynomial_condition_85 → integral_differential_condition_3 → intermediate_field_matrix_condition_4 → integral_differential_condition_4

end finite_scale_index.is_adjoint_weight_basis
