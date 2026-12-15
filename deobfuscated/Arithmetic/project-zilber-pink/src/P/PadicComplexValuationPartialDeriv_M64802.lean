import P.ExistsResidueSpecialization_M95536
import P.ExistsPositiveTraceRatio_M89270
import P.PadicComplexValuationPartialDeriv_M34438
import P.PadicComplexValuationPartialDeriv_M36881
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.PolynomialRelations_8
open Matrix finite_scale_index.L finite_scale_index.polynomial_differentiation_condition_1 finite_scale_index.analytic_on_complex_ball.P finite_scale_index.is_adjoint_weight_basis.Int_101 SiegelGeometry.scalar_extension_condition_1 MvPolynomial
open W (matrix_sequence_congruence bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation valuative_differential_condition bounded_presentation_embedding rational_matrix_bound_2 determinant_product_equations WronskianValuationBounds GermExpressionBound ThetaLevelHypotheses isi_100 BoundedCentralizerWitness differential_anticommutes_with_action Int compatible_level_coordinates bounded_complex_family BoundedAlgebraicInteger)
open analytic_on_complex_ball (local_parameter sum_100 smooth_continuity_condition_2)
variable {D : IsHypersurfacePresentation} {Γ : Subgroup (matrix_transformation_group D.n)} {γ : matrix_transformation_group D.n} {l t : transform_compatible D.n ℚ} {y : complex_coordinate_condition D.n ℝ} {B k Y : ℕ} {f g : complex_coordinate_condition D.n ℝ → ℂ}
def exists_conjugate_mem_and_affine_lie_morphism : Prop := bounded_coordinate_family (h_arg_2719 := (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 40)) (Sₜ := PolynomialMethods.FiniteVariableFamily.BoundedCoefficientFamily.top) fun c D X _ t => ∀ Γ Y B, Sig_100 D Γ Y → ∃ s : Finset (transform_compatible D.n ℚ), s.card ≤ (X + Y + B + 2) ^ c ∧
  ∀ i l, AffineLieMorphism D B (t i) l → (ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)).Nonempty ∧ (∃ γ ∈ Γ, pairing_condition_of_abs_det_le γ * l * pairing_condition_of_abs_det_le γ⁻¹ ∈ s) ∧ ∀ γ ∈ Γ, AffineLieMorphism D B (t i) (pairing_condition_of_abs_det_le γ * l * pairing_condition_of_abs_det_le γ⁻¹)
theorem exists_conjugate_mem_and_affine_lie_morphism.padic_complex_valuation_partial_deriv : exists_conjugate_mem_and_affine_lie_morphism  → theta_locus_cardinality_criterion  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PolynomialMethods.FiniteVariableFamily.determinant_product_equations.mul_vec_mem_ideal_1 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance exists_conjugate_mem_and_affine_lie_morphism.coe : Coe (exists_conjugate_mem_and_affine_lie_morphism ) (theta_locus_cardinality_criterion ) := ⟨exists_conjugate_mem_and_affine_lie_morphism.padic_complex_valuation_partial_deriv⟩
theorem finite_set_of_prime_power (gp : prime_power_residue_ring) (split_frame_polynomial_bound : differential_integrality_property) (lie_102 : polynomial_system_hypothesis_1) (analytic_condition_of_finset : differential_independence_1) (pushout_pushout : matrix_submodule_condition_8) : exists_conjugate_mem_and_affine_lie_morphism := fun D₀ y₀ t₀ C n => by
  classical
  obtain ⟨c₁, _, -, h1⟩ := pushout_pushout D₀ y₀ t₀ C n
  obtain ⟨⟨c₂, h2⟩, c₃, h3⟩ := analytic_condition_of_finset n, lie_102 n
  obtain ⟨c, hc⟩ : PolynomialMethods.FiniteVariableFamily.Int_100 fun W => (W + (W ^ c₁ + (W + W ^ c₁) ^ c₂)) ^ c₃ := .reindex_bounded_family <| show Int_100 _ from by pb
  refine ⟨c, (), trivial, fun D ι X t s hn b E Γ Y B L => ?_⟩
  obtain ⟨S, s1, s2⟩ := h3 D X hn s b.2.2.2.2.1 Γ Y ((X + B + 2) ^ c₁ + (X + (X + B + 2) ^ c₁ + 2) ^ c₂) L
  have p : (X + B + 2) ^ c₁ ≤ (X + Y + B + 2) ^ c₁ := Nat.pow_le_pow_left (by omega) _
  have p' := Nat.pow_le_pow_left (show X + (X + B + 2) ^ c₁ + 2 ≤ X + Y + B + 2 + (X + Y + B + 2) ^ c₁ by omega) c₂
  refine ⟨S.image (·.1), Finset.card_image_le.trans (s1.trans ((Nat.pow_le_pow_left (by omega) _).trans (hc _ (by omega)))),
    fun i l m => ?_⟩
  obtain ⟨-, exists_rational_intertwiner_of_weight_vanishing, -, k⟩ := h1 D ι X t s hn b E
  obtain ⟨-, -, shifted_commutator_sandwich_eq_zero, -, k⟩ := k i
  obtain ⟨ist_101, -, ite_101⟩ := k B l m
  have x : ∃ x, x ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l) := m.elim fun α a => ⟨aeval_eq_zero_iff_of_prime_relation α (aeval_eq_zero_iff_of_prime_relation ι y₀), a.1.1.2.2.2 _ exists_rational_intertwiner_of_weight_vanishing.1, by
    change aeval_eq_zero_iff_of_prime_relation _ _ = _
    rw [← rational_action_mul l, a.2, rational_action_mul, shifted_commutator_sandwich_eq_zero]⟩
  obtain ⟨y₁, mixed_anticommutator_eq_scaled_delta, y2, -⟩ := h2 D X hn s b.2.2.2.2.1 _ l _ ist_101 ite_101 x.choose_spec
  obtain ⟨γ, g, q, bracket_quadratic_form_le, definable_formula_exists_arrays, -⟩ := s2 l y₁ ist_101 (matrix_condition_mono ite_101 (by omega)) mixed_anticommutator_eq_scaled_delta.2 (wronskian_valuation_bounds_mono y2 (by omega))
  exact ⟨x, ⟨γ, g, Finset.mem_image.2 ⟨q, bracket_quadratic_form_le, by rw [← definable_formula_exists_arrays, mul_assoc, (inverse_factor_mul_eq_one γ).1, mul_one]⟩⟩,
    fun γ g => affine_lie_morphism_conj gp split_frame_polynomial_bound s (L.1 g) m⟩
variable (D Γ)
variable {D Γ}
end finite_scale_index.is_adjoint_weight_basis.PolynomialRelations_8
