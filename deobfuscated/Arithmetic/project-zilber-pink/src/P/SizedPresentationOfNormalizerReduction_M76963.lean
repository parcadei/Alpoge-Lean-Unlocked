import P.ExistsBoundedDegreeMap_M84066
import P.ComplexMatrixHypotheses_M44436
import P.NotCountableImageBall_M88619
import P.ExistsCommonValuationDenominator_M76067

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PolynomialMethods.X
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition.subspace_weight
open Matrix
open L (ad_mul_vec_eq_neg_swap killing_det_ne_zero exists_endomorphism_of_transcendence_basis constant_coeff_pos_of_quadratic)
open LT (rational_to_complex_linear equiv_comp_symm_coordinates ad_complexification_1 complexify_ad_mul_vec_2 combine_theta_smul theta_data_injective)
open E.ArithmeticCoordinates_2 (eval_two_relation_of_algebraic_coefficients chain_matrix_conditions_iff_descends special_dimension_map_mem mul_vec_pairing_self_adjoint exists_spanning_families_of_power_bound)
open indexed_polynomial_row (map_aeval_eq_zero_of_ker_le LieFactorIsomorphism padic_presentation_condition satisfies_polynomial_system_1)
open indexed_polynomial_row.R (AuxiliaryHypotheses InvariantLieSubalgebra exists_integral_commutator_expansion killing_pairing_ne_zero matrix_condition_iff_auxiliary invariant_lie_subalgebra_of_reduction adjoint_iff_pairing_eq chart_bound_le_of_column_choice le_linearized_chart complexified_image_mem_chart linear_map_mem_of_span mul_vec_mem_of_span commutator_mem_of_ad_mem ex_mem_closed_unit_ball complexify_quadratic_matrix_mul_vec theta_data_image complexify_fixed_by_automorphism galois_comp_mem_root_set forall_of_comp_automorphism)
open polynomial_differentiation_condition_1 (com_124)
section
variable {n n' : ℕ} {L : IntegralLieBracket n} {L' : IntegralLieBracket n'} {S : Submodule ℂ (complex_coordinate_condition n ℂ)} {e : transform_compatible n ℂ} {e' : transform_compatible n' ℂ}
  {ψ : Matrix (Fin n') (Fin n) ℂ}
end
variable {D D' : IsHypersurfacePresentation} {U : RootCorootAxioms D.n} {U' : RootCorootAxioms D'.n} {β : indexed_polynomial_row.ThetaOrbitSeparation D D'} {e : transform_compatible D.n ℂ} {e' : transform_compatible D'.n ℂ} {ψ : Matrix (Fin D'.n) (Fin D.n) ℂ}
variable (t : LieFactorIsomorphism ψ U U' β e e')
include t
omit t
theorem smooth_commutator_bound_succ (D : IsHypersurfacePresentation) : ∃ y : Fin D.n × Fin D.n → transform_compatible D.n ℤ, (∀ j a b, |y j a b| ≤ ((D.n * D.n).factorial *
    (D.n * (D.n * D.n) * ((PolynomialMethods.X.smooth_mollifier_commutator_deriv_bound D + PolynomialMethods.X.smooth_mollifier_commutator_deriv_bound D) * (PolynomialMethods.X.smooth_mollifier_commutator_deriv_bound D + PolynomialMethods.X.smooth_mollifier_commutator_deriv_bound D)) + 1) ^ (D.n * D.n) : ℕ)) ∧
    Submodule.span ℚ (Set.range fun j => (y j).map ((↑) : ℤ → ℚ)) = Subalgebra.toSubmodule (eval_two_relation_of_algebraic_coefficients D.L ℚ) :=
  (PolynomialMethods.X.exists_common_valuation_denominator D.L.c (truncated_cubic_coefficient_le D)).imp fun _ h => ⟨h.1, Submodule.ext fun ω => (h.2 ω).trans (chain_matrix_conditions_iff_descends.trans MatrixAction.commutes_ad_iff_commutes_generators).symm⟩
theorem adjoin_stable_under_automorphisms (S : Set ℂ) (f : S.Finite) (h : ∀ z ∈ S, IsIntegral ℚ z ∧ star z = z ∧ ∀ σ : ℂ ≃+* ℂ, σ z ∈ S) :
    FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) ∧ ∀ z ∈ IntermediateField.adjoin ℚ S, ∀ σ : ℂ ≃+* ℂ,
      σ z ∈ IntermediateField.adjoin ℚ S ∧ star z = z := by
  have := f.to_subtype
  refine ⟨IntermediateField.finiteDimensional_adjoin fun z m => (h z m).1, fun z m σ => ?_⟩
  induction m using IntermediateField.adjoin_induction with
  | mem z m => exact ⟨IntermediateField.subset_adjoin _ _ ((h z m).2.2 σ), (h z m).2.1⟩
  | algebraMap a => simp
  | add a b _ _ p q => exact ⟨by rw [map_add]; exact add_mem p.1 q.1, by rw [star_add, p.2, q.2]⟩
  | inv a _ p => exact ⟨by rw [map_inv₀]; exact inv_mem p.1, by rw [star_inv₀, p.2]⟩
  | mul a b _ _ p q => exact ⟨by rw [map_mul]; exact mul_mem p.1 q.1, by rw [star_mul', p.2, q.2]⟩
theorem sized_presentation_of_normalizer_reduction [PolynomialMethods.T.Sc] [PolynomialMethods.T.Sized_1 IsHypersurfacePresentation] [ReductionBounds] (quadratic_form_eq_neg_trace : differential_regularity) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) : finite_scale_index.finitary_prime_condition.T.sized_presentation_condition := fun D D' => by
  obtain ⟨Y, index_scale, hT⟩ := smooth_commutator_bound_succ D'
  have exists_alg_equiv_of_fixed_values : ∀ (ω : transform_compatible D'.n ℚ) (σ : ℂ ≃+* ℂ), ∀ z ∈ spectrum ℂ (com_124 ω), σ z ∈ spectrum ℂ (com_124 ω) := fun ω σ z m => by
    obtain ⟨x, d, e⟩ := mem_eval_image_iff.1 m
    exact mem_eval_image_iff.2 ⟨σ ∘ x, theta_data_injective σ d, by rw [← complexify_fixed_by_automorphism σ, ← theta_data_image, e, combine_theta_smul]⟩
  have antilinear_part_eq := fun j => ev ((Y j).map (↑)) fun a b => (Int.cast_abs.ge.trans (Int.cast_le.2 (index_scale j a b))).trans_eq (Int.cast_natCast _)
  obtain ⟨f1, f2⟩ := adjoin_stable_under_automorphisms (⋃ j, spectrum ℂ (com_124 ((Y j).map (↑)))) (Set.finite_iUnion fun _ => finite_spectrum _) fun z m => by
    obtain ⟨j, m⟩ := Set.mem_iUnion.1 m
    exact ⟨valuation_sum_monomials_le_one (map_map_int _) m, logarithmic_size_estimate (hT.le (Submodule.subset_span ⟨j, rfl⟩)) m, fun σ => Set.mem_iUnion.2 ⟨j, exists_alg_equiv_of_fixed_values _ σ z m⟩⟩
  have g := adjoin_image_eq_top_of_base_change (a := D'.n * D'.n * D'.n) ((Set.encard_iUnion_le_of_fintype _).trans ((Finset.sum_le_card_nsmul _ _ _ fun j _ =>
    (antilinear_part_eq j).1).trans_eq (by simp))) fun z m => (Set.mem_iUnion.1 m).elim fun j m => ⟨valuation_sum_monomials_le_one (by
      convert map_map_int (Y j) using 1; ext; simp) m, ((antilinear_part_eq j).2 z m).1, fun σ => ((antilinear_part_eq j).2 _ (exists_alg_equiv_of_fixed_values _ σ z m)).2⟩
  have derivation_eq_on_transcendence_basis : ∀ D : IsHypersurfacePresentation, 0 < (scaled_mul_mem_filtration D.L ℤ).det.natAbs := fun D => Int.natAbs_pos.2 fun z => killing_det_ne_zero (R := ℚ) D.mem (by
    rw [show scaled_mul_mem_filtration D.L ℚ = (scaled_mul_mem_filtration D.L ℤ).map (Int.cast : ℤ → ℚ) from Matrix.ext fun i j => by simp [scaled_mul_mem_filtration], ← Int.cast_det, z, Int.cast_zero])
  refine ⟨(4 * D.n).factorial * ((scaled_mul_mem_filtration D.L ℤ).det.natAbs * (scaled_mul_mem_filtration D'.L ℤ).det.natAbs), _, _, g, f1, f2,
    fun y y' U U' β e e' ψ N N' h h' t d d' => ?_⟩
  have s := invariant_lie_subalgebra_of_reduction lie_normalizer_reduction_1 h
  have s' := invariant_lie_subalgebra_of_reduction lie_normalizer_reduction_1 h'
  have p := projective_bound_of_coeff_le t h.1.2.1 s s'
  refine ⟨p, fun σ a b => exists_independent_descent t h.1.2.1 s s' σ b hT fun ω ⟨j, u⟩ z m => a z (IntermediateField.subset_adjoin _ _
    (Set.mem_iUnion.2 ⟨j, by subst u; exact m⟩)), fun T R sl =>
    ⟨mul_pos (Nat.factorial_pos _) (mul_pos (derivation_eq_on_transcendence_basis D) (derivation_eq_on_transcendence_basis D')), ?_, ?_⟩⟩
  · obtain ⟨-, ⟨q, q', q0, bracket_quadratic_form_le, -, -, k⟩, -⟩ := quadratic_form_eq_neg_trace _ _ _ _ ℂ T R e e e (killing_det_ne_zero D.mem) (killing_det_ne_zero D.mem) (zero_free_of_weighted_irreducibility p.1) sl
    exact integral_invariant_subalgebra_bound (zero_free_of_weighted_irreducibility p.1) (matrix_condition_iff_auxiliary.1 t.fac.1) s d k (mul_dvd_mul (Nat.dvd_factorial q0 bracket_quadratic_form_le) (dvd_mul_right _ _))
  · obtain ⟨-, ⟨q, q', q0, bracket_quadratic_form_le, -, -, k⟩, -⟩ := quadratic_form_eq_neg_trace _ _ _ _ ℂ T R e e' ψ (killing_det_ne_zero D.mem) (killing_det_ne_zero D'.mem) p sl
    exact integral_invariant_subalgebra_bound p (matrix_condition_iff_auxiliary.1 t.fac.2) s' d' k (mul_dvd_mul (Nat.dvd_factorial q0 bracket_quadratic_form_le) (dvd_mul_left _ _))
end finite_scale_index.finitary_prime_condition.subspace_weight
