import P.ExistsPrimeLeOfDerivativeDetNotMem_M87236
import P.ExistsPositiveTraceRatio_M89270
import P.PadicComplexValuationPartialDeriv_M97688
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.analytic_line_restriction
open Matrix Complex finite_scale_index.L finite_scale_index.polynomial_differentiation_condition_1 finite_scale_index.polynomial_differentiation_condition_1.A
open W (BoundedCentralizerWitness valuative_differential_condition ThetaLevelHypotheses bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation)
open analytic_on_complex_ball (differential_height_family_condition sum_100 smooth_continuity_condition_2 local_parameter)
open analytic_on_complex_ball.P (exists_bounded_polynomial_coefficients)
open Z.PolynomialDifferentials_2 (lift_satisfies_family_condition)
variable {H D : IsHypersurfacePresentation} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {z : complex_coordinate_condition D.n ℝ} {q : ℚ} {l : transform_compatible D.n ℚ} {γ : matrix_transformation_group D.n} {γ' : matrix_transformation_group H.n}
theorem linear_independence_of_integrality (cn : smooth_continuity_condition_2) (k : zilber_pink_height_conjecture) (split_frame_polynomial_bound : differential_integrality_property) : automorphy_factor_power_identity_1 := fun n q => by
  refine ⟨q.den * n.factorial, max 1 q.num.natAbs * n.factorial, by positivity, by positivity, fun D H l φ z exi_145 _ i opposite_eigenvalues_mul_eq_one s t => ?_⟩
  have h := affine_lie_embedding_of_filtration s t
  have q0 := Rat.num_pos.2 (scaling_factor_pos s t)
  have norm_bound_operator_action : (q.den : ℝ) * q = (max 1 q.num.natAbs : ℕ) := by
    rw [max_eq_right (Int.natAbs_pos.2 q0.ne'), Nat.cast_natAbs, abs_of_pos q0]
    exact_mod_cast q.den_mul_eq_num
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := exists_affine_pullback_unit_bound h cn k
  refine ⟨fun f => ⟨up k s i opposite_eigenvalues_mul_eq_one, fun ⟨F, a, b⟩ => (h.integral_of_derivation_valuation_bounds k a).imp fun G c => ⟨c.1, fun y m => (b y m).trans (c.2 y m)⟩⟩,
    u ^ (q.den * n.factorial), pow_mem (S := analytic_on_complex_ball.P.intertwining_condition H) u1 _, analytic_on_complex_ball.P.mem_of_eq_on_domain (pow_mem (S := analytic_on_complex_ball.P.intertwining_condition H) mem_subfield_of_algebraic_sequence _)
      fun y _ => (inv_pow _ _).symm, fun y m => ⟨?_, fun γ g γ' e f => ?_⟩⟩
  · rw [pow_mul (sum_100 H y), ← h.norm_leading_coeff_mul_le.sum_100 cn rfl norm_bound_operator_action m, ← pow_mul, Pi.pow_apply, norm_pow, pow_right_comm, ← mul_pow, (triple_sub_one_mul_eq_zero y m).2.1]
    rfl
  have a := lift_satisfies_family_condition (((canonical_heights D 3).1 γ).1 g).1
  have b := lift_intertwining_and_commutation s g e f m
  have c := (triple_sub_one_mul_eq_zero y m).2.2 _ (arithmeticAction_1 γ' y) (Z.PolynomialDifferentials_2.product_automorphism_of_real_1 a.1) (mul_vec_affine_eq b.1 y ▸ Z.PolynomialDifferentials_2.real_pair_transform_of_mul_vec a (h.mem y m))
  have d := exists_galois_equivariant_injection (D := analytic_on_complex_ball.P.norm_leading_coeff_mul_le (h.mem _ exists_bounded_polynomial_coefficients)) h.norm_leading_coeff_mul_le cn rfl norm_bound_operator_action (mem_level_of_point _ g)
    (exists_prime_le_of_derivative_det_not_mem split_frame_polynomial_bound s.hom.1 s.hom.2.1 (fun x => (s.hom.2.2 x).1) g e fun y m => (lift_intertwining_and_commutation s g e f m).2) b.1 exi_145 m
  rw [local_parameter_eq_complexification, local_parameter_eq_complexification, Pi.pow_apply, Pi.pow_apply, ← mul_pow]
  exact (congrArg (· ^ _) c).trans ((mul_pow _ _ _).trans (congrArg (· * _) d))
end finite_scale_index.is_adjoint_weight_basis.analytic_line_restriction
