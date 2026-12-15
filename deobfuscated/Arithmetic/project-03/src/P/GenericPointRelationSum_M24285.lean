import P.CoreDimensionBound_M70493
import P.OrbitTermInr_M08914
import P.EvalSmulOfHomogeneousTernary_M82021
import P.AdjointOrbitDenominatorBound_M88036

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix w_arith.AbelianHeights_1 w_arith.AbelianHeights_1.RealPolynomialCoordinates MvPolynomial

private theorem generic_point_relation_sum {g N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (h : Adj_101 Ω) (a : V (Fin g)) :
    theta_coordinates N Ω (eve_101 Ω a) = ex (-(complex_of_rooted_direction_system a.1 ⬝ᵥ eve_101 Ω a)) • fun b => complex_relation_coefficient b * exi_109 N Ω a b := by
  funext b
  have e := congrFun (orbit_term_inr (P := (Ω, eve_101 Ω a)) h b) (.inl (.inl true))
  simp only [theta_value_derivative_vector, matrix_polynomial_eval, Sum.isRight_inr, ite_true, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, theta_summand_1,
    quadratic_feature_vector, one_mul] at e
  rw [theta_coordinates, e, Pi.smul_apply, smul_eq_mul, generic_point_eq_orbit_eval h, theta_term_translation h.1, ← mul_assoc, mul_mul_mul_comm,
    ← ex_add, neg_add_cancel, ex_zero_3, one_mul]

theorem polynomial_parameter_spec : polynomial_bound_condition_6 core_dimension_bound_1 := by
  intro g N k hN h₂ hk
  refine ⟨Nat.mul_pos hN hk, fun τ G h hG hz z => ?_⟩
  have even := even_iff_two_dvd.2 h₂
  obtain ⟨P, hP⟩ := Adj_101.exists_continuous_linear_equiv_uniformization h
  obtain ⟨a, rfl⟩ := P.surjective z
  have link (a) : eval (theta_coordinates N τ (eve_101 τ a)) G = 0 ↔
      eval (fun b => complex_relation_coefficient b * exi_109 N τ a b) G = 0 := by
    rw [generic_point_relation_sum h, eval_smul_of_homogeneous_ternary hG, mul_eq_zero_iff_left (pow_ne_zero _ (ex_ne_zero_2 _))]
  rw [hP, link]
  by_contra ne
  obtain ⟨l, hl⟩ := (Wei_100.eval (x := fun a b => complex_relation_coefficient b * exi_109 N τ a b) (w := 1)
    (fun b => (Wei_100.const _).mul (weighted_frame_generic_point h even b)) hG).adjoint_orbit_denominator_bound h even (Nat.mul_pos hN hk).ne'
    dvd_rfl (Function.ne_iff.2 ⟨a, ne⟩)
  refine hl ((link _).1 ?_)
  rw [torsion_card_le_degree_pow, scale_estimate_real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
  exact hz l.1 l.2

end NumberFieldEmbeddings_1
