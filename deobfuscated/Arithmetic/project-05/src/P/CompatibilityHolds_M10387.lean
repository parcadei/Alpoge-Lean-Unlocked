import P.ModelHeightCondition_M51804

namespace w_arith.Variants_1.ExplicitInequalities_1.NaturalArithmetic_1.CommonFormallyEtaleHypersurfaceChart
open w_arith.ridout_form_condition w_arith.E.finite_set_log_bound

namespace filtered_model_lift_transfer

theorem parameter_bound_spec (q t : ℕ) :
    ValuationOperatorBounds.polynomial_size_bound_add_three q ≤ degree_growth_parameter_bound_1 q t ∧ marked_ideal_order q t ≤ degree_growth_parameter_bound_1 q t ∧ 20 ≤ degree_growth_parameter_bound_1 q t := by
  have hs : ValuationOperatorBounds.polynomial_size_bound_add_three q = 7 * q + 40 := by
    simp only [ValuationOperatorBounds.polynomial_size_bound_add_three, ValuationOperatorBounds.polynomial_size_bound_8, ValuationOperatorBounds.add_four, ValuationOperatorBounds.polynomial_degree_growth_bound_1]; ring
  have hl : degree_growth_parameter_bound_1 q t = 6 * (t + 1) * (q + 1) * (ValuationOperatorBounds.polynomial_size_bound_add_three q + 1) := rfl
  rw [hl, marked_ideal_order, hs]
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [Nat.zero_le (q * t), Nat.zero_le t, Nat.zero_le q]

end filtered_model_lift_transfer

theorem compatibility_holds : filtered_model_lift_transfer := by
  intro d q t _ hm hκ
  obtain ⟨exists_bounded_automorphy_factor_1, h_loc_14562, h_le_6659⟩ := filtered_model_lift_transfer.parameter_bound_spec q t
  have e : polynomial_complexity_bound_of_functions d q t = theta_table_size d q (marked_ideal_order q t) (ValuationOperatorBounds.polynomial_size_bound_add_three q) (degree_growth_parameter_bound_1 q t) (degree_growth_bound_5 q t)
      (degree_growth_parameter_bound q t) := rfl
  have specialize_coefficients : degree_growth_bound_2 d q t = d + q + degree_growth_parameter_bound_1 q t := rfl
  rw [e]
  generalize degree_growth_bound_2 d q t = y at hm hκ specialize_coefficients ⊢
  generalize degree_growth_parameter_bound q t = κ at hκ ⊢
  generalize degree_growth_bound_5 q t = m at hm ⊢
  generalize degree_growth_parameter_bound_1 q t = l at exists_bounded_automorphy_factor_1 h_loc_14562 h_le_6659 specialize_coefficients ⊢
  generalize marked_ideal_order q t = r at h_loc_14562 ⊢
  generalize ValuationOperatorBounds.polynomial_size_bound_add_three q = s at exists_bounded_automorphy_factor_1 ⊢
  have hy : 20 ≤ y := by omega
  have n₀ := @nat_bound_of_large_parameter 0 y hy
  have n := @nat_bound_of_large_parameter 1 y hy
  have Y : rooted_direction_relation 0 y 0 y := filtered_model_lift_of_le_pow Nat.lt_two_pow_self.le
  have L : rooted_direction_relation 0 y 0 l := Y.hei_100 (by omega)
  have D : rooted_direction_relation 0 y 0 d := Y.hei_100 (by omega)
  have Q : rooted_direction_relation 0 y 0 q := Y.hei_100 (by omega)
  have S : rooted_direction_relation 0 y 0 s := Y.hei_100 (by omega)
  have R : rooted_direction_relation 0 y 0 r := Y.hei_100 (by omega)
  have M : rooted_direction_relation 0 y 6 m := filtered_model_lift_of_le_pow (by omega)
  have FreeGradedGenerators := M.add (n₀ 1)
  have T := (n₀ 8).mul (FreeGradedGenerators.pow 2)
  have K' := ((n₀ 4).mul Q).mul FreeGradedGenerators
  have C := FreeGradedGenerators.mul (((n₀ 2).mul T).mul (L.add S))
  have G : rooted_direction_relation 0 y 14 (number_field_size_bound_1 s l m) :=
    ((T.mul L).hei_100 (Nat.mul_le_mul_left _ (Nat.sub_le _ _))).mono (by decide)
  have A : rooted_direction_relation 0 y 16 (lifting_degree_bound q s l m) := (K'.mul G).mono (by decide)
  have E : rooted_direction_relation 1 y 42 (lifting_degree_bound q s l m + κ + 1) := by
    have E' : rooted_direction_relation 1 y 42 (lifting_degree_bound q s l m + (κ + 1)) := (A.up.add hκ).mono (by decide)
    rwa [← add_assoc] at E'
  have P : rooted_direction_relation 1 y 44 (geometric_stage_bound d q s l m κ (d + 1)) :=
    ((((n 8).mul D.up).compare_scaled_points (D.add (n₀ 1))).mul E).mono (by decide)
  have Z : rooted_direction_relation 0 y 22 (arithmetic_growth_bound q m + arithmetic_degree_bound_4 s l m + lifting_degree_bound q s l m) := ((K'.add C).add A).mono (by decide)
  have F := ((((n 100).mul D.up).mul Q.up).mul (R.up.pow 4)).mul (Z.up.add P)
  exact F.mono (by decide)

end w_arith.Variants_1.ExplicitInequalities_1.NaturalArithmetic_1.CommonFormallyEtaleHypersurfaceChart
