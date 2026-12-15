import P.RationalUltrascale_M62789

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Loc

open Module IntermediateFieldIndependence_2 Val
open scoped NNReal Classical

theorem matrix_valuation_comparison_2 : matrix_entry_bound_3 := by
  intro T L Ω F _ _ _ _ _ _ t₀ hB X b S M hM β a h
  have hC := T.exists_map_of_projective_relations.has_100
  have eq_of_power_products_eq := T.loc.local_finite_submodule_condition L Ω F t₀ hB X b
  obtain ⟨u, u0, u1, -, mem_subfield_of_algebraic_sequence⟩ := (T.exists_map_of_projective_relations.form.valuation_independence_1 L Ω F t₀ hB X b S M hM β 1 (X.D a)).2.2.2
  have e := mem_subfield_of_algebraic_sequence (by
    rw [AnalyticLocalSection.complex_differentiable_iff_antilinear_zero, zpow_one]
    exact ((eq_of_power_products_eq.1 _ _ (eq_of_power_products_eq.2 S M.toResidueValuationFamily hM.toCompatibleValuationReductions _).1).2 a).trans h.2.1)
  rw [zpow_one, zpow_one, mul_comm, T.loc.local_finite_submodule L Ω F t₀ hB X b S M hM _ a h.2.1] at e
  obtain ⟨symmetric_shear_conjugation, g1⟩ := (T.loc.skel L S).2.2.1 β
  rw [(T.loc.skel L S).2.1] at g1
  rw [e]
  refine ⟨fun h1 => ?_, fun hn h1 => ?_⟩
  · have d0 : (S.X β.1).D (M.red β.1 a) ≠ 0 :=
      (S.X β.1).deriv_ne_zero_of_order_one_1 hC.field_algebra_condition hC.continuous_polynomial_eq hC.field_algebra_condition_10 β.2 h1
    refine ⟨mul_ne_zero (mul_ne_zero d0 symmetric_shear_conjugation) u0, ?_⟩
    rw [hC.intermediate_field_polynomial_condition_holds_6 _ _ _ _ _ (mul_ne_zero d0 symmetric_shear_conjugation) u0, hC.intermediate_field_polynomial_condition_holds_6 _ _ _ _ _ d0 symmetric_shear_conjugation, u1, g1, hC.field_extension_condition_11 _ _ _ _ _ h1]
    split_ifs <;> simp
  · obtain ⟨-, -, -, -, c1, c2, -, -, curve_point_vanishing_of_fiber_hypotheses, -⟩ := T.exists_map_of_projective_relations.integral_matrix_condition_23 L _ (S.X β.1) β.2 _ (β.2.rec_101 hC.algebraic_extension_condition_3)
    have := (curve_point_vanishing_of_fiber_hypotheses 1 1 ((S.X β.1).D (M.red β.1 a))).mpr ((c1 _ _).mpr fun l hl => by
      rw [zpow_one, c2, (c1 2 _).mp h1 _ (by omega), mul_zero])
    rw [if_pos hn] at g1
    exact β.2.place_order_antitone (by omega) (β.2.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 (β.2.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 this (.inr g1.ge)) (.inr u1.ge))

end w_arith.ValuedFieldExtensions_5.Loc
