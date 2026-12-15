import P.DirectionalValuationData_M17190

namespace w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1

theorem subfield_valuation_of_linear_independence : valuation_comparison_principle := by
  intro exists_bihomogeneous_coordinates differential_continuity_4 _ weierstrass_ratio_bound continuous_derivative_bound n X _ U β hU hβ h ε hε
  have hα : U.IsMeromorphicUnitAtCusp U.α :=
    Submodule.subset_span (exists_bihomogeneous_coordinates.germ_control_of_bounded_norm (n + 1) X U hU.1).2.2.2.2.2.2.1
  have h_loc_2946 : (0 : ℝ) < ε / 2 := by positivity
  have hsum : U.IsMeromorphicUnitAtCusp ((ε / 2) • U.α + β) :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ hα) hβ
  have key : 0 < U.compact_chart_density_gluing ((ε / 2) • U.α + β) := by
    rcases h with h | h
    · have ht := h (2 / ε) (by positivity)
      have h_loc_3113 : U.IsMeromorphicUnitAtCusp (U.α + (2 / ε) • β) :=
        Submodule.add_mem _ hα (Submodule.smul_mem _ _ hβ)
      have eval_weighted_homogeneous_smul_1 := (differential_continuity_4 n X U _ hU h_loc_3113).2.1 (ε / 2) h_loc_2946
      have heq : (ε / 2) • (U.α + (2 / ε) • β) = (ε / 2) • U.α + β := by
        ext x
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp
      rw [← heq, eval_weighted_homogeneous_smul_1]
      exact mul_pos (pow_pos h_loc_2946 _) ht
    · have h_loc_2874 := weierstrass_ratio_bound n X U hU
      have hle := (continuous_derivative_bound n X Empty U (fun i => i.elim) hU (fun i => i.elim)).2 ((ε / 2) • U.α) β
        (Submodule.smul_mem _ _ hα) hβ h
      rw [(differential_continuity_4 n X U U.α hU hα).2.1 (ε / 2) h_loc_2946, h_loc_2874.2.1] at hle
      exact lt_of_lt_of_le (mul_pos (pow_pos h_loc_2946 _) (Nat.cast_pos.mpr h_loc_2874.1)) hle
  have h_loc_9220 := (differential_continuity_4 n X U _ hU hsum).2.2.2.2.2.2.1 key (ε / 2) h_loc_2946
  convert h_loc_9220 using 1
  ext x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1
