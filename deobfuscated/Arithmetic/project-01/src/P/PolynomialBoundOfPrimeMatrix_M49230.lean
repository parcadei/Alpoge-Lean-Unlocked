import P.WittColumnTransform_M32587

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses

theorem polynomial_bound_of_prime_matrix : witt_support_weight_bounds → support_weight_lower_bound → is_homogeneous_relation → coeff_mem_of_weight_threshold →
    witt_column_eval_mem_product → phase_action_mv_polynomial_hypothesis := by
  intro hG h_le_1228 h_exists_20 h_arg_8777 hSE special_linear h_loc_6968 h_mem_389 p _ m Γ θ B T d c K S ι κ η _ _ _ _ _ _ _ Q x ν w 𝔅 I k
    hΓ h_loc_19980 hB hQ h_arg_1830 hlo_136 h_le_2504 hidx hlo_166
  obtain ⟨G, h1, h2, h3, h4⟩ := hG h_loc_6968 p m Γ θ d K S ι κ Q x 𝔅 I k hΓ hQ h_le_2504 hidx
  rw [h1 ν]
  refine hSE special_linear p m c d K S ι κ η ν w 𝔅 k G hlo_136 ?_ h4
  refine h_arg_8777 h_exists_20 h_mem_389 p m B d K _ ι (coefficient_submodule 𝔅) G h_loc_19980 hB h3 ?_
  intro a ha e he
  rw [h2 a] at he
  refine h_le_1228 p m B T K _ ι κ Q (WittCoordinateLift.map C x) (universal_witt_matrix p m S ι κ) a k I ha h_arg_1830 hlo_166 e ?_
  rw [MvPolynomial.mem_support_iff]
  intro h0
  exact he (h0 ▸ (coefficient_submodule 𝔅).zero_mem)

end w_arith.FixedDegree_1
