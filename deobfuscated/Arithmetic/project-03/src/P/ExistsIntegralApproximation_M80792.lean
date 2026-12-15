module
public import P.Kappa3_M07010
public import P.IntegralConditionKappa_M88079

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField

theorem complex_degree_constant_le (d : ℕ) : kappa32_1 d ≤ kappa3_1 d := by
  unfold kappa32_1 kappa3_1
  nlinarith

theorem exists_integral_approximation_1 : fueter_polya_conjecture := by
  intro d F _ _ hd x
  obtain ⟨a, ha, h_loc_8553⟩ := integral_condition_kappa d F hd
    (fun w => w.embedding x) (fun w hw => by
      rw [← InfinitePlace.embedding_of_isReal_apply hw, Complex.ofReal_im])
  refine ⟨⟨a, ha⟩, fun w => ?_⟩
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have exh_100 : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have := Real.log_nonneg hD
    linarith
  have hC : (kappa32_1 d : ℝ) ≤ kappa3_1 d := by exact_mod_cast complex_degree_constant_le d
  calc w (x - ((⟨a, ha⟩ : 𝓞 F) : F))
      = ‖w.embedding x - w.embedding a‖ := by
        rw [← InfinitePlace.norm_embedding_eq, map_sub]
    _ ≤ Real.exp (kappa32_1 d * (1 + Real.log |(discr F : ℝ)|)) := h_loc_8553 w
    _ ≤ Real.exp (number_field_degree_constant F d) := by
        rw [Real.exp_le_exp, number_field_degree_constant]
        exact mul_le_mul_of_nonneg_right hC exh_100

end w_arith.Roth_1.Subspace_1
