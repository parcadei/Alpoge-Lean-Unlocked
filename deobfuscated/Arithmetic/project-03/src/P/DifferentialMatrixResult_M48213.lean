module
public import P.DifferentiableThetaValue_M84769

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

private lemma theta_chart_compatibility {g N M : ℕ} {τ τ' : Matrix (Fin g) (Fin g) ℂ}
    {ε : Der_100 g M → ℂ} {κ lam : ℂ} (hκ : κ ≠ 0)
    (h_mem_1036 : ∀ c c', chart_compatible M N c c' → ε c = ε c')
    (hnz : ∀ c, ∃ c', chart_compatible M N c c' ∧ theta_value_at_level M τ c' ≠ 0)
    (complex_function_pairing : ∀ c, theta_value_at_level M τ' c = κ * ε c * theta_value_at_level M τ c)
    (h_loc_758 : theta_value_at_level M τ' = lam • theta_value_at_level M τ) (c : Der_100 g M) :
    ε c = lam / κ := by
  obtain ⟨c', h_loc_15872, eva_108⟩ := hnz c
  have h1 := complex_function_pairing c'
  rw [h_loc_758, Pi.smul_apply, smul_eq_mul] at h1
  have h2 : lam = κ * ε c' := mul_right_cancel₀ eva_108 h1
  rw [h_mem_1036 c c' h_loc_15872, h2, mul_div_cancel_left₀ _ hκ]

theorem differential_matrix_result : matrix_differential_condition := by
  intro complex_function_pairing hnz g N hN
  obtain ⟨K, hK, hKM⟩ := complex_function_pairing g N hN
  refine ⟨K, hK, fun M hM h_arg_12087 h_loc_4293 γ τ hγ hcong hτ h_loc_758 => ?_⟩
  obtain ⟨ε, -, h_mem_1036, hκ⟩ := hKM M hM h_arg_12087 h_loc_4293 γ hγ hcong
  obtain ⟨lam, homogeneous_pred, h_arg_1381⟩ := h_loc_758
  obtain ⟨κ, h_loc_8506, h_loc_5480⟩ := hκ τ hτ
  have h_loc_17384 : ∀ c, ε c = lam / κ := theta_chart_compatibility h_loc_8506 h_mem_1036
    (fun c => hnz g N M τ c hN hM h_loc_4293 hτ) h_loc_5480 h_arg_1381
  refine ⟨hγ, fun σ hσ => ?_⟩
  obtain ⟨h_arg_1405, h_arg_3597, h_arg_10192⟩ := hκ σ hσ
  refine ⟨h_arg_1405 * (lam / κ), mul_ne_zero h_arg_3597 (div_ne_zero homogeneous_pred h_loc_8506), ?_⟩
  funext c
  rw [h_arg_10192 c, h_loc_17384 c, Pi.smul_apply, smul_eq_mul]

end w_arith.AbelianHeights_1
