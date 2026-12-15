module
public import P.CompareCompatibleMatrixImages_M43053

@[expose] public section

theorem w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound.ideal_parameter_polynomial_bound : w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound.polynomial_growth_condition_5 := by
  intro h_loc_122 h_loc_18302 h_le_1859 hCD h_arg_318 hPR h_loc_5647 hIn h_arg_3734 h_arg_7487 σ ν ζ φ _ _ _ _ n k hn hk
  classical
  obtain ⟨k', hk'⟩ := hIn h_arg_3734 h_loc_18302 σ ν ζ φ n k hn hk
  have h_le_3868 : 0 < w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound.period_growth_bound_1 n k k' (Fintype.card σ) (Fintype.card ν) (Fintype.card ζ)
      (Fintype.card φ) := by
    unfold w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound.period_growth_bound_1
    positivity
  obtain ⟨κ, hκ⟩ :=
    h_arg_7487 (w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound.IndependentTriple σ ν φ) (w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound.linear_transform_condition ζ φ) (Option σ) φ n _ hn h_le_3868
  refine ⟨κ, fun m => ?_⟩
  obtain ⟨h_arg_8124, h_loc_19311, hM⟩ := hκ m
  exact ⟨_, _, h_loc_122 h_loc_18302 h_le_1859 hCD h_arg_318 hPR h_loc_5647 σ ν ζ φ n k k' _ κ m h_arg_8124 h_loc_19311 hn hk hk' hM le_rfl⟩
