import P.FiniteIndexData_M55195

namespace w_arith.AllDegreesForm_1.height_bound_with_error

theorem number_field_logarithm : field_tower_condition_3 := by
  intro hT hV P m k N f hf ε hε
  obtain ⟨U, B, hU⟩ := hV P m k N f hf ε hε
  refine ⟨U, ((9 * B * B.factorial : ℕ) : ℝ), fun d => ?_⟩
  intro F _ _ hd φ
  have h1 := hU d F hd φ
  have h2 := hT B F
  subst hd
  simp only [recursive_complexity_bound, log_discriminant] at h2
  beta_reduce at h1 ⊢
  linarith

end w_arith.AllDegreesForm_1.height_bound_with_error
