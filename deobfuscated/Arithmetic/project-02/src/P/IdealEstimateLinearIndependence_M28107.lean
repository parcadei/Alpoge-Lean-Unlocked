import P.NumberFieldIndependenceConditionHolds_M24622

namespace w_arith.AllDegreesForm_1
open NumberField Module NumberField.mixedEmbedding

private lemma degree_exponential_bound_pos_1 (F : Type) [Field F] [NumberField F] : 0 < degree_exponential_bound F := by
  unfold degree_exponential_bound
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  positivity

theorem ideal_estimate_linear_independence : integral_basis_linear_independence_condition := by
  intro F _ _ I N hI hN hnorm
  set μ := degree_exponential_bound F
  have hμ : 0 < μ := degree_exponential_bound_pos_1 F
  obtain ⟨u, hu, h_loc_8553⟩ := number_field_independence_condition_holds F I N hI hN hnorm
    (mixedSpaceOfRealSpace (fun w => 2 * μ * N w))
  refine ⟨u, hu, fun w => ?_⟩
  have hx : normAtPlace w (mixedSpaceOfRealSpace (fun w => 2 * μ * N w)) = 2 * μ * N w :=
    normAtPlace_mixedSpaceOfRealSpace (by have := hN w; positivity)
  have hu' : normAtPlace w (mixedEmbedding F u) = w u := normAtPlace_apply w u
  have h1 := normAtPlace_add_le w
    (mixedSpaceOfRealSpace (fun w => 2 * μ * N w) - mixedEmbedding F u) (mixedEmbedding F u)
  have h2 := normAtPlace_add_le w (mixedSpaceOfRealSpace (fun w => 2 * μ * N w))
    (-(mixedSpaceOfRealSpace (fun w => 2 * μ * N w) - mixedEmbedding F u))
  rw [sub_add_cancel, hx, hu'] at h1
  rw [← sub_eq_add_neg, sub_sub_cancel, hx, normAtPlace_neg, hu'] at h2
  have := h_loc_8553 w
  constructor <;> linarith

end w_arith.AllDegreesForm_1
