module
public import P.IsComputable_M56867
public import P.BoundedExtensionConditionHolds_M42768

@[expose] public section

namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
open w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds

namespace effective_construction_condition

theorem lift_of_iterate_bound {G G' : ℕ → ℕ} (hG : Num_100 G) (i : ℕ) (h : ∀ b, jump_1^[i + 1] G b ≤ G' b) :
    Lift (jump_1^[i] G) G' := by
  refine ⟨hG.prime_power_window_iterate_jump_1 i, fun b => ?_⟩
  have hl : (jump_1^[i] G)^[99] b ≤ jump_1 (jump_1^[i] G) b := by
    simpa using (hG.prime_power_window_iterate_jump_1 i).iterate_pow_le_jump (i := 1) (by norm_num) b
  rw [← Function.iterate_succ_apply' jump_1 i G] at hl
  exact hl.trans (h b)

end effective_construction_condition

open effective_construction_condition in
theorem effective_construction_of_general_bound (all : computability_condition_19) : effective_construction_condition := by
  intro A hA G' hG'
  have h_loc_20694 : Local_1 (jump_1^[9] A) := hA.2.2.1 _ fun b => by simpa using hA.1.iterate_jump_le_add 0 9 b
  exact Moc_101.bounded_extension_condition_holds _ _ (lift_of_iterate_bound hA.1 9 hG') h_loc_20694.1.1 h_loc_20694.1.2.2.2.2.2.2.2.2.1
    (all A hA _ fun _ => le_rfl).1

end w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
