module

public import P.PolynomialAtlasIndexCondition_M01166

@[expose] public section

namespace w_arith.scalar_extension_condition_1.FramePoleData

open Polynomial

theorem finite_polynomial_absolute_value_bound : local_height_condition_4 := by
  intro h_loc_2669 h_loc_14542 k A _ _ _ F α s b ν Q r e e' hr hQ hν scaled_root_bound
  obtain ⟨hmono, -, hmul⟩ := h_loc_2669 k A F
  have hC := (h_loc_14542 k A F).2.1
  classical
  have key : ∀ t : Finset α, (∀ i ∈ t, ν i ∈ F.level e') → (∀ i ∈ t, ν i * Q.eval (b i) = 1) →
      ∃ V ∈ filtered_polynomial_submodule F (t.card * (e + e')), (∏ i ∈ t, (X - C (b i))) ∣ 1 - V * Q := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact fun _ _ => ⟨0, zero_mem _, by simp⟩
    | insert i t hi ih =>
      intro hν scaled_root_bound
      obtain ⟨V, hV, hdvd⟩ := ih (fun j hj => hν j (Finset.mem_insert_of_mem hj))
        (fun j hj => scaled_root_bound j (Finset.mem_insert_of_mem hj))
      have h_loc_3788 := hC _ _ (hν i (Finset.mem_insert_self i t))
      refine ⟨V + C (ν i) - V * C (ν i) * Q, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hi]
        refine sub_mem (add_mem (hmono (by nlinarith) hV) (hmono (by nlinarith) h_loc_3788)) ?_
        exact hmono (le_of_eq (by ring)) (hmul _ _ _ _ (hmul _ _ _ _ hV h_loc_3788) hQ)
      · have coefficient_linear_map_3 : X - C (b i) ∣ 1 - C (ν i) * Q := by
          rw [dvd_iff_isRoot]
          simp [scaled_root_bound i (Finset.mem_insert_self i t)]
        rw [Finset.prod_insert hi,
          show 1 - (V + C (ν i) - V * C (ν i) * Q) * Q = (1 - C (ν i) * Q) * (1 - V * Q) by ring]
        exact mul_dvd_mul coefficient_linear_map_3 hdvd
  obtain ⟨V, hV, hdvd⟩ := key s hν scaled_root_bound
  exact ⟨V, hmono (Nat.mul_le_mul_right _ hr) hV, hdvd⟩

end w_arith.scalar_extension_condition_1.FramePoleData
