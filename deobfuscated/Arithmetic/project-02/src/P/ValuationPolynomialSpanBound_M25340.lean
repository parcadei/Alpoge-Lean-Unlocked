import P.NormalLevelSubgroup_M70914
import P.SupportPartialDegreeAdd_M13587

namespace w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion

open Module TensorProduct
open scoped NNReal Classical

theorem valuation_polynomial_span_bound : polynomial_reduction_condition_12 := by
  intro hC hD k F _ _ _ _ X hg Q o y d a a' A hS hB m m' s hs
  set E : CartierDivisor k F := .single o m + .single y m' with h_loc_18443
  set E' : CartierDivisor k F := .single o (m + 1) + .single y (m' + 2) with h_arg_9805
  have h_loc_108 : ∀ P, E' P = E P + (if o = P then 1 else 0) + (if y = P then 2 else 0) := by
    intro P
    simp only [h_loc_18443, h_arg_9805, Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> ring
  have hif : ∀ P, (0 : ℤ) ≤ if o = P then 1 else 0 := fun P => by split_ifs <;> norm_num
  have h_loc_45 : ∀ P, (0 : ℤ) ≤ if y = P then 2 else 0 := fun P => by split_ifs <;> norm_num
  have hmono : galois_double_theta_translate k E ≤ galois_double_theta_translate k E' := theta_translate_mono hC.algebraic_extension_condition_1 (Finsupp.le_def.2 fun P => by
    have := h_loc_108 P; have := hif P; have := h_loc_45 P; omega)
  have has_deriv_at_radial_eval : ∀ u ∈ galois_double_theta_translate k E, a u ∈ galois_double_theta_translate k E' := by
    intro u hu
    rw [hC.algebraic_extension_condition_1] at hu ⊢
    intro P
    have hz := P.rec_101 hC.algebraic_extension_condition_3
    obtain ⟨h1, h2, -⟩ := (hD k F X P P.exists_bounded_homogeneous_reduction hz).1 d a hS.1
    have h_loc_5202 := h_loc_108 P
    by_cases h_loc_15097 : P = y
    · have hay : P.finrank_le_sum_local_contributions (-1) (a P.exists_bounded_homogeneous_reduction) := by
        rw [h_loc_15097]; exact Or.inr (by rw [hS.2.1])
      have hg1 := h1 (-1) (by norm_num) hay _ u (hu P)
      rw [if_pos h_loc_15097.symm] at h_loc_5202
      have := hif P
      exact P.place_order_antitone (by omega) hg1
    · have h_loc_22316 : y ≠ P := fun h => h_loc_15097 h.symm
      have ha0 : P.finrank_le_sum_local_contributions 0 (a P.exists_bounded_homogeneous_reduction) := hS.2.2 P h_loc_15097
      rw [if_neg h_loc_22316] at h_loc_5202
      by_cases h_loc_10913 : o = P
      · have := h1 0 (by norm_num) ha0 _ u (hu P)
        rw [if_pos h_loc_10913] at h_loc_5202
        exact P.place_order_antitone (by omega) this
      · have h_loc_1940 : E P = 0 := by simp [h_loc_18443, h_loc_10913, h_loc_22316]
        rw [if_neg h_loc_10913, h_loc_1940] at h_loc_5202
        have hu0 := hu P
        rw [h_loc_1940, neg_zero] at hu0
        rw [h_loc_5202, add_zero, add_zero, neg_zero]
        exact h2 ha0 u hu0
  refine box_induction (p := fun s => ∃ s' ∈ box (galois_double_theta_translate k E') (galois_double_theta_translate k E'), Q.ι s' = A (Q.ι s)) ?_ ?_ hs
  · intro u hu q hq
    refine ⟨a u ⊗ₜ[k] q + u ⊗ₜ[k] a q,
      Submodule.add_mem _ (tmul_mem_box (has_deriv_at_radial_eval u hu) (hmono hq)) (tmul_mem_box (hmono hu) (has_deriv_at_radial_eval q hq)), ?_⟩
    rw [map_add, FrameFields.tensor_embedding_apply, FrameFields.tensor_embedding_apply, FrameFields.tensor_embedding_apply, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      hB.1, hB.2.1, hB.2.2]
    ring
  · rintro s t ⟨s', hs', e1⟩ ⟨t', ht', e2⟩
    exact ⟨s' + t', Submodule.add_mem _ hs' ht', by rw [map_add, map_add, map_add, e1, e2]⟩

end w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion
