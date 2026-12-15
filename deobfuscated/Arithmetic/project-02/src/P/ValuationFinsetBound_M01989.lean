import P.GradedOperatorExpansion_M36065
import P.ExistsFiniteFiberOffExceptionalSet_M85140

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights

open Module
open scoped NNReal Classical

theorem valuation_finset_bound : place_extension_condition_11 := by
  intro G K hT hP L Ω F _ _ _ _ _ _ t hB X b S M hM T hL
  let s := S.filtration_data_of_injective_cast.filter fun β => (S.adj_100 β).1 ∈ T ∧ S.val (S.adj_100 β).1 = 2
  have nonproportional_of_distinct_unit_residues : ∀ β ∈ s, S.nonproportional_of_distinct_unit_residues β ∈ s ∧ S.nonproportional_of_distinct_unit_residues β ≠ β ∧ S.nonproportional_of_distinct_unit_residues (S.nonproportional_of_distinct_unit_residues β) = β := by
    intro β hβ
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hβ
    obtain ⟨f1, f2, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine⟩ := (K.skel L S).2.2.2.1 β h1 h2.2
    exact ⟨Finset.mem_filter.mpr ⟨f1, by rwa [(lie_bracket_matrix_intertwine _ (S.adjoint_mem_iff.mpr f1)).mpr (.inr rfl)]⟩, f2, map_ring_bifiltration_exp_mul_exp⟩
  obtain ⟨r, hr, r1, -⟩ := exists_involution_transversal S.nonproportional_of_distinct_unit_residues s (fun β h => (nonproportional_of_distinct_unit_residues β h).1) (fun β h => (nonproportional_of_distinct_unit_residues β h).2.2)
    (fun β h => (nonproportional_of_distinct_unit_residues β h).2.1) (fun _ => True) fun _ _ => .inl trivial
  have A : ∀ β ∈ s, ∃ (p p' : F) (c : Ω), M.polynomial_direction_condition_1 β p ∧ M.polynomial_direction_condition_1 (S.nonproportional_of_distinct_unit_residues β) p' ∧ c ≠ 0 ∧ eta_100 (b.1 c) = M.value_direct_sum_ge_log_card β ∧
      p * p' = algebraMap Ω F c := fun β hβ =>
    have h := Finset.mem_filter.mp hβ
    hP L Ω F t hB X b S M hM β h.1 h.2.2 (hL.small _ h.2.1).1 (hL.level_seven_fiber_relations β h.1 h.2.1 (nonproportional_of_distinct_unit_residues β hβ).2.1)
  have B : ∀ β ∈ S.filtration_data_of_injective_cast, (S.adj_100 β).1 ∈ T → ∃ p, M.polynomial_direction_condition_1 β p := fun β hβ h =>
    (hT L Ω F t hB X b S M hM β hβ).1 (hL.small _ h).1
  choose! p p' c h1 h2 h3 h4 h5 using A
  choose! q hq using B
  have lt : ∀ β ∈ s, b.1 (c β) < 1 := fun β hβ => (ratio_multiplier_pos_iff ((map_ne_zero _).mpr (h3 β hβ))).mp (by
    rw [h4 β hβ]
    exact add_pos ((K.coord L Ω F t hB X b S M hM β).2.2.2 (Finset.mem_filter.mp hβ).1).1
      ((K.coord L Ω F t hB X b S M hM _).2.2.2 (Finset.mem_filter.mp (nonproportional_of_distinct_unit_residues β hβ).1).1).1)
  refine ⟨fun β => if β ∈ r then p β else if β ∈ s then p' (S.nonproportional_of_distinct_unit_residues β) else q β, fun β hβ h_mem_2083 => ?_⟩
  by_cases hs : β ∈ s
  · obtain ⟨f1, -, map_ring_bifiltration_exp_mul_exp⟩ := nonproportional_of_distinct_unit_residues β hs
    by_cases h : β ∈ r
    · simp only [if_pos h, if_neg ((r1 β hs).mp h), if_pos f1, map_ring_bifiltration_exp_mul_exp]
      exact ⟨h1 β hs, fun _ => ⟨c β, h3 β hs, lt β hs, h4 β hs, h5 β hs⟩⟩
    · simp only [if_neg h, if_pos hs, if_pos (not_not.mp ((r1 β hs).not.mp h))]
      refine ⟨by simpa only [map_ring_bifiltration_exp_mul_exp] using h2 _ f1, fun _ => ⟨c _, h3 _ f1, lt _ f1, ?_, (mul_comm _ _).trans (h5 _ f1)⟩⟩
      rw [h4 _ f1, AnalyticLocalSection.value_direct_sum_ge_log_card, AnalyticLocalSection.value_direct_sum_ge_log_card, map_ring_bifiltration_exp_mul_exp, add_comm]
  · simp only [if_neg hs, if_neg fun h => hs (hr h)]
    refine ⟨hq β hβ h_mem_2083, fun hf => (hs (Finset.mem_filter.mpr ⟨hβ, h_mem_2083, ((hL.small _ h_mem_2083).2.resolve_left ?_)⟩)).elim⟩
    intro h1
    unfold FiniteFieldFamily.nonproportional_of_distinct_unit_residues at hf
    split_ifs at hf with h
    · obtain ⟨γ, g1, g2, lift_compatibility_of_intertwining⟩ := h
      exact g2 (S.adjoint_relation_injective_1 (Finset.card_le_one.mp h1.le _ (Finset.mem_filter.mpr ⟨S.adjoint_mem_iff.mpr g1, lift_compatibility_of_intertwining⟩) _
        (Finset.mem_filter.mpr ⟨S.adjoint_mem_iff.mpr hβ, rfl⟩)))
    · exact hf rfl

end w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights
