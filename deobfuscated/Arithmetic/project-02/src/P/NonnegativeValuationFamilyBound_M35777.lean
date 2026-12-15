import P.GradedOperatorExpansion_M36065
import P.ExistsFiniteFiberOffExceptionalSet_M85140

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights

open Module
open scoped NNReal Classical

theorem nonnegative_valuation_family_bound : place_restriction_condition := by
  intro h_arg_5704 hH h_loc_1176 L Ω F _ _ _ _ _ _ t hB X b S M hM q
  let s := S.filtration_data_of_injective_cast.filter fun β => q (S.d β.1) ∧ q (S.d (S.adj_100 β).1)
  have subgroup_image_eq_orbit : ∀ β ∈ s, S.adj_100 β ∈ s := fun β hβ => Finset.mem_filter.mpr
    ⟨S.adjoint_mem_iff.mpr (Finset.mem_filter.mp hβ).1, by rw [S.pointwise_refl_eq_1]; exact (Finset.mem_filter.mp hβ).2.symm⟩
  obtain ⟨E, hs, e1, -⟩ := exists_involution_transversal S.adj_100 s subgroup_image_eq_orbit (fun β _ => S.pointwise_refl_eq_1 β)
    (fun β h => S.mem_moved_set_iff_1.mp (Finset.mem_filter.mp h).1) (fun _ => True) fun _ _ => .inl trivial
  have hE : S.admissible_finite_set E := fun β hβ => ⟨(Finset.mem_filter.mp (hs hβ)).1, (e1 β (hs hβ)).mp hβ⟩
  have hq : ∀ β ∈ S.filtration_data_of_injective_cast, β ∈ E ∨ S.adj_100 β ∈ E ↔ q (S.d β.1) ∧ q (S.d (S.adj_100 β).1) := fun β hβ =>
    ⟨fun h => (Finset.mem_filter.mp (h.elim (fun h => hs h) fun h => S.pointwise_refl_eq_1 β ▸ subgroup_image_eq_orbit _ (hs h))).2,
      fun h => or_iff_not_imp_right.mpr (e1 β (Finset.mem_filter.mpr ⟨hβ, h⟩)).mpr⟩
  have H := hH L Ω F t hB X b S M hM
  choose! c c0 c1 using fun β hβ => (H β hβ).1
  obtain ⟨S', M', e, new, h', R, hm⟩ := h_arg_5704 L Ω F t hB X b S M hM E c hE fun β hβ =>
    (H β (hE β hβ).1).2.1 _ (c0 β (hE β hβ).1) (c1 β (hE β hβ).1)
  have mat_110 : ∀ β ∈ E, M.monodromy_valuation_condition_1 b.1 β (M'.v (new β)) := fun β hβ =>
    ⟨c β, c0 β (hE β hβ).1, c1 β (hE β hβ).1, hm β hβ⟩
  refine ⟨E, S', M', e, new, hE, hq, h', R, fun j hj h i' => ?_⟩
  obtain ⟨π, ρ, h1, h2⟩ := h_loc_1176 L Ω F t hB X b S M hM j hj h
  rcases R.all i' with ⟨i, rfl⟩ | ⟨β, hβ, rfl⟩
  · exact ⟨e.ι (π i), fun f => by rw [e.v, e.v, (h1 i).2]⟩
  have n1 := (hE β hβ).1
  have power_growth_estimate_of_le_pow : ρ β ∈ S.filtration_data_of_injective_cast := S.mem_moved_set_iff_1.mpr fun h => S.mem_moved_set_iff_1.mp n1 (ρ.injective ((h2 β).2.1.trans h))
  rcases (hq _ power_growth_estimate_of_le_pow).mpr (by
    rw [← (h2 β).2.1, (h2 _).1, (h2 _).1, (h1 _).1, (h1 _).1]
    exact (hq β n1).mp (.inl hβ)) with h3 | h3
  · exact ⟨_, (h2 β).2.2 n1 _ _ (mat_110 β hβ) (mat_110 _ h3)⟩
  · exact ⟨_, (h2 β).2.2 n1 _ _ (mat_110 β hβ) (S.pointwise_refl_eq_1 (ρ β) ▸ (H _ (hE _ h3).1).2.2.2 _ (mat_110 _ h3))⟩

end w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights
