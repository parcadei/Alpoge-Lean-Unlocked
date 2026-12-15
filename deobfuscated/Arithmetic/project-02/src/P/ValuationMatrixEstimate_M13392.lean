import P.RationalUltrascale_M62789

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Loc

open Module IntermediateFieldIndependence_2 Val
open scoped NNReal Classical

theorem valuation_matrix_estimate : matrix_valuation_bound_3 := by
  intro sk L Ω F _ _ _ _ S S' M M' e T two mem_succ_of_bounded_iteration out
  have nd : ∀ β, β ∈ S'.filtration_data_of_injective_cast ↔ e.up β ∈ S.filtration_data_of_injective_cast := fun β => by
    rw [S'.mem_moved_set_iff_1, ← e.up.injective.ne_iff, mem_succ_of_bounded_iteration, FiniteFieldFamily.next]
    split_ifs with h
    · have : e.up β ∈ S.filtration_data_of_injective_cast := S.mem_moved_set_iff_1.mpr fun h' => out β.1 (by rwa [h', e.fst] at h)
      exact iff_of_true ((sk L S).2.2.2.1 _ this (two _ h)).2.1 this
    · exact S.mem_moved_set_iff_1.symm
  refine ⟨nd, fun i => ?_⟩
  rw [(sk L S).1, (sk L S').1, e.prime_matrix_condition_of_siegel_geometry]
  congr 2
  refine Finset.card_bij (fun β _ => e.up β) (fun β h => ?_) (fun _ _ _ _ h => e.up.injective h) fun γ h => ?_
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨(nd β).mp h1, by rw [e.fst, h2]⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
    obtain ⟨β, rfl⟩ := e.exists_theta_mem_mul_with_smul_identity γ i h2
    exact ⟨β, Finset.mem_filter.mpr ⟨(nd β).mpr h1, e.ι.injective (by rw [← e.fst, h2])⟩, rfl⟩

end w_arith.ValuedFieldExtensions_5.Loc
