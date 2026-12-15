module
public import P.ExistsAnnihilatorModPrincipal_M62182

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal
theorem compl_subset_of_countable_boundary {U B : Set ℂ} (hU : IsOpen U)
    (eva_108 : U.Nonempty) (hB : B.Countable) (nonvanishing_on_closed_ball_of_frequently : closure U ⊆ B ∪ U) : Bᶜ ⊆ U := by
  have hconn : IsPreconnected Bᶜ :=
    (hB.isConnected_compl_of_one_lt_rank (by simp [Complex.rank_real_complex])).isPreconnected
  have h_loc_14297 : (Bᶜ ∩ U).Nonempty := by
    obtain ⟨x, hx⟩ := (hB.dense_compl ℝ).inter_open_nonempty U hU eva_108
    exact ⟨x, hx.2, hx.1⟩
  refine hconn.subset_of_closure_inter_subset hU h_loc_14297 ?_
  rintro x ⟨hxU, hxB⟩
  rcases nonvanishing_on_closed_ball_of_frequently hxU with h | h
  · exact absurd h hxB
  · exact h

end Corollaries_1
