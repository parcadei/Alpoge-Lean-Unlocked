import P.RationalUltrascale_M62789

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Loc

open Module IntermediateFieldIndependence_2 Val
open scoped NNReal Classical

theorem modular_independence_criterion : bounded_embedding_set_of_rank_conditions := by
  intro T h1 h2 L Ω F _ _ _ _ _ _ t hB X b hg η hη
  obtain ⟨C, rfl⟩ := T.exists_map_of_projective_relations.family L Ω F t hB X
  obtain ⟨S, M, hM, hS, -⟩ := T.exists_map_of_projective_relations.der_100 L Ω F t hB hg C b
  let r : ℝ≥0 := ⟨Real.exp (-η), (Real.exp_pos _).le⟩
  have tendsto_inv_pow_at_top_zero : r ≠ 0 := fun h => (Real.exp_pos (-η)).ne' (congrArg NNReal.toReal h)
  have r1 : eta_100 r = η := (congrArg Neg.neg (Real.log_exp _)).trans (neg_neg η)
  have co := T.loc.coord L Ω F t hB C.X b S M hM.pre
  have x0 : ∀ β, M.v (S.adj_100 β).1 (M.par β) ≠ 0 := fun β => (map_ne_zero _).mpr fun h => by
    have := (co β).2.2.1
    simp [h] at this
  obtain ⟨μ, c0, c1, c2⟩ := AbsoluteValueExtensionPoint.exists_continuous_integral_sandwich hB b (max_lt ((Finset.sup_lt_iff (f := fun β => M.v (S.adj_100 β).1
    (M.par β)) (s := S.filtration_data_of_injective_cast) one_pos).mpr fun β h => (ratio_multiplier_pos_iff (x0 β)).mp ((co β).2.2.2 h).1)
    ((ratio_multiplier_pos_iff tendsto_inv_pow_at_top_zero).mp (r1 ▸ hη)))
  have valuation_det_le_of_span : b.1 μ ≠ 0 := (map_ne_zero _).mpr c0
  obtain ⟨S₁, M₁, U, a1, a2⟩ := h1 L Ω F t hB C.X b S M hM.pre hS μ c0 c2 fun β h => not_le.mp fun h' =>
    (((Finset.le_sup (f := fun β => M.v (S.adj_100 β).1 (M.par β)) h).trans (le_max_left _ _)).trans_lt c1).not_ge
      ((multiplier_le_iff (x0 β) valuation_det_le_of_span).mp h')
  obtain ⟨S₂, M₂, E, a3, le_one_sub_inv_mul⟩ := h2 L Ω F t hB C.X b S₁ M₁ a1 U μ c0 c2 a2
  exact ⟨S₂, M₂, E, μ, T.loc.fill L Ω F t hB C.X b S₂ M₂ a3, le_one_sub_inv_mul,
    r1 ▸ (multiplier_le_iff valuation_det_le_of_span tendsto_inv_pow_at_top_zero).mpr ((le_max_right _ _).trans c1.le)⟩

end w_arith.ValuedFieldExtensions_5.Loc
