module
public import P.AffineChartToSections_M13684

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

theorem dedekind_valuation_estimate : canonical_height_condition_1 := by
  intro eva_108 g M hM τ hτ L _ i F _ _ ρ hρ O
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ
    (fun c => O.valuation (evaluation_coordinate hM ρ c)) ⟨standard_derivation_conditions hM, Finset.mem_univ _⟩
  refine ⟨b, fun c => ?_⟩
  have h0 : evaluation_coordinate hM ρ b ≠ 0 := eva_108 g M hM τ hτ L i F ρ hρ b
  have hpos : 0 < O.valuation (evaluation_coordinate hM ρ b) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr h0)
  rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ hpos]
  exact hb c (Finset.mem_univ c)

end w_arith.AbelianHeights_1
