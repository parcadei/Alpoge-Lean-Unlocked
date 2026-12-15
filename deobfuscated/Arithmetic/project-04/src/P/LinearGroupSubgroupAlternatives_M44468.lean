module

public import P.OppositeEigenvectorCriterion_M26359
public import P.ExistsTracelessMatrixOfInvariantLine_M92354
public import P.TracelessNormalizerOrSmallProjectiveIn_M67264

@[expose] public section

namespace Corollaries_1

open scoped MatrixGroups

theorem linear_group_subgroup_alternatives (p : ℕ) [Fact p.Prime] (G : Subgroup (GL (Fin 2) (ZMod p))) :
    (∀ s : SL(2, ZMod p), (s : GL (Fin 2) (ZMod p)) ∈ G) ∨
    (¬ p ∣ Nat.card G ∧ (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G ≤ 60) ∨
    ∃ ψ : Matrix (Fin 2) (Fin 2) (ZMod p), ψ ≠ 0 ∧ ψ.trace = 0 ∧
      ∀ g ∈ G, ∃ c : ZMod p, (g : Matrix (Fin 2) (Fin 2) (ZMod p)) * ψ = c • (ψ * g) := by
  by_cases hp : p ∣ Nat.card G
  · rcases invariant_line_or_contains_special_linear G hp with wed_100 | special_linear
    · exact Or.inr (Or.inr (exists_traceless_matrix_of_invariant_line wed_100))
    · exact Or.inl special_linear
  · rcases traceless_normalizer_or_small_projective_index p G hp with ⟨J, blo_104, dif_105, hcomm⟩ | ⟨hidx, -⟩
    · refine Or.inr (Or.inr ⟨J, fun h => dif_105 (by simp [h]), blo_104, fun g hg => ?_⟩)
      rcases hcomm g hg with h | h
      · exact ⟨1, by rw [one_smul]; exact h⟩
      · exact ⟨-1, by rw [neg_one_smul]; exact h⟩
    · refine Or.inr (Or.inl ⟨hp, ?_⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hidx
      omega

end Corollaries_1
