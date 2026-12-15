module

public import P.TendstoCenteredValueLog_M53265
public import P.UniformCriterionIffCongruent_M12953
import P.ConfigurationConstraintLocalIdealExpan_M53094

@[expose] public section

noncomputable section
namespace Ari_102.FiniteConfigurations

variable {I : Finset indexed_three_by_three_matrix} {E : Finset ℝ}

theorem locality_of_renaming {x : configuration_space indexed_three_by_three_matrix} (hx : Local_1 I E x) {g : Equiv.Perm (local_residue_space indexed_three_by_three_matrix)}
    (hg : Renaming g I) : Local_1 I E (x.move g) := by
  obtain ⟨hc, hi⟩ := FiniteMeasureMatrices.configuration_constraint_move ⟨hx.1, hx.2.1⟩ hg
  refine ⟨hc, hi, hx.2.2.1, fun s t hs hst hE => ?_⟩
  simp only [configuration_space.move, hx.2.2.2 s t hs hst hE]

theorem local_add {x x' : configuration_space indexed_three_by_three_matrix} (hx : Local_1 I E x) (hx' : Local_1 I E x') :
    Local_1 I E (x.add x') := by
  obtain ⟨hc, hi⟩ := Finset.union_self I ▸ FiniteMeasureMatrices.configuration_constraint_add ⟨hx.1, hx.2.1⟩ ⟨hx'.1, hx'.2.1⟩
  refine ⟨hc, hi, hx.2.2.1, fun s t hs hst hE => ?_⟩
  simp only [configuration_space.add, not_le.mpr hs, not_le.mpr (hs.trans_le hst), ↓reduceIte,
    hx.2.2.2 s t hs hst hE, hx'.2.2.2 s t hs hst hE]

end Ari_102.FiniteConfigurations
