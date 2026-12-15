import P.NumberFieldIdealCondition_M38924
import P.SubmoduleTopologyProperty_M42673

namespace NumberFieldEmbeddings_1

open Eff_100

theorem exists_additive_base_change {K : Equ_100} (X : Abe_100 K) (σ : K →+* ℂ) :
    ∃ (U : _) (t : Fin (dim X) → _) (u : _ →+ WittCoordinateLift X σ), AbelianUniformizationCondition (U := U) t u := by
  obtain ⟨c⟩ := PairedCoreHypotheses.dedekind_field_geometry K ⟨X.X, X.grp, X.proper, X.integral⟩
  obtain ⟨u, h⟩ := c.exp σ
  exact ⟨c.U, c.t, u, h.1, h.2, h.3, h.4⟩

end NumberFieldEmbeddings_1
