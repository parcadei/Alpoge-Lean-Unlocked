module

public import P.DistLeOfRareResidueError_M97387
public import P.EventuallyNormSubFderivLeSecondVariabl_M36795
public import P.SiegelUniformizationCompEquiv_M13429

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantResidueModel
open Ari_102 MetricCone Had_100 PrimeLocalAnalysis com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : Ext L}

theorem quadruple_pair_of_bounded {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {T : characteristic_locus → Γ} {T' : characteristic_locus → Δ}
    (hT : siegel_uniformization_1 (exi_114 T T')) {A B : Set h.W.M.F} (hA : ∀ y ∈ A, bou_100 T y) (hB : ∀ z ∈ B, bou_100 T' z) :
    quadruple_pair_condition h A B := by
  obtain ⟨g, I, I', hd, hI, hI'⟩ := FiniteWeights_9.exists_reindex_disjoint_dependencies (FiniteAverages.indep_of_joint_uniformization hT)
  exact ⟨g, I, I', hd, fun y hy => ((hA y hy).smul g).supported_on_of_depends_on hI, fun z hz => ((hB z hz).smul g).supported_on_of_depends_on hI'⟩

end ExtendedRiemannHypothesis_1.EquivariantResidueModel
