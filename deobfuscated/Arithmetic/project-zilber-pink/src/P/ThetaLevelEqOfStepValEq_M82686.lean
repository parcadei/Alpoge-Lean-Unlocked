module

public import P.StepValLeShiftAddDist_M26886
public import P.EvalMemComplexityFiltration_M64247
public import P.ExistsMarkedCurveFamily_M13905
public import P.SubspaceBoundOfTrivialKernel_M29584
public import P.RatioMultiplierMono_M87874
public import P.PowUnit_M60539

@[expose] public section

noncomputable section
namespace com_125
open Ari_102 Con_101

theorem theta_level_eq_of_step_val_eq {L L' : Type} [CompleteValuedLattice L] [CompleteValuedLattice L'] {x : Mri_100 L} {y : Mri_100 L'}
    (h : ∀ a, val (x.step a) = val (y.step a)) : x.exists_computable_theta_level = y.exists_computable_theta_level :=
  Mri_100.step_val_limit_equality (l := (⊤ : Filter Unit)) tendsto_const_nhds tendsto_const_nhds fun _ a => h a

end com_125
