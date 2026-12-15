module

public import P.AlgebraicIndependentOfAdjoinEqTop_M59505
import P.TorsionLatticeCriterion_M74361

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

namespace Mri_100
variable {L : Type*} [CompleteValuedLattice L]
theorem torsion_lattice_criterion (x y : Mri_100 L) : ∃ ν : Measure (ℝ × ℝ), IsFiniteMeasure ν ∧
    ∀ a b, ν.real (Set.Ici a ×ˢ Set.Ici b) = val (x.step a ⊓ y.step b) :=
  ContinuousMeasures.torsion_lattice_criterion x y
def theta_add_two_smul (x y : Mri_100 L) : Measure (ℝ × ℝ) := (torsion_lattice_criterion x y).choose
def exists_computable_theta_level (x : Mri_100 L) : Measure ℝ := (theta_add_two_smul x x).map Prod.fst
def mul_volume_ball_le_lintegral_of_circle_average (x : Mri_100 L) : ℝ := ∫ a, a ∂x.exists_computable_theta_level
def filtration_degree (deg : L → ℝ) (x : Mri_100 L) : ℝ :=
  (∫ a in Set.Ioi (0:ℝ), deg (x.step a)) + ∫ a in Set.Iic (0:ℝ), (deg (x.step a) - deg ⊤)
end Mri_100
def Mri_100.exists_maximal_ideal_of_valuation {L : Type*} [CompleteValuedLattice L] (y : Mri_100 L) : Mri_100 L := y.represents_ultralimit_scalar_action (-y.mul_volume_ball_le_lintegral_of_circle_average)

end Ari_102
