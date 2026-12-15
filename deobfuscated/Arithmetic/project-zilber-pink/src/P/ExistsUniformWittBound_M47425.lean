module
public import P.NonemptyBoundedLatticeFiltrationOfRank_M55308
public import P.BasePreservingActionOnLattice_M17746

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
set_option warn.classDefReducibility false
universe u

namespace OrderedShiftAction
variable {T : Type} [Preorder T] (τ : OrderedShiftAction T)

theorem exists_uniform_witt_bound_2 : Nonempty τ.Real := by
  obtain ⟨P⟩ := τ.nonempty_bounded_lattice_filtration_of_rank
  obtain ⟨C, ⟨e⟩⟩ := CommensurableSublatticeFamily.exists_divisor_specialization P.N P.inertia_action_of_finite_order
  exact P.exists_uniform_witt_bound_2 e

end OrderedShiftAction

end Ari_102
