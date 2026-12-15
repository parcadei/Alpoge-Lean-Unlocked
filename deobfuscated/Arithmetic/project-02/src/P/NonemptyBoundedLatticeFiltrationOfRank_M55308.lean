module

public import P.RadiusNonneg_M69624
import P.PolynomialAtlasHypotheses_M09162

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

theorem FilteredMatrixRank.nonempty_bounded_lattice_filtration_of_rank {τ : OrderedShiftAction T} (R : τ.FilteredMatrixRank) : Nonempty τ.BoundedLatticeFiltration := by
  have hO : ∀ φ, R.exists_common_power_bound.canonical_sublattice_family.sublattice_at_level φ Unit = R.Pol_101 φ := fun φ => (R.canonical_sublattice_eq_pow φ Unit).trans (int_102.Sub.pow_unit_1 _)
  have hU : (fun p : T × ℝ => R.U p.1 ⊔ R.exists_common_power_bound.canonical_sublattice_family.sublattice_at_level p.2 Unit) = R.exists_common_power_bound.U :=
    funext fun p => congrArg (R.U p.1 ⊔ ·) (hO p.2)
  refine ⟨⟨R.exists_common_power_bound.canonical_sublattice_family, R.inertia_action_of_finite_order, R.U, R.mono, fun φ => (hO φ).symm, hU ▸ R.exists_common_power_bound.gen, fun ϑ φ l => ?_,
    fun φ ρ κ _ _ v l => ?_⟩⟩
  · simp only [hO]
    exact R.exists_common_power_bound.canonical_shift_unit ϑ (l, φ) _
  · rw [R.canonical_sublattice_eq_pow]
    exact R.rank_join_sub_card_mul φ v l
theorem nonempty_bounded_lattice_filtration_of_rank : Nonempty τ.BoundedLatticeFiltration := τ.exists_filtered_matrix_rank.elim FilteredMatrixRank.nonempty_bounded_lattice_filtration_of_rank
end OrderedShiftAction

end Ari_102
