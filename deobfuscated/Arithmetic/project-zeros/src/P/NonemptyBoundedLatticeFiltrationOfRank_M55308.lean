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
  have hO (φ : ℝ) : R.exists_common_power_bound.canonical_sublattice_family.sublattice_at_level φ Unit = R.Pol_101 φ := by rw [R.canonical_sublattice_eq_pow, int_102.Sub.pow_unit_1]
  have hatom : (fun p : T × ℝ => R.U p.1 ⊔ R.exists_common_power_bound.canonical_sublattice_family.sublattice_at_level p.2 Unit) = R.exists_common_power_bound.U :=
    funext fun p => by rw [hO]; rfl
  have hgen : R.exists_common_power_bound.canonical_sublattice_family.GeneralPosition_1 fun p : T × ℝ => R.U p.1 ⊔ R.exists_common_power_bound.canonical_sublattice_family.sublattice_at_level p.2 Unit :=
    (congrArg (R.exists_common_power_bound.canonical_sublattice_family.GeneralPosition_1 (A := T × ℝ)) hatom).mpr R.exists_common_power_bound.gen
  exact ⟨{
    N := R.exists_common_power_bound.canonical_sublattice_family
    inertia_action_of_finite_order := R.inertia_action_of_finite_order
    U := R.U
    mono := R.mono
    shift_origin := fun φ => (hO φ).symm
    gen := hgen
    shift := fun ϑ φ l => by
      have e : (⟨_, hgen.1 (l, φ)⟩ : R.exists_common_power_bound.canonical_sublattice_family.L Unit) = ⟨_, R.exists_common_power_bound.gen.1 (l, φ)⟩ :=
        Subtype.ext (congrFun hatom (l, φ))
      rw [e, hO]
      exact (R.exists_common_power_bound.canonical_shift_unit ϑ (l, φ) _).trans (R.subspace_transform_pair ϑ (l, φ))
    value := fun φ ρ κ _ _ v l => by rw [R.canonical_sublattice_eq_pow]; exact R.rank_join_sub_card_mul φ v l }⟩

theorem nonempty_bounded_lattice_filtration_of_rank : Nonempty τ.BoundedLatticeFiltration :=
  τ.exists_filtered_matrix_rank.elim fun R => R.nonempty_bounded_lattice_filtration_of_rank
end OrderedShiftAction

end Ari_102
