module
public import P.ExistsJointModularModel_M58573
public import P.DyadicValuationEq_M12870
public import P.LocalSubspaceMap_M12628

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
set_option warn.classDefReducibility false
universe u

namespace Full_1
variable (Z : Full_1)

structure Local_1 (ℓ : ℕ) where
  R : ClosedConfigurationModel configuration_space.EventualResidueModel (Z.Δ ℓ)
  act : R.T.AdmissibleSubobjectAction (configuration_permutation_subgroup prime_measure_index)
  equivariant_on_residue_models : ∀ (g : configuration_permutation_subgroup prime_measure_index) x, x.EventualResidueModel → act.app g (R.U x) = R.U (x.move g.1)
  prime_measure_data_1 : PureSubobjectMap Z.M R.T
  step_bound_eq_pairing : ∀ x b, x.EventualResidueModel → prime_measure_data_1.disjoint_average_norm_dist_bounds ((Z.F x).step b) = R.difference_eq_sum_self_pairings x b

theorem configuration_submodules_invariant : Set.range (configuration_slice configuration_space.EventualResidueModel Z.F) = configuration_submodules configuration_space.EventualResidueModel Z.F := by
  ext U
  constructor
  · rintro ⟨⟨⟨x, hx⟩, a⟩, rfl⟩
    exact ⟨x, a, hx, rfl⟩
  · rintro ⟨x, a, hx, rfl⟩
    exact ⟨(⟨x, hx⟩, a), rfl⟩

theorem exists_chart_denominator_outside_prime {ℓ : ℕ} (hℓ : ℓ.Prime) : Nonempty (Z.Local_1 ℓ) := by
  have hu : DominatedFunctional configuration_space.EventualResidueModel Z.J (Z.Δ ℓ) := ⟨Z.model.prime_family_compatible_of_local.exists_bihomogeneous_coordinates ℓ hℓ, Z.model.prime_family_compatible_of_local.le ℓ hℓ⟩
  obtain ⟨R⟩ := exists_closed_configuration_model eventual_residue_model_closure Z.model hu
  obtain ⟨act, hact⟩ := R.base_preserving_action_on_lattice eventual_residue_model_closure hu.exists_bihomogeneous_coordinates
  have hp := Z.residue_model_of_closed_configuration hℓ R
  obtain ⟨b, hb⟩ := normalized_measure_selection Z.M Z.rep.mass R.T (configuration_slice configuration_space.EventualResidueModel Z.F)
    (fun p => R.difference_eq_sum_self_pairings p.1.1 p.2) (by rw [configuration_submodules_invariant]; exact Z.gen)
    (fun p => (R.principal_part_basis_and_rank eventual_residue_model_closure hu.exists_bihomogeneous_coordinates hp p.1.2 p.2).1)
    ⟨(⟨configuration_space.exists_bounded_local_ideal_expansion, eventual_residue_model_closure.zero⟩, 0), by simp [configuration_slice, Z.rep.zero, Mri_100.zero_step],
      by simp [R.difference_eq_threshold eventual_residue_model_closure hu.exists_bihomogeneous_coordinates hp]⟩
    (fun v a => Z.residue_configuration_rank hℓ R v (fun i => (a i).1.1) (fun i => (a i).2) (fun i => (a i).1.2))
  exact ⟨{ R := R, act := act, equivariant_on_residue_models := hact, prime_measure_data_1 := b, step_bound_eq_pairing := fun x c hx => hb (⟨x, hx⟩, c) }⟩

namespace Local_1
variable {Z} {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.Local_1 ℓ)
include hℓ
theorem prime_condition_of_integral_family : D.R.T.matrix_measure_condition ℓ := D.R.prime_condition_of_integral_family hℓ eventual_residue_model_closure Z.model
theorem average_equivariant (g : configuration_permutation_subgroup prime_measure_index) {ι : Type} [Fintype ι] (S : Z.M.Sub ι) :
    D.act.app g (D.prime_measure_data_1.disjoint_average_norm_dist_bounds S) = D.prime_measure_data_1.disjoint_average_norm_dist_bounds ((Z.rational_measure_action.act.hom g).app ι S) := by
  refine D.prime_measure_data_1.average_equivariant Z.rep.mass Z.rational_measure_action.act Z.rational_measure_action.ratio_multiplier_eq D.act Z.gen ?_ g S
  rintro g U ⟨x, c, hx, rfl⟩
  have hu : DominatedFunctional configuration_space.EventualResidueModel Z.J (Z.Δ ℓ) := ⟨Z.model.prime_family_compatible_of_local.exists_bihomogeneous_coordinates ℓ hℓ, Z.model.prime_family_compatible_of_local.le ℓ hℓ⟩
  rw [D.step_bound_eq_pairing x c hx]
  erw [Z.rational_measure_action.map_step_move g x c hx]
  exact (D.R.self_pairing_move eventual_residue_model_closure hu.exists_bihomogeneous_coordinates (Z.residue_model_of_closed_configuration hℓ D.R) D.act D.equivariant_on_residue_models g hx c).trans
    (D.step_bound_eq_pairing _ c (eventual_residue_model_closure.move hx g.2)).symm
end Local_1
end Full_1

end Ari_102
