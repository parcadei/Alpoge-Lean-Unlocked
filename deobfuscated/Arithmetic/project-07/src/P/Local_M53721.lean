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
  exact ⟨fun ⟨p, h⟩ => ⟨p.1.1, p.2, p.1.2, h.symm⟩, fun ⟨x, a, hx, h⟩ => ⟨(⟨x, hx⟩, a), h.symm⟩⟩

theorem exists_chart_denominator_outside_prime {ℓ : ℕ} (hℓ : ℓ.Prime) : Nonempty (Z.Local_1 ℓ) := by
  have hf := Z.model.dominated_functional_of_prime hℓ
  obtain ⟨R⟩ := exists_closed_configuration_model eventual_residue_model_closure Z.model hf
  obtain ⟨a, ha⟩ := R.base_preserving_action_on_lattice eventual_residue_model_closure hf.exists_bihomogeneous_coordinates
  have hp := Z.residue_model_of_closed_configuration hℓ R
  obtain ⟨b, hb⟩ := normalized_measure_selection Z.M Z.rep.mass R.T (configuration_slice configuration_space.EventualResidueModel Z.F) (fun p => R.difference_eq_sum_self_pairings p.1.1 p.2)
    (fun ι _ => by rw [Z.configuration_submodules_invariant]; exact Z.gen ι)
    (fun p => (R.principal_part_basis_and_rank eventual_residue_model_closure hf.exists_bihomogeneous_coordinates hp p.1.2 p.2).1)
    ⟨(⟨_, eventual_residue_model_closure.zero⟩, 0), by
      change (Z.F configuration_space.exists_bounded_local_ideal_expansion).step 0 = ⊤
      rw [Z.rep.zero]
      exact if_pos le_rfl, (R.difference_eq_threshold eventual_residue_model_closure hf.exists_bihomogeneous_coordinates hp 0).trans (if_pos le_rfl)⟩
    fun v a => Z.residue_configuration_rank hℓ R v (fun i => (a i).1.1) (fun i => (a i).2) fun i => (a i).1.2
  exact ⟨⟨R, a, ha, b, fun x β hx => hb (⟨x, hx⟩, β)⟩⟩

namespace Local_1
variable {Z} {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.Local_1 ℓ)
include hℓ
theorem prime_condition_of_integral_family : D.R.T.matrix_measure_condition ℓ := D.R.prime_condition_of_integral_family hℓ eventual_residue_model_closure Z.model
theorem average_equivariant (g : configuration_permutation_subgroup prime_measure_index) {ι : Type} [Fintype ι] (S : Z.M.Sub ι) :
    D.act.app g (D.prime_measure_data_1.disjoint_average_norm_dist_bounds S) = D.prime_measure_data_1.disjoint_average_norm_dist_bounds ((Z.rational_measure_action.act.hom g).app ι S) := by
  refine D.prime_measure_data_1.average_equivariant Z.rep.mass Z.rational_measure_action.act Z.rational_measure_action.ratio_multiplier_eq D.act Z.gen ?_ g S
  rintro g _ ⟨x, b, hx, rfl⟩
  have e : (Z.rational_measure_action.act.hom g).app Unit ((Z.F x).step b) = (Z.F (x.move g.1)).step b :=
    Z.rational_measure_action.map_step_move g x b hx
  refine Eq.trans ?_ (congrArg D.prime_measure_data_1.disjoint_average_norm_dist_bounds e).symm
  rw [D.step_bound_eq_pairing x b hx, D.step_bound_eq_pairing _ b (hx.move g.2)]
  exact D.R.self_pairing_move eventual_residue_model_closure (Z.model.dominated_functional_of_prime hℓ).exists_bihomogeneous_coordinates (Z.residue_model_of_closed_configuration hℓ D.R) D.act D.equivariant_on_residue_models g hx b
end Local_1
end Full_1

end Ari_102
