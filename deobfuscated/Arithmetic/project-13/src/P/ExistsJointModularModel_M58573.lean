module

public import P.Full_M02596
public import P.ArithmeticAction_M35644
import P.LocalFactorEqOfGramEq_M68834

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

theorem value_direct_sum_ge_log_card : configuration_function_condition configuration_space.EventualResidueModel Z.F := by
  intro I x x' hx hx' hc p q r hp hq hr a b
  obtain ⟨p', q', r', h⟩ := Z.normal x x' hx hx'
  obtain ⟨left, prod, right⟩ := Mri_100.exists_gram_coordinates (L := Z.M.Sub Unit) h
  have norm : ∀ {y : configuration_space prime_measure_index}, y.FiniteLeftContinuousFiltration I → isi_100 (Z.F y) ^ 2 = configuration_space.pairing_eq_weighted_sum I y y := fun hy => by
    rw [(Z.rep.projection_coloring_eq eventual_residue_model_closure Z.model ⟨I, hy⟩).2, hy.norm_sq_eq_self_pairing]
  rw [matrix_family_bilinear_form, Z.rep.dist_eq_configuration_dist eventual_residue_model_closure Z.model hx hx' hc, configuration_space.dist_sq_eq_pairing_1 hc.1 hc.2.1, norm hc.1,
    norm hc.2.1] at prod
  rw [h]
  exact local_factor_eq_of_gram_eq (by rw [← left, norm hc.1, hp]) (by linarith) (by rw [← right, norm hc.2.1, hr]) a b
theorem exists_joint_modular_model {m : ℕ} (c : DisjointPrimeBlocks m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ)
    (x : κ → Fin m → configuration_space prime_measure_index) (a : κ → ℝ) (h : ∀ i j, (x i j).FiniteLeftContinuousFiltration (c.I j)) :
    Fin_101.eta_100 (M := Z.M) (⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun r => v r i) ((Z.F (c.pow (x i))).step (a i))) =
      Fin_101.eta_100 (M := Z.M) (⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun r => v r i)
        ((Z.F (configuration_space.combine_configurations (List.ofFn (x i)))).step (a i))) := by
  let X : Option κ → Fin m → configuration_space prime_measure_index := fun o => o.elim (fun _ => .exists_bounded_local_ideal_expansion) x
  have on : ∀ o j, (X o j).FiniteLeftContinuousFiltration (c.I j) := fun o j => by
    cases o
    exacts [configuration_space.empty_configuration_filtration, h _ j]
  rw [← Fin_101.column_gradient_estimate, ← Fin_101.column_gradient_estimate]
  refine Z.rep.configuration_comparison_of_matching_support eventual_residue_model_closure Z.model (fun o => configuration_space.combine_configurations (List.ofFn (X o)))
    (fun o => c.pow (X o)) (fun o => (c.eventual_residue_models_of_filtrations (on o)).2) (fun o => (c.eventual_residue_models_of_filtrations (on o)).1)
    ⟨none, c.configuration_map_basepoint.2, c.configuration_map_basepoint.1⟩ (fun o => ?_)
    (fun w s β hw => Z.finite_matrix_condition_63 c w (fun i => X (s i)) β hw fun i => on (s i)) v some a
  rw [← (c.eventual_residue_models_of_filtrations (on o)).2.place_norm_eq_zero_iff, ← (c.eventual_residue_models_of_filtrations (on o)).1.place_norm_eq_zero_iff, c.norm_pow_eq_norm_combine (on o)]

def rational_measure_action : NormalizedMeasureAction ℚ where
  M := Z.M
  mass := Z.rep.mass
  F := Z.F
  act := (Z.rep.base_preserving_action_on_lattice eventual_residue_model_closure Z.model Z.gen).choose
  ratio_multiplier_eq := (Z.rep.base_preserving_action_on_lattice eventual_residue_model_closure Z.model Z.gen).choose_spec.1
  map_step_move g x a h := (Z.rep.base_preserving_action_on_lattice eventual_residue_model_closure Z.model Z.gen).choose_spec.2 g x a h
  chain := Z.value_direct_sum_ge_log_card
  normal := Z.normal
  scale _ _ hξ hx := Z.rep.weighted_scale_eval eventual_residue_model_closure Z.model hx hξ
  add := Z.add
  lift := Z.lift
  dist_lift_eq := Z.dist_lift_eq
  power := Z.exists_joint_modular_model

end Full_1

end Ari_102
