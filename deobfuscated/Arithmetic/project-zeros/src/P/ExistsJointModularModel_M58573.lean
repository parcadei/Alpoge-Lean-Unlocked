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
  intro I x x' hx hx' hc p q r hp hpq hq a b
  obtain ⟨p', q', r', h⟩ := Z.normal x x' hx hx'
  obtain ⟨h₁, h₂, h₃⟩ := Mri_100.exists_gram_coordinates (x := Z.F x) (y := Z.F x') h
  have e := dist_sq_eq_symm_integral (Z.F x) (Z.F x')
  rw [Z.rep.dist_eq_configuration_dist eventual_residue_model_closure Z.model hx hx' hc, configuration_space.dist_sq_eq_pairing_1 hc.1 hc.2.1] at e
  rw [(Z.rep.projection_coloring_eq eventual_residue_model_closure Z.model hx).2, hc.1.norm_sq_eq_self_pairing] at h₁ e
  rw [(Z.rep.projection_coloring_eq eventual_residue_model_closure Z.model hx').2, hc.2.1.norm_sq_eq_self_pairing] at h₃ e
  exact (h a b).trans (local_factor_eq_of_gram_eq (by linarith) (by linarith) (by linarith) a b)
theorem exists_joint_modular_model {m : ℕ} (c : DisjointPrimeBlocks m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ)
    (x : κ → Fin m → configuration_space prime_measure_index) (a : κ → ℝ) (h : ∀ i j, (x i j).FiniteLeftContinuousFiltration (c.I j)) :
    Fin_101.eta_100 (M := Z.M) (⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun r => v r i) ((Z.F (c.pow (x i))).step (a i))) =
      Fin_101.eta_100 (M := Z.M) (⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun r => v r i)
        ((Z.F (configuration_space.combine_configurations (List.ofFn (x i)))).step (a i))) := by
  classical
  let y : Option κ → Fin m → configuration_space prime_measure_index := fun o => o.elim (fun _ => configuration_space.exists_bounded_local_ideal_expansion) x
  have hy : ∀ o j, (y o j).FiniteLeftContinuousFiltration (c.I j) := fun o j =>
    match o with | none => configuration_space.empty_configuration_filtration | some i => h i j
  have key := Z.rep.configuration_comparison_of_matching_support eventual_residue_model_closure Z.model (fun o => configuration_space.combine_configurations (List.ofFn (y o)))
    (fun o => c.pow (y o)) (fun o => (c.eventual_residue_models_of_filtrations (hy o)).2) (fun o => (c.eventual_residue_models_of_filtrations (hy o)).1)
    ⟨none, c.configuration_map_basepoint.2, c.configuration_map_basepoint.1⟩ (fun o => by
      rw [← (c.eventual_residue_models_of_filtrations (hy o)).2.place_norm_eq_zero_iff, ← (c.eventual_residue_models_of_filtrations (hy o)).1.place_norm_eq_zero_iff, c.norm_pow_eq_norm_combine (hy o)])
    (fun v' o β wed_100 => Z.finite_matrix_condition_63 c v' (fun i => y (o i)) β wed_100 fun i j => hy _ _) v some a
  simp only [int_102.Sub.is_unit_of_specialized_block_matrix, Finset.sup_univ_eq_iSup] at key
  exact key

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
