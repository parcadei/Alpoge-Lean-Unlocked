import P.WittWeightMatrix_M64578

noncomputable section
namespace w_arith.AllDegreesForm_1.CMFieldProperties_1
open Ari_102 Ari_102.Pri_101 w_arith.AllDegreesForm_1

namespace weighted_residue_eval_val_eq

def exists_common_power_bound {α : Type} : BoundedLatticePairs α → List α
  | .atom a => [a]
  | .sup x y => exists_common_power_bound x ++ exists_common_power_bound y
  | .inf x y => exists_common_power_bound x ++ exists_common_power_bound y

theorem parametrization_of_common_power_bound {α : Type} (x : BoundedLatticePairs α) : x.box_parametrization_principle (· ∈ exists_common_power_bound x) := by
  induction x with
  | atom a => exact List.mem_singleton_self a
  | sup x y ih ih' =>
    exact ⟨ih.mono fun _ h => List.mem_append_left _ h, ih'.mono fun _ h => List.mem_append_right _ h⟩
  | inf x y ih ih' =>
    exact ⟨ih.mono fun _ h => List.mem_append_left _ h, ih'.mono fun _ h => List.mem_append_right _ h⟩

end weighted_residue_eval_val_eq

open weighted_residue_eval_val_eq in
theorem prime_congruence_of_residue (h₁ : prime_residue_field_condition_2) (h₂ : lattice_eval_val_eq_of_step_comparison) : weighted_residue_eval_val_eq := by
  intro p _ _ W n ζ ξ κ l ι A _ _ _ _ dep Z w σ x hc int_109 hw
  obtain ⟨E, hE, mab_100⟩ := hc.transport (τ := fun _ : Fin (exists_common_power_bound x).length => G.NormalizedWeightCoordinates dep) Z (Matrix.of w)
    (fun i => witt_weight_matrix dep ((exists_common_power_bound x).get i).y)
    (fun i => G.wt dep ((exists_common_power_bound x).get i).s ((exists_common_power_bound x).get i).t) int_109 hw fun i => (h₁ p dep _ w).1
  refine ⟨E, hE, (h₂ x (fun a => ξ E (witt_weight_matrix dep a.y) (G.wt dep a.s a.t))
    (fun a => ξ Z (Matrix.of (G.exists_fraction_of_adjoin_eq dep a.y w)) (G.wt dep a.s a.t)) (fun a => a.β * σ) ?_).symm⟩
  intro ε hε
  obtain ⟨Φ, -, hΦ, -, -, hn⟩ := mab_100 ε hε
  refine ⟨(Φ.app Unit : _), fun u => hΦ Unit u, (parametrization_of_common_power_bound x).mono fun a ha c => ?_⟩
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  have hi := hn i
  rw [← (h₁ p dep ((exists_common_power_bound x).get i).y w).2] at hi
  exact ⟨hi.1 c, hi.2 c⟩

end w_arith.AllDegreesForm_1.CMFieldProperties_1
