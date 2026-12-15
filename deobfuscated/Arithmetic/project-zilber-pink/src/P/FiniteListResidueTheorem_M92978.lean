import P.FiniteListCondition_M08194

noncomputable section
namespace w_arith.E.PrimeListAlgorithms.InseparableResidueComparison
open Ari_102
open Ari_102.Pri_101 (BoundedLatticePairs RationalUltrascale)

theorem atlas_evaluation_bound (T : w_arith.FiniteVariableData) (s : RationalUltrascale) {𝔏 : Type} [Lattice 𝔏] (val : EtaleSolution T → 𝔏) :
    (G.RationalUltrascale.Pol_101 T.dep s (V := WittCoordinateLift T)).eval val ≤ (G.RationalUltrascale.M T.dep s (V := WittCoordinateLift T)).eval val := by
  rw [G.RationalUltrascale.Pol_101, BoundedLatticePairs.eval_inf]
  exact inf_le_left

theorem eval_sum_le_majorant (T : w_arith.FiniteVariableData) (s : RationalUltrascale) {𝔏 : Type} [Lattice 𝔏] (val : EtaleSolution T → 𝔏)
    (a : w_arith.SevenIndexConstraint T.ι (WittCoordinateLift T)) :
    (G.RationalUltrascale.S T.dep s a).eval val ≤ (G.RationalUltrascale.M T.dep s (V := WittCoordinateLift T)).eval val := by
  cases a <;>
  · rw [G.RationalUltrascale.S, BoundedLatticePairs.eval_sup, BoundedLatticePairs.eval_inf]
    exact sup_le inf_le_left (atlas_evaluation_bound T s val)

theorem finite_list_residue_theorem : finite_list_condition_3 := by
  intro T s 𝔏 _ val b x
  rw [up, BoundedLatticePairs.eval_bind_2]
  induction x with
  | atom a => exact eval_sum_le_majorant T s val _
  | sup x y ih ih' => exact sup_le ih ih'
  | inf x y ih _ => exact inf_le_left.trans ih

theorem generator_lattice_pair_bound (T : w_arith.FiniteVariableData) (s : RationalUltrascale) {𝔏 : Type} [Lattice 𝔏] (val : EtaleSolution T → 𝔏)
    (β : G.FilteredNilpotentGenerators T.dep) :
    (G.RationalUltrascale.generator_lattice_pairs T.dep s β (V := WittCoordinateLift T)).eval val ≤ val ⟨(0 : WittCoordinateLift T), 0, Pi.single β 1, 0⟩ := by
  rw [G.RationalUltrascale.generator_lattice_pairs, BoundedLatticePairs.eval_inf, BoundedLatticePairs.eval_atom_1, BoundedLatticePairs.eval_atom_1]
  exact inf_le_right

theorem prime_modular_list : finite_list_reduction := by
  intro T s 𝔏 _ val β
  have hβ : β ∈ (Finset.univ : Finset (G.FilteredNilpotentGenerators T.dep)).toList := Finset.mem_toList.2 (Finset.mem_univ β)
  unfold G.RationalUltrascale.M
  split
  · next h =>
    rw [h] at hβ
    exact absurd hβ List.not_mem_nil
  · next β₀ l h =>
    rw [h] at hβ
    have hle := (BoundedLatticePairs.le_combined_eval_iff val).1
      (le_refl ((BoundedLatticePairs.combine_lattice_pairs (G.RationalUltrascale.generator_lattice_pairs T.dep s β₀ (V := WittCoordinateLift T)) (l.map (G.RationalUltrascale.generator_lattice_pairs T.dep s))).eval val))
    rcases List.mem_cons.1 hβ with rfl | hm
    · exact hle.1.trans (generator_lattice_pair_bound T s val _)
    · exact (hle.2 _ (List.mem_map_of_mem hm)).trans (generator_lattice_pair_bound T s val _)

end w_arith.E.PrimeListAlgorithms.InseparableResidueComparison
