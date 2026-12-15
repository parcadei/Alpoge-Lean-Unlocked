import P.WittCoordinateLift_M64596

noncomputable section

namespace ExplicitBounds_1.determinant_system_condition
open Ari_102 w_arith w_arith.E.PrimeListAlgorithms
open Ari_102.Pri_101 (BoundedLatticePairs RationalUltrascale)

private theorem ultrascale_lattice_eval_le (T : w_arith.FiniteVariableData) (s : RationalUltrascale) {𝔏 : Type} [Lattice 𝔏]
    (val : EtaleSolution T → 𝔏) (a : w_arith.SevenIndexConstraint T.ι (WittCoordinateLift T)) :
    (G.RationalUltrascale.S T.dep s a).eval val ≤ (G.RationalUltrascale.M T.dep s : BoundedLatticePairs (EtaleSolution T)).eval val := by
  cases a <;>
  · rw [G.RationalUltrascale.S, BoundedLatticePairs.eval_sup, BoundedLatticePairs.eval_inf, G.RationalUltrascale.Pol_101, BoundedLatticePairs.eval_inf]
    exact sup_le inf_le_left inf_le_left

theorem eval_up_le (T : w_arith.FiniteVariableData) (s : RationalUltrascale) {𝔏 : Type} [Lattice 𝔏]
    (val : EtaleSolution T → 𝔏) (b : Bool) (x : BoundedLatticePairs (w_arith.SevenIndexConstraint T.ι T.V)) :
    (up T s b x).eval val ≤ (G.RationalUltrascale.M T.dep s : BoundedLatticePairs (EtaleSolution T)).eval val := by
  rw [up, BoundedLatticePairs.eval_bind_2]
  induction x with
  | atom a => exact ultrascale_lattice_eval_le T s val _
  | sup x y ih ih' => exact sup_le ih ih'
  | inf x y ih _ => exact inf_le_left.trans ih

theorem lattice_eval_le_generator (T : w_arith.FiniteVariableData) (s : RationalUltrascale) {𝔏 : Type} [Lattice 𝔏]
    (val : EtaleSolution T → 𝔏) (β : G.FilteredNilpotentGenerators T.dep) :
    (G.RationalUltrascale.M T.dep s : BoundedLatticePairs (EtaleSolution T)).eval val ≤ val ⟨0, 0, Pi.single β 1, 0⟩ := by
  have hβ := Finset.mem_toList.2 (Finset.mem_univ β)
  have h_le_2305 (β : G.FilteredNilpotentGenerators T.dep) :
      (G.RationalUltrascale.generator_lattice_pairs T.dep s β : BoundedLatticePairs (EtaleSolution T)).eval val ≤ val ⟨0, 0, Pi.single β 1, 0⟩ := by
    rw [G.RationalUltrascale.generator_lattice_pairs, BoundedLatticePairs.eval_inf, BoundedLatticePairs.eval_atom_1, BoundedLatticePairs.eval_atom_1]
    exact inf_le_right
  unfold G.RationalUltrascale.M
  split
  · next h => simp [h] at hβ
  · next β₀ l h =>
    rw [h] at hβ
    refine le_trans ?_ (h_le_2305 β)
    rcases List.mem_cons.1 hβ with rfl | hm
    · exact ((BoundedLatticePairs.le_combined_eval_iff val).1 le_rfl).1
    · exact ((BoundedLatticePairs.le_combined_eval_iff val).1 le_rfl).2 _ (List.mem_map_of_mem hm)

theorem eval_atom_le_bound (T : w_arith.FiniteVariableData) (s : RationalUltrascale) {𝔏 : Type} [Lattice 𝔏]
    (val : EtaleSolution T → 𝔏) (r : w_arith.WeightedFiniteSupport T.ι T.V) :
    (up T s false (.atom (.c r.ω r.γ))).eval val ≤
        (up T s false (r.K T.o)).eval val ∧
      ∀ f ∈ r.pl, (up T s false f.P).eval val ⊓
          (up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))).eval val
              ≤
        (up T s false (r.K T.o)).eval val := by
  simp only [up, BoundedLatticePairs.eval_bind_2]
  refine ⟨((BoundedLatticePairs.fold_eval_le_iff _).1 le_rfl).1, fun f hf => ?_⟩
  rw [← BoundedLatticePairs.eval_inf]
  exact ((BoundedLatticePairs.fold_eval_le_iff _).1 le_rfl).2 _ (List.mem_map_of_mem hf)

end ExplicitBounds_1.determinant_system_condition
