import P.FiniteListCondition_M08194

noncomputable section
namespace w_arith.E.PrimeListAlgorithms.InseparableResidueComparison
open Ari_102
open Ari_102.Pri_101 (BoundedLatticePairs RationalUltrascale)

theorem upper_lattice_evaluation_le (T : w_arith.FiniteVariableData) (s : RationalUltrascale) {𝔏 : Type} [Lattice 𝔏] (val : EtaleSolution T → 𝔏)
    (b : Bool) (x₀ : BoundedLatticePairs (w_arith.SevenIndexConstraint T.ι T.V)) (l : List (BoundedLatticePairs (w_arith.SevenIndexConstraint T.ι T.V))) :
    (up T s b x₀).eval val ≤ (up T s b (BoundedLatticePairs.fold_lattice_pairs x₀ l)).eval val ∧
      ∀ x ∈ l, (up T s b x).eval val ≤ (up T s b (BoundedLatticePairs.fold_lattice_pairs x₀ l)).eval val := by
  simp only [up, BoundedLatticePairs.eval_bind_2]
  exact (BoundedLatticePairs.fold_eval_le_iff _).1 (le_refl _)

theorem prime_residue_list_theorem : lifted_relation_eval_bounds := by
  intro T s 𝔏 _ val r
  obtain ⟨h₀, hl⟩ := upper_lattice_evaluation_le T s val false (.atom (.c r.ω r.γ))
    (r.pl.map fun f => f.P ⊓ .atom (.t T.o {f.ϖ} (f.g + r.θ)))
  refine ⟨h₀, fun f hf => ?_⟩
  exact hl _ (List.mem_map.2 ⟨f, hf, rfl⟩)

end w_arith.E.PrimeListAlgorithms.InseparableResidueComparison
