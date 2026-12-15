module

public import P.Count_M56815
import P.RightInclusionMatrixAction_M45057
import P.ResidueBasisLiftsOfInjectiveMatrix_M93906

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace DenseRationalPlaceSystem
variable {A : DenseRationalPlaceSystem} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem LogBoundInduction.exists_log_bound_of_flat {S : A.M.Sub (ι ⊕ κ)} {a : ι → ℝ} {a' : κ → ℝ} {c : ι → ℕ} {c' : κ → ℕ}
    {X X' y y'} (h' : A.LogBoundInduction κ (flat S) a' c' X' y') (h : A.LogBoundInduction ι (height_bound_of_log_estimate S) a c X y) :
    ∃ X'', X' + A.matrix_subspace_measure (left_projection_matrix ι κ) S + X ≤ X'' ∧
      A.LogBoundInduction (ι ⊕ κ) S (Sum.elim a a') (Sum.elim c c') X'' (y + y') :=
  ShrinkingBallSystem.exists_log_bound_of_flat h' S rfl h
theorem LogBoundInduction.constant_weight_log_bound (S : A.M.Sub ι) (α : ℝ) :
    ∃ X, A.LogBoundInduction ι S (fun _ => α) 0 X (α * Fin_101.eta_100 S) :=
  ShrinkingBallSystem.constant_weight_log_bound α _ ι rfl S
theorem LogBoundInduction.residue_basis_lifts_of_injective_matrix {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι}
    {S' : A.M.Sub μ} {a : ι → ℝ} {b : κ → ℝ} {a' : μ → ℝ}
    (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) {X y}
    (h : A.LogBoundInduction (κ ⊕ μ) (is_big_o_finset_sum (prime_degree_bounds_map_cast_int_matrix g S) S') (Sum.elim b a') 0 X y) :
    ∃ X' y', X + A.matrix_subspace_measure g S ≤ X' ∧ y - integer_matrix_height g ≤ y' ∧
      A.LogBoundInduction ((ι ⊕ κ) ⊕ μ) (is_big_o_finset_sum (is_big_o_finset_sum S ⊥) S') (Sum.elim (Sum.elim a b) a') 0 X' y' :=
  ShrinkingBallSystem.residue_basis_lifts_of_injective_matrix hg hab h
end DenseRationalPlaceSystem
end Ari_102
