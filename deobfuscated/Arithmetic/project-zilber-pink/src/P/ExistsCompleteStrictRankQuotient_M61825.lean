module

public import P.ContDiffAtComplexLinearApply_M23373
public import P.ExistsMultipleOfEigenvalueMem_M64110
import P.ExistsBoundedRationalWitness_M86502

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

structure FilteredMatrixRank_1 (R : Type) [CommRing R] (T : Type) [Preorder T] where
  rk : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], (κ → T) → (ι → T) → Matrix κ ι R → ℝ≥0
  erank_eq_zero_iff_algebraic : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → T) (a : ι → T), rk b a 0 = 0
  rank_mul_le_3 : ∀ {ι κ μ} [Fintype ι] [Fintype κ] [Fintype μ] (c : μ → T) (b : κ → T) (a : ι → T)
    (s : Matrix μ κ R) (t : Matrix κ ι R), (∀ m k, s m k ≠ 0 → b k ≤ c m) →
    (∀ k i, t k i ≠ 0 → a i ≤ b k) →
    rk c a (s * t) ≤ rk c b s ∧ rk c a (s * t) ≤ rk b a t
  matrix_family_compatibility_1 : ∀ {ι ι' κ κ'} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] (b : κ → T)
    (b' : κ' → T)
    (a : ι → T) (a' : ι' → T) (t : Matrix κ ι R) (t' : Matrix κ' ι' R) (w : Matrix κ ι' R),
    (∀ k i, t k i ≠ 0 → a i ≤ b k) → (∀ k i, t' k i ≠ 0 → a' i ≤ b' k) →
    (∀ k i, w k i ≠ 0 → a' i ≤ b k) →
    rk (Sum.elim b b') (Sum.elim a a') (Matrix.fromBlocks t 0 0 t') = rk b a t + rk b' a' t' ∧
    rk b a t + rk b' a' t' ≤ rk (Sum.elim b b') (Sum.elim a a') (Matrix.fromBlocks t w 0 t')
private def FilteredMatrixRank_1.weighted_rank_of_filtered_rank {R T : Type} [CommRing R] [Preorder T] [OrderTop T]
    (r : FilteredMatrixRank_1 R T) :
    MatrixSubspace.WeightedMatrixRank R T where
  N a t := r.rk (fun _ => ⊤) a t
  zero a := by rw [r.erank_eq_zero_iff_algebraic, NNReal.coe_zero]
  row a s t := (r.rank_mul_le_3 _ (fun _ => ⊤) a s t (fun _ _ _ => le_top) fun _ _ _ => le_top).2
  col b a s t h := (r.rank_mul_le_3 _ b a s t (fun _ _ _ => le_top) h).1
  diag a a' t t' := by
    have h := (r.matrix_family_compatibility_1 (fun _ => ⊤) (fun _ => ⊤) a a' t t'
      0 (fun _ _ _ => le_top) (fun _ _ _ => le_top)
      fun _ _ _ => le_top).1
    rw [Sum.elim_lam_const_lam_const] at h
    exact_mod_cast h.le
  exi_200 a a' t t' w := by
    have h := (r.matrix_family_compatibility_1 (fun _ => ⊤) (fun _ => ⊤) a a' t t'
      w (fun _ _ _ => le_top) (fun _ _ _ => le_top)
      fun _ _ _ => le_top).2
    rw [Sum.elim_lam_const_lam_const] at h
    exact_mod_cast h
theorem FilteredMatrixRank_1.exists_complete_strict_rank_quotient {R T : Type} [CommRing R] [Preorder T] [OrderTop T]
    (r : FilteredMatrixRank_1 R T) :
    ∃ (M : Fin_101.{0} R) (U : T → M.Sub Unit), Monotone U ∧ U ⊤ = ⊤ ∧
      ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → T) (t : Matrix κ ι R),
        Fin_101.eta_100 (M := M) (⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun k => t k i) (U (a i))) = r.rk (fun _ => ⊤) a t :=
  r.weighted_rank_of_filtered_rank.exists_complete_strict_rank_quotient
end Ari_102
