module
public import P.Constants_M23429
public import P.ExistsMinorDetNeZero_M71689

@[expose] public section

noncomputable section
namespace w_arith.NumberFieldProjectiveHeights.bombieri_lang_height_bound_6
open AbcStatement_1

private theorem sum_smul_derivation_apply_1 {K ι : Type} [Field K] [CharZero K] (s : Finset ι) (c : ι → K)
    (d : ι → Derivation ℚ K K) (y : K) : (∑ a ∈ s, c a • d a) y = ∑ a ∈ s, c a * d a y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, Derivation.smul_apply, ih,
      smul_eq_mul]

theorem exists_ratio_jacobian_det_ne_zero (P : Pair) (b : Fin (P.M + 1)) :
    ∃ σ : Fin P.n → Fin (P.M + 1), (Matrix.of fun i j => P.aev_100 j (P.x (σ i) / P.x b)).det ≠ 0 := by
  refine exists_minor_det_ne_zero (fun l j => P.aev_100 j (P.x l / P.x b)) fun c hc => ?_
  have hE : ∑ j, c j • P.aev_100 j = 0 := by
    refine derivation_eq_zero_of_ratios P b _ fun l => ?_
    rw [sum_smul_derivation_apply_1 (K := P.K)]
    simpa only [mul_comm (c _)] using hc l
  funext j
  exact Fintype.linearIndependent_iff.mp P.aev_100.linearIndependent c hE j

end w_arith.NumberFieldProjectiveHeights.bombieri_lang_height_bound_6
