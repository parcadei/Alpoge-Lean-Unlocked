module

public import P.ExistsUniformValuationBoundOfIsAlgebra_M72789
public import P.ExistsBoundAfterMatrixMap_M00506
import P.HomogeneousDerivationEstimate_M83509

@[expose] public section

open Finset Filter Topology

namespace Ari_102

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]
variable {O : GrowthScale} [Nonempty V]

theorem tensor_growth_comparison.tensor_growth_sum {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type}
    [∀ i v, Fintype (W i v)]
    {S : ι → (∀ v, X v) → ℚ} {T : ∀ i, (∀ v, W i v) → ℚ} (hT : ∀ i, Integral (T i) ∧ T i ≠ 0)
    (h : ∀ i, tensor_growth_comparison O (S i) (T i)) : tensor_growth_comparison O (∑ i, S i) (deriv_eq_sum_of_weighted_sum T) :=
  OrderDual.tensor_comparison_sum hT h

theorem MonotoneTensorFunctional.dist_le_of_observable_family_close.le' {P : Type} {F : MonotoneTensorFunctional P} (hF : F.dist_le_of_observable_family_close O) {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0) (h : tensor_growth_comparison O S T) (y : V → P) :
    F.val (is_term_eval_section S y) ≤ F.val (is_term_eval_section T y) := by
  by_cases hS : S = 0
  · rw [hS, F.zero]
    exact F.nonneg_of_invariant_approximation _
  obtain ⟨q, hq, hI⟩ := exists_bounded_integral_multiplier S
  have hq' : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [← F.smul hq' S y]
  exact hF.le hT h0 (h.bilinear_rat_smul_left _) hI (smul_ne_zero hq' hS) y

theorem tensor_growth_comparison.eventually_exists_subexp_index_1 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (h : ∀ F : MonotoneTensorFunctional V, F.dist_le_of_observable_family_close O → F.val (is_term_eval_section S id) ≤ F.val (is_term_eval_section T id)) : tensor_growth_comparison O S T := by
  inhabit V
  exact OrderDual.tensor_growth_of_value_le hT h0 h

end Ari_102
