import P.DisjointIndexBlocks_M18618
import P.PrimePowPos_M84837

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets
open Ari_102 Ari_102.number_field_zeta_condition

variable {A : MaskedCoefficientBounds} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

private lemma sum_same_fiber (S : SubobjectIntervalQuotient A n) (c : σ × Fin n → ℝ) (x : σ × Fin n) :
    ∑ y, (if x.1 = y.1 then (n : ℝ) * S.κ * (|c x| * |c y|) else 0) =
      n * S.κ * |c x| * ∑ k, |c (x.1, k)| := by
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single x.1]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [↓reduceIte]
    ring
  · intro β hβ
    simp [Ne.symm hβ]

private lemma paired_residue_bound_le (S : SubobjectIntervalQuotient A n) (c : σ × Fin n → ℝ) :
    map_111 S c c ≤ n * S.κ * ∑ α, (∑ j, |c (α, j)|) ^ 2 := by
  have hκ := S.parameter_nonneg_4
  have step : map_111 S c c ≤
      ∑ x, ∑ y, (if x.1 = y.1 then (n : ℝ) * S.κ * (|c x| * |c y|) else 0) := by
    unfold map_111
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    unfold sum_100
    split_ifs with h
    · have hm : ((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1 ≤ n := by
        exact_mod_cast Nat.lt_of_le_of_lt (min_le_left _ _) x.2.isLt
      have hg0 : 0 ≤ (((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1) * S.κ := by positivity
      have h_le_472 : (((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1) * S.κ ≤ n * S.κ :=
        mul_le_mul_of_nonneg_right hm hκ
      have hcc : c x * c y ≤ |c x| * |c y| := by rw [← abs_mul]; exact le_abs_self _
      have hab : 0 ≤ |c x| * |c y| := by positivity
      push_cast at hg0 h_le_472 ⊢
      nlinarith [mul_le_mul_of_nonneg_left hcc hg0, mul_le_mul_of_nonneg_right h_le_472 hab]
    · simp
  refine step.trans (le_of_eq ?_)
  rw [Finset.sum_congr rfl fun x _ => sum_same_fiber S c x, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  dsimp only
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring

private lemma derivation_estimate_sq_le (S : SubobjectIntervalQuotient A n) (a b : σ × Fin n → ℝ≥0) :
    g_of_lefschetz_and_symmetric_operators S a b ^ 2 ≤ n * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 := by
  have key := paired_residue_bound_le S (fun x => (a x : ℝ) - b x)
  have hR : 0 ≤ (n : ℝ) * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 := by
    have := S.parameter_nonneg_4; positivity
  unfold g_of_lefschetz_and_symmetric_operators
  by_cases h0 : 0 ≤ map_111 S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x
  · rw [Real.sq_sqrt h0]; exact key
  · rw [Real.sqrt_eq_zero'.mpr (not_le.mp h0).le]; simpa using hR

private lemma distance_zero_le_weight_sum (S : SubobjectIntervalQuotient A n) (a : σ × Fin n → ℝ≥0) :
    g_of_lefschetz_and_symmetric_operators S a 0 ≤ √(n * S.κ) * ∑ x, (a x : ℝ) := by
  have hκ := S.parameter_nonneg_4
  have hsum : ∑ α, (∑ j, |(a (α, j) : ℝ) - ((0 : σ × Fin n → ℝ≥0) (α, j) : ℝ)|) ^ 2 ≤
      (∑ x, (a x : ℝ)) ^ 2 := by
    simp only [Pi.zero_apply, NNReal.coe_zero, sub_zero, NNReal.abs_eq]
    rw [Fintype.sum_prod_type]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun α _ => by positivity
  have hsq : g_of_lefschetz_and_symmetric_operators S a 0 ^ 2 ≤ (√(n * S.κ) * ∑ x, (a x : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact (derivation_estimate_sq_le S a 0).trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  exact (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (by positivity) two_ne_zero).1 hsq

private lemma weighted_distance_self (S : SubobjectIntervalQuotient A n) (a : σ × Fin n → ℝ≥0) : g_of_lefschetz_and_symmetric_operators S a a = 0 := by
  simp [g_of_lefschetz_and_symmetric_operators, map_111]

theorem prime_local_model_condition_holds : local_prime_model_hypothesis := fun S _ _ _ a b =>
  ⟨derivation_estimate_sq_le S a b, distance_zero_le_weight_sum S a, weighted_distance_self S a⟩

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets
