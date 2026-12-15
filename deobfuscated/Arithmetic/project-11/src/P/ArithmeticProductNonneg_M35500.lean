import P.NumberFieldPolynomialProperty_M87160

section

noncomputable section
namespace ExplicitBounds_1.ArithmeticGrowth
open scoped NNReal BigOperators
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)

private lemma arithmetic_product_nonneg (c : ℤ) : 0 ≤ w_arith.derivation_finset_prod c := Real.log_nonneg (le_max_left _ _)

private lemma abs_le_exp_of_derivation_bound {Q : ℕ} {J : ℝ} {c : ℤ} (hQ : 0 < Q)
    (h : Q * w_arith.derivation_finset_prod c ≤ J) : |(c : ℝ)| ≤ Real.exp (J / Q) := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  calc |(c : ℝ)| ≤ max 1 |(c : ℝ)| := le_max_right _ _
    _ = Real.exp (w_arith.derivation_finset_prod c) := (Real.exp_log (lt_max_of_lt_left one_pos)).symm
    _ ≤ Real.exp (J / Q) := Real.exp_le_exp.2 <| (le_div_iff₀ hQ').2 (by linarith)

private lemma card_support_le_of_homogeneous {ι : Type} [Fintype ι] {k : ℕ} (F : MvPolynomial ι ℤ)
    (hι : Fintype.card ι ≤ k) (hsum : ∀ d ∈ F.support, ∑ i, d i ≤ k) :
    F.support.card ≤ (k + 1) ^ k := by
  classical
  calc F.support.card ≤ (Fintype.piFinset fun _ : ι => Finset.range (k + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun d => ⇑d) (fun d hd => ?_)
          (fun a _ b _ h => DFunLike.coe_injective h)
        simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff]
        exact fun i => (Finset.single_le_sum (fun j _ => Nat.zero_le (d j))
          (Finset.mem_univ i)).trans (hsum d hd)
    _ = (k + 1) ^ Fintype.card ι := by simp
    _ ≤ (k + 1) ^ k := Nat.pow_le_pow_right k.succ_pos hι

theorem polynomial_support_estimate_1 : monomial_count_condition := by
  intro ι _ k Q B J F x hι hQ hx ⟨exists_weighted_homogeneous_monic_relation, hc⟩
  have blo_104 : 0 ≤ J := (mul_nonneg (Nat.cast_nonneg _) (arithmetic_product_nonneg _)).trans (hc 0)
  have h_le_3745 : 1 ≤ ((B : ℝ) + 2) * (k + 1) :=
    one_le_mul_of_one_le_of_one_le (by linarith [B.cast_nonneg (α := ℝ)])
      (by linarith [k.cast_nonneg (α := ℝ)])
  have hsum : ∀ d ∈ F.support, ∑ i, d i ≤ k := fun d hd => by
    simpa [Finsupp.sum_fintype] using (le_totalDegree hd).trans exists_weighted_homogeneous_monic_relation
  have hmono : ∀ d ∈ F.support, ∏ i, (x i : ℝ) ^ d i ≤ ((B : ℝ) + 1) ^ k := fun d hd =>
    calc ∏ i, (x i : ℝ) ^ d i ≤ ∏ i, ((B : ℝ) + 1) ^ d i := by
          gcongr with i
          exact (Nat.cast_le.2 (hx i)).trans (le_add_of_nonneg_right zero_le_one)
      _ = ((B : ℝ) + 1) ^ ∑ i, d i := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ ((B : ℝ) + 1) ^ k := pow_le_pow_right₀ (by simp) (hsum d hd)
  have wed_100 : |((eval (fun m => (x m : ℤ)) F : ℤ) : ℝ)|
      ≤ (((B : ℝ) + 2) * (k + 1)) ^ (k + 1) * Real.exp (J / Q) := by
    rw [eval_eq']
    push_cast
    calc |∑ d ∈ F.support, (F.coeff d : ℝ) * ∏ i, (x i : ℝ) ^ d i|
        ≤ ∑ d ∈ F.support, |(F.coeff d : ℝ) * ∏ i, (x i : ℝ) ^ d i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ F.support, Real.exp (J / Q) * ((B : ℝ) + 1) ^ k := by
          refine Finset.sum_le_sum fun d hd => ?_
          rw [abs_mul, abs_of_nonneg (a := ∏ i, (x i : ℝ) ^ d i) (by positivity)]
          exact mul_le_mul (abs_le_exp_of_derivation_bound hQ (hc d)) (hmono d hd) (by positivity)
            (Real.exp_pos _).le
      _ = F.support.card * (((B : ℝ) + 1) ^ k * Real.exp (J / Q)) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm (Real.exp _)]
      _ ≤ ((k : ℝ) + 1) ^ k * (((B : ℝ) + 1) ^ k * Real.exp (J / Q)) := by
          gcongr
          exact_mod_cast card_support_le_of_homogeneous F hι hsum
      _ ≤ (((B : ℝ) + 2) * (k + 1)) ^ (k + 1) * Real.exp (J / Q) := by
          rw [← mul_assoc, ← mul_pow, mul_comm ((k : ℝ) + 1)]
          gcongr
          calc (((B : ℝ) + 1) * (k + 1)) ^ k ≤ (((B : ℝ) + 2) * (k + 1)) ^ k := by
                gcongr; linarith
            _ ≤ (((B : ℝ) + 2) * (k + 1)) ^ (k + 1) := pow_le_pow_right₀ h_le_3745 k.le_succ
  have hM : 1 ≤ (((B : ℝ) + 2) * (k + 1)) ^ (k + 1) * Real.exp (J / Q) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_le_3745) (Real.one_le_exp (by positivity))
  calc w_arith.derivation_finset_prod (eval (fun m => (x m : ℤ)) F)
      ≤ Real.log ((((B : ℝ) + 2) * (k + 1)) ^ (k + 1) * Real.exp (J / Q)) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hM wed_100)
    _ = J / Q + (k + 1) * Real.log ((B + 2) * (k + 1)) := by
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]
        push_cast
        ring

end ExplicitBounds_1.ArithmeticGrowth
