module
public import P.ExtensionDegreeBound_M03397
import P.HeightMulLe_M99787

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Polynomial AbcStatement_1

private theorem height_sum_le {F ι : Type} [Field F] [NumberField F] (s : Finset ι)
    (g : ι → F) : ht (∑ i ∈ s, g i) ≤ ∑ i ∈ s, (ht (g i) + Real.log 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [ht_add_le (g a) (∑ i ∈ s, g i)]

theorem number_field_height_bound_7 : extension_generator_condition := by
  intro F _ _ p p' e e' H H' hH h_le_7456 hp hp' hpc h_arg_9880 n
  have hpos : 0 ≤ ((e : ℝ) + e' + 2) ^ 2 * (1 + H + H') := by positivity
  by_cases hn : n ≤ e + e'
  · rw [coeff_mul]
    refine (height_sum_le _ _).trans ?_
    have exh_100 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9
      linarith
    have h_loc_5629 : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal n,
        ht (p.coeff x.1 * p'.coeff x.2) + Real.log 2 ≤ 1 + H + H' := by
      intro x _
      linarith [height_mul_le_2 (p.coeff x.1) (p'.coeff x.2), hpc x.1, h_arg_9880 x.2]
    have h_loc_18314 : (n : ℝ) + 1 ≤ ((e : ℝ) + e' + 2) ^ 2 := by
      have h1 : (n : ℝ) ≤ e + e' := by exact_mod_cast hn
      have h2 : (0 : ℝ) ≤ e + e' := by positivity
      nlinarith
    calc ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
          (ht (p.coeff x.1 * p'.coeff x.2) + Real.log 2)
        ≤ ∑ _x ∈ Finset.HasAntidiagonal.antidiagonal n, (1 + H + H') := Finset.sum_le_sum h_loc_5629
      _ = ((n : ℝ) + 1) * (1 + H + H') := by
        rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
        push_cast
        ring
      _ ≤ ((e : ℝ) + e' + 2) ^ 2 * (1 + H + H') :=
        mul_le_mul_of_nonneg_right h_loc_18314 (by linarith)
  · replace hn := Nat.lt_of_not_le hn
    have exists_weighted_homogeneous_monic_relation : (p * p').natDegree < n :=
      lt_of_le_of_lt (natDegree_mul_le.trans (add_le_add hp hp')) hn
    rw [coeff_eq_zero_of_natDegree_lt exists_weighted_homogeneous_monic_relation, height_zero]
    exact hpos

end Corollaries_1.Curves_1
