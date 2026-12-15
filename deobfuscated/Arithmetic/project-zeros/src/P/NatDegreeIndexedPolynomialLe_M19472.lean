module

public import P.FieldRangeLeOfRatiosGenerate_M06834
public import P.IndexedAuxiliaryPolynomial_M67033

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialSizeBounds_1

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial

variable {A : DenseRationalPlaceSystem} {k : ℕ}

theorem shift_matrix_mul_coeff (c : ℤ) (b N : ℕ) (f : ℤ[X]) (hf : f.natDegree < N) (a : Fin b) :
    ∑ n : Fin N, ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialPrimeFactors.integer_coefficient_matrix_1 c b N a n * f.coeff n =
      (f.comp (Polynomial.X + Polynomial.C c)).coeff a := by
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_over_range' _ (fun n => by simp) N hf,
    Polynomial.finset_sum_coeff, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow]
  simp only [ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialPrimeFactors.integer_coefficient_matrix_1, Matrix.of_apply]
  ring

theorem nat_degree_indexed_polynomial_le (F : IntegralNodeData A k) (w : Fin k) : (F.indexed_int_polynomial w).natDegree ≤ k - 1 := by
  unfold IntegralNodeData.indexed_int_polynomial
  apply le_of_eq
  rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card, Finset.card_erase_of_mem (Finset.mem_univ w),
    Finset.card_univ, Fintype.card_fin]

theorem nat_degree_weighted_power_lt (F : IntegralNodeData A k) (j : Fin (2 * F.local_pair_relation)) (w : Fin k) :
    ((Polynomial.X - Polynomial.C (F.node w)) ^ (j : ℕ) * F.indexed_int_polynomial w ^ (2 * F.local_pair_relation)).natDegree <
      k * (2 * F.local_pair_relation) := by
  have h1 := Polynomial.natDegree_mul_le (p := (Polynomial.X - Polynomial.C (F.node w)) ^ (j : ℕ))
    (q := F.indexed_int_polynomial w ^ (2 * F.local_pair_relation))
  have h2 : ((Polynomial.X - Polynomial.C (F.node w)) ^ (j : ℕ)).natDegree ≤ (j : ℕ) :=
    Polynomial.natDegree_pow_le_of_le _ (Polynomial.natDegree_X_sub_C_le _) |>.trans (by simp)
  have h3 : (F.indexed_int_polynomial w ^ (2 * F.local_pair_relation)).natDegree ≤ 2 * F.local_pair_relation * (k - 1) :=
    Polynomial.natDegree_pow_le_of_le _ (nat_degree_indexed_polynomial_le F w)
  have hj := j.2
  have hk := F.two_le
  have h4 : 2 * F.local_pair_relation * (k - 1) + 2 * F.local_pair_relation = k * (2 * F.local_pair_relation) := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  omega

theorem node_shift_matrix_identity (F : IntegralNodeData A k) (v : Fin k) :
    ∃ T : Matrix (Fin (2 * F.local_pair_relation)) (Fin (2 * F.local_pair_relation)) ℤ, (∀ i j, i < j → T i j = 0) ∧
      (∀ i, T i i = F.scaled_ball_mean_le_integral v ^ (2 * F.local_pair_relation)) ∧
      ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialPrimeFactors.integer_coefficient_matrix_1 (F.node v) (2 * F.local_pair_relation) (k * (2 * F.local_pair_relation)) * F.lie_coordinate_transform =
        T * complexity_select_option ℤ (fun j : Fin (2 * F.local_pair_relation) => (j, v)) := by
  set Q : ℤ[X] := (F.indexed_int_polynomial v).comp (Polynomial.X + Polynomial.C (F.node v)) with hQ
  have h_ne_zero_368 : Q.coeff 0 = F.scaled_ball_mean_le_integral v := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hQ, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, zero_add, IntegralNodeData.scaled_ball_mean_le_integral]
  refine ⟨Matrix.of fun a j => ((Polynomial.X : ℤ[X]) ^ (j : ℕ) * Q ^ (2 * F.local_pair_relation)).coeff a,
    fun a j h => ?_, fun a => ?_, ?_⟩
  · simp only [Matrix.of_apply]
    rw [mul_comm, Polynomial.coeff_mul_X_pow', if_neg (not_le.2 (show (a : ℕ) < j from h))]
  · simp only [Matrix.of_apply]
    rw [mul_comm, Polynomial.coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self,
      Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, ← Polynomial.coeff_zero_eq_eval_zero, h_ne_zero_368]
  · ext a ⟨j, w⟩
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [IntegralNodeData.lie_coordinate_transform, Matrix.of_apply]
    rw [shift_matrix_mul_coeff _ _ _ _ (nat_degree_weighted_power_lt F j w)]
    simp only [complexity_select_option, Prod.mk.injEq]
    by_cases hw : w = v
    · subst hw
      simp only [and_true, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.pow_comp, Polynomial.sub_comp,
        Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right]
    · simp only [hw, and_false, if_false, mul_zero, Finset.sum_const_zero]
      have hX : (Polynomial.X : ℤ[X]) ∣ (F.indexed_int_polynomial w).comp (Polynomial.X + Polynomial.C (F.node v)) := by
        rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp,
          Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add, IntegralNodeData.indexed_int_polynomial,
          Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hw, Finset.mem_univ v⟩) (by simp)
      have hd : (Polynomial.X : ℤ[X]) ^ (2 * F.local_pair_relation) ∣
          ((Polynomial.X - Polynomial.C (F.node w)) ^ (j : ℕ) * F.indexed_int_polynomial w ^ (2 * F.local_pair_relation)).comp
            (Polynomial.X + Polynomial.C (F.node v)) := by
        rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.pow_comp]
        exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hX _) _
      exact (Polynomial.X_pow_dvd_iff.1 hd) a a.2

end ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialSizeBounds_1
