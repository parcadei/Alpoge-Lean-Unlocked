module
public import P.DyadicScaleBounds_M53251

@[expose] public section

namespace w_arith.Roth_1.NaturalScalarFamilyCondition

private theorem weighted_homogeneous_pow_1 {σ R : Type} [CommSemiring R] {w : σ → ℕ}
    {φ : MvPolynomial σ R} {m : ℕ} (h : φ.IsWeightedHomogeneous w m) (n : ℕ) :
    (φ ^ n).IsWeightedHomogeneous w (n * m) := by
  induction n with
  | zero => simpa using MvPolynomial.isWeightedHomogeneous_one (σ := σ) (R := R) w
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul h

private theorem weighted_exponent_split (E T w P j k : ℕ) (hjk : j ≤ k) (h_mem_1543 : k ≤ T) (hE : P * k ≤ E) :
    E + T * w - j * (w + P) = E - P * k + (T - k) * w + (k - j) * (w + P) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = j + d := ⟨k - j, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, T = j + d + e := ⟨T - (j + d), by omega⟩
  obtain ⟨f, rfl⟩ : ∃ f, E = P * (j + d) + f := ⟨E - P * (j + d), (Nat.add_sub_cancel' hE).symm⟩
  simp only [Nat.add_sub_cancel_left]
  apply Nat.sub_eq_of_eq_add
  ring

theorem prime_polynomial_bound_10 : auxiliary_support_condition := by
  intro p _ a b E T mem_weight_of_fixed_of_mem_weight u v Q hQ
  obtain ⟨NoetherianSetSystem, h_loc_18107⟩ : ∃ NoetherianSetSystem : auxiliary_coefficient_polynomial p, NoetherianSetSystem = ∑ k ∈ Finset.range (T + 1),
      Polynomial.C (Q.coeff k * u ^ (T - k)) * (Polynomial.X + Polynomial.C (-v)) ^ k := ⟨_, rfl⟩
  have exists_weighted_homogeneous_monic_relation : NoetherianSetSystem.natDegree < T + 1 := by
    rw [h_loc_18107]
    refine Nat.lt_succ_of_le (Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_)
    have hk' : k ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_pow_le.trans ?_)
    rw [Polynomial.natDegree_X_add_C, mul_one]
    exact hk'
  refine ⟨NoetherianSetSystem.coeff, ?_, ?_⟩
  · have hcomp : Polynomial.eval₂ Polynomial.C (Polynomial.C u * Polynomial.X + Polynomial.C v) NoetherianSetSystem =
        ∑ j ∈ Finset.range (T + 1), Polynomial.C (NoetherianSetSystem.coeff j) *
          (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ j :=
      Polynomial.eval₂_eq_sum_range' _ exists_weighted_homogeneous_monic_relation _
    rw [← hcomp, h_loc_18107]
    simp only [Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow,
      Polynomial.eval₂_add, Polynomial.eval₂_X]
    conv_lhs => rw [Q.as_sum_range' (T + 1) (Nat.lt_succ_of_le hQ), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_neg, add_neg_cancel_right, mul_pow,
      ← pow_sub_mul_pow u hk']
    simp only [map_mul, map_pow]
    ring
  · intro h_loc_16911 hu wed_100 j
    have h_loc_21870 : (-v).IsWeightedHomogeneous (w_arith.Roth_1.wt a b) (mem_weight_of_fixed_of_mem_weight + p * (a + b)) :=
      (MvPolynomial.mem_weightedHomogeneousSubmodule (preserves_product_and_polynomial p) _ _ _).1
        (neg_mem ((MvPolynomial.mem_weightedHomogeneousSubmodule (preserves_product_and_polynomial p) _ _ _).2 wed_100))
    rw [← MvPolynomial.mem_weightedHomogeneousSubmodule, h_loc_18107, Polynomial.finset_sum_coeff]
    refine Submodule.sum_mem _ fun k hk => ?_
    have h_mem_1543 : k ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow]
    by_cases hjk : j ≤ k
    · by_cases hE : E < p * (a + b) * k
      · rw [(h_loc_16911 k).2 hE, zero_mul, zero_mul]
        exact Submodule.zero_mem _
      · rw [MvPolynomial.mem_weightedHomogeneousSubmodule,
          weighted_exponent_split E T mem_weight_of_fixed_of_mem_weight (p * (a + b)) j k hjk h_mem_1543 (Nat.le_of_not_lt hE)]
        have h3 : ((-v) ^ (k - j) * ((k.choose j : ℕ) : local_pair_relation p)).IsWeightedHomogeneous (w_arith.Roth_1.wt a b)
            ((k - j) * (mem_weight_of_fixed_of_mem_weight + p * (a + b))) := by
          have hm := nsmul_mem ((MvPolynomial.mem_weightedHomogeneousSubmodule (preserves_product_and_polynomial p) _ _ _).2
            (weighted_homogeneous_pow_1 h_loc_21870 (k - j))) (k.choose j)
          rw [MvPolynomial.mem_weightedHomogeneousSubmodule, nsmul_eq_mul,
            mul_comm ((k.choose j : ℕ) : local_pair_relation p) _] at hm
          exact hm
        exact (((h_loc_16911 k).1).mul (weighted_homogeneous_pow_1 hu (T - k))).mul h3
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, mul_zero]
      exact Submodule.zero_mem _

end w_arith.Roth_1.NaturalScalarFamilyCondition
