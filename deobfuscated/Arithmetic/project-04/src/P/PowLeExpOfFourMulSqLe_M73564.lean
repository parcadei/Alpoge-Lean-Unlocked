import P.CubicSplittingSizeBounds_M19687
import P.ExistsCoordinateRepresentatives_M73812

noncomputable section
namespace w_arith.E.RationalUltrascale
open Ari_102

theorem cubic_splitting_height_estimate_2 (model : exponent_growth_condition) (logarithmic_bound_data : SubmoduleLimitHypotheses) (st : ModelLiftingPrinciples) {T : FiniteVariableData} {s : Pri_101.RationalUltrascale} {m Q' : ℕ}
    {J t : ℝ} (hyp : PrimeListAlgorithms.CubicSplittingHeightData T s m) (tol : (100 * m ^ 3) ^ 12 ≤ Q') (h_loc_18107 : ((100 * m ^ 3 : ℕ) : ℝ) ^ 200 ≤ t)
    (hT : 10 ^ 6 * ((mem_sup_multiples_iff 2000 T.n : ℝ) + 1) ^ 3 ≤ t) (hK : t ^ modular_index_bound 2000 T.n ≤ J) (exh_100 : Real.log J ≤ t) :
    PrimeListAlgorithms.ultrascale_prime_bound T s m Q' J := by
  obtain ⟨local_congruence_of_intertwining⟩ := model
  obtain ⟨A⟩ := nonempty_dense_rational_places local_congruence_of_intertwining
  obtain ⟨d⟩ := nonempty_subspace_degree A
  obtain ⟨-, n0, hQ, h_loc_20795⟩ := cubic_splitting_size_bounds hyp
  have c : (2000 : ℝ) ≤ (2000 : ℕ) := by norm_num
  obtain ⟨s₁, s₂⟩ := st.finite_set_bound_5 logarithmic_bound_data T.n _ _ _ _ J t (PrimeSums.polynomial_criterion_of_many_equations c hT hK exh_100).1 hQ h_loc_20795 h_loc_18107
  obtain ⟨S, num, exi_138, sizes, -⟩ := PrimeSums.exists_coordinate_representatives_1 d (RealEstimates_1.uniform_box_bounds d) c hT hK exh_100 _ s₁ s₂
  exact cubic_splitting_height_bound logarithmic_bound_data st ⟨num, exi_138, hQ, n0, h_loc_20795, h_loc_18107, sizes⟩ hyp tol

def exponential_growth_index_2 (n m : ℕ) : ℕ := (100 * m ^ 3) ^ (200 * modular_index_bound 2000 n ^ 2)

theorem pow_le_exp_of_four_mul_sq_le {x : ℝ} {k : ℕ} (hx : 0 < x) (h : 4 * (k : ℝ) ^ 2 ≤ x) : x ^ k ≤ Real.exp x := by
  have tendsto_inv_pow_at_top_zero : 0 < √x := Real.sqrt_pos.2 hx
  have r1 : 2 * (k : ℝ) ≤ √x := Real.le_sqrt_of_sq_le (by linarith)
  have r2 : √x * √x = x := Real.mul_self_sqrt hx.le
  have l1 : Real.log √x ≤ √x := (Real.log_le_sub_one_of_pos tendsto_inv_pow_at_top_zero).trans (by linarith)
  have exists_square_decomposition_of_quartic : Real.log x = 2 * Real.log √x := by rw [Real.log_sqrt hx.le]; ring
  have com_109 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [← Real.exp_log (pow_pos hx k), Real.exp_le_exp, Real.log_pow, exists_square_decomposition_of_quartic]
  nlinarith [mul_le_mul_of_nonneg_left l1 com_109, mul_le_mul_of_nonneg_right r1 tendsto_inv_pow_at_top_zero.le]

theorem cubic_splitting_threshold_bound (model : exponent_growth_condition) (logarithmic_bound_data : SubmoduleLimitHypotheses) (st : ModelLiftingPrinciples) {T : FiniteVariableData} {s : Pri_101.RationalUltrascale}
    {m Q' : ℕ} {J : ℝ} (hyp : PrimeListAlgorithms.CubicSplittingHeightData T s m) (tol : (100 * m ^ 3) ^ 12 ≤ Q') (blo_104 : (exponential_growth_index_2 T.n m : ℝ) ≤ J) :
    PrimeListAlgorithms.ultrascale_prime_bound T s m Q' J := by
  obtain ⟨-, -, hQ, h_loc_20795⟩ := cubic_splitting_size_bounds hyp
  have shifted_commutator_sandwich_eq_zero : 1 ≤ modular_index_bound 2000 T.n := by unfold modular_index_bound; omega
  have mQ : mem_sup_multiples_iff 2000 T.n + 1 ≤ 21 * (100 * m ^ 3) := by unfold mem_sup_multiples_iff; omega
  unfold exponential_growth_index_2 at blo_104
  rw [Nat.cast_pow] at blo_104
  have h_loc_10825 : (100 : ℝ) ≤ ((100 * m ^ 3 : ℕ) : ℝ) := by exact_mod_cast hQ
  have h_loc_24687 : (mem_sup_multiples_iff 2000 T.n : ℝ) + 1 ≤ 21 * ((100 * m ^ 3 : ℕ) : ℝ) := by exact_mod_cast mQ
  set Q : ℝ := ((100 * m ^ 3 : ℕ) : ℝ)
  have has_maximal_galois_displacement : (1 : ℝ) ≤ Q := by linarith
  have complex_block_matrix : 0 < J := (pow_pos (by linarith) _).trans_le blo_104
  have exponential_counting_bound : 1 ≤ Real.log Q := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have k1' : (1 : ℝ) ≤ (modular_index_bound 2000 T.n : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast shifted_commutator_sandwich_eq_zero)
  have h_le_4289 : 200 * (modular_index_bound 2000 T.n : ℝ) ^ 2 ≤ Real.log J := by
    have := Real.log_le_log (pow_pos (by linarith) _) blo_104
    rw [Real.log_pow] at this
    push_cast at this
    nlinarith
  refine cubic_splitting_height_estimate_2 model logarithmic_bound_data st (t := max (Q ^ 200) (Real.log J)) hyp tol (le_max_left _ _)
    (le_trans ?_ (le_max_left _ _)) ?_ (le_max_right _ _)
  · calc 10 ^ 6 * ((mem_sup_multiples_iff 2000 T.n : ℝ) + 1) ^ 3 ≤ Q ^ 3 * (Q * Q) ^ 3 := by
          have h₁ : (10 : ℝ) ^ 6 ≤ Q ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_loc_10825 3)
          have h₂ : (mem_sup_multiples_iff 2000 T.n : ℝ) + 1 ≤ Q * Q := by nlinarith
          gcongr
      _ = Q ^ 9 := by ring
      _ ≤ Q ^ 200 := pow_le_pow_right₀ has_maximal_galois_displacement (by norm_num)
  · rcases le_total (Real.log J) (Q ^ 200) with h | h
    · rw [max_eq_left h, ← pow_mul]
      exact (pow_le_pow_right₀ has_maximal_galois_displacement (Nat.mul_le_mul_left 200 (Nat.le_self_pow two_ne_zero _))).trans blo_104
    · rw [max_eq_right h]
      exact (pow_le_exp_of_four_mul_sq_le (by linarith) (by linarith)).trans_eq (Real.exp_log complex_block_matrix)

end w_arith.E.RationalUltrascale
