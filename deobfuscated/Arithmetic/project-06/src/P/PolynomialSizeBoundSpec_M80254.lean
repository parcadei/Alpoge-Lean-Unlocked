import P.PolynomialSizeNonneg_M85779

namespace w_arith.IntegralPoints_1.AllDegrees_1
open D NumberField Polynomial

def polynomial_data_size_bound (a N _d : ℕ) : ℕ := 2 * (N + 1) ^ 2 * (a * N + N + 1)

private theorem log_max_le_polynomial_size_bound {x L : ℝ} (a N d : ℕ) (hL : 0 ≤ L)
    (hx : x ≤ ((N.factorial * ((N + 1) * (N + 2) * (a * N + 1) ^ 2) ^ (N * (N + 1)) : ℕ) : ℝ) *
      Real.exp L ^ (N * (N + 1))) :
    Real.log (max 1 x) ≤ polynomial_data_size_bound a N d * (1 + L) := by
  set Q : ℕ := (N + 1) * (N + 2) * (a * N + 1) ^ 2 with h_loc_22225
  set e : ℕ := N * (N + 1) with h_arg_11472
  have hF0 : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have h_ne_zero_368 : (0 : ℝ) < Q := by rw [h_loc_22225]; positivity
  have hK0 : (0 : ℝ) < ((N.factorial * Q ^ e : ℕ) : ℝ) := by push_cast; positivity
  have hE : 1 ≤ Real.exp L ^ e := one_le_pow₀ (Real.one_le_exp hL)
  have h1 : max 1 x ≤ ((N.factorial * Q ^ e : ℕ) : ℝ) * Real.exp L ^ e := by
    refine max_le ?_ hx
    have hK1 : (1 : ℝ) ≤ ((N.factorial * Q ^ e : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos (Nat.factorial_pos N) (by positivity))
    exact one_le_mul_of_one_le_of_one_le hK1 hE
  have h2 : Real.log (max 1 x) ≤ Real.log N.factorial + e * Real.log Q + e * L := by
    calc Real.log (max 1 x) ≤ Real.log (((N.factorial * Q ^ e : ℕ) : ℝ) * Real.exp L ^ e) :=
          Real.log_le_log (lt_max_of_lt_left one_pos) h1
      _ = Real.log N.factorial + e * Real.log Q + e * L := by
          push_cast
          rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hF0.ne' (by positivity),
            Real.log_pow, Real.log_pow, Real.log_exp]
  have exh_100 : ∀ n : ℕ, Real.log ((n : ℝ) + 1) ≤ n := fun n => by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n + 1 by positivity)
    linarith
  have hfac : Real.log N.factorial ≤ (N : ℝ) * N := by
    have hle : N.factorial ≤ (N + 1) ^ N :=
      (Nat.factorial_le_pow N).trans (Nat.pow_le_pow_left (Nat.le_succ N) N)
    calc Real.log N.factorial ≤ Real.log (((N + 1) ^ N : ℕ) : ℝ) :=
          Real.log_le_log hF0 (by exact_mod_cast hle)
      _ = N * Real.log ((N : ℝ) + 1) := by push_cast; rw [Real.log_pow]
      _ ≤ N * N := mul_le_mul_of_nonneg_left (exh_100 N) (Nat.cast_nonneg N)
  have h_mem_608 : Real.log Q ≤ 2 * (a : ℝ) * N + 2 * N + 1 := by
    have h3 := exh_100 N
    have h4 := exh_100 (N + 1)
    have h5 := exh_100 (a * N)
    rw [h_loc_22225]
    push_cast at h4 h5 ⊢
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    have h_loc_2751 : Real.log ((N : ℝ) + 2) ≤ N + 1 := by
      rw [show (N : ℝ) + 2 = N + 1 + 1 by ring]
      exact h4
    push_cast
    linarith
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hA : Real.log N.factorial + e * Real.log Q ≤
      (N : ℝ) * N + e * (2 * (a : ℝ) * N + 2 * N + 1) := by
    have := mul_le_mul_of_nonneg_left h_mem_608 he0
    linarith
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h_loc_7821 : (e : ℝ) = N * (N + 1) := by rw [h_arg_11472]; push_cast; ring
  have h_loc_16502 : (polynomial_data_size_bound a N d : ℝ) = ((N : ℝ) * N + e * (2 * (a : ℝ) * N + 2 * N + 1)) +
      ((N + 1) * (2 * (a : ℝ) * N + 2 * N + 1) + 2 * N + 1) := by
    rw [h_loc_7821]
    unfold polynomial_data_size_bound
    push_cast
    ring
  have hR : (0 : ℝ) ≤ (N + 1) * (2 * (a : ℝ) * N + 2 * N + 1) + 2 * N + 1 := by positivity
  have h_mem_1801 : (e : ℝ) ≤ (N : ℝ) * N + e * (2 * (a : ℝ) * N + 2 * N + 1) := by
    have abv_100 : (0 : ℝ) ≤ e * (2 * (a : ℝ) * N + 2 * N) := by positivity
    nlinarith
  rw [h_loc_16502]
  nlinarith [mul_nonneg hR hL, mul_nonneg (sub_nonneg.2 h_mem_1801) hL]

theorem polynomial_size_bound_spec : ternary_growth_condition polynomial_data_size_bound := by
  intro a N d F _ _ _ G H L hL hG hHN h_loc_10253 h_loc_23519 hHL m
  have h_measurable_43 : G.Monic := hG.monic
  have h_le_4422 : G.natDegree = N := hG.deg
  have hs1 : (1 : ℝ) ≤ ((a * N + 1) ^ 2 : ℕ) := by exact_mod_cast Nat.one_le_pow _ _ (Nat.succ_pos _)
  have number_field_polynomial_4 : 1 ≤ Real.exp L := Real.one_le_exp hL
  have hco_100 : ∀ k, bivariate_polynomial_height_1 (G.coeff k) ≤ ((a * N + 1) ^ 2 : ℕ) * Real.exp L := fun k =>
    bivariate_height_le_exp_of_coeff_bound _ (hG.factor_coeff_total_degree_le k) (h_loc_23519 k)
  have h_loc_1738 : ∀ k, bivariate_polynomial_height_1 (H.coeff k) ≤ ((a * N + 1) ^ 2 : ℕ) * Real.exp L := fun k =>
    bivariate_height_le_exp_of_coeff_bound _ (h_loc_10253 k) (hHL k)
  obtain ⟨B, h_arg_4920⟩ : ∃ B : ℝ, B = 1 + ∑ k ∈ Finset.range (N + 1), bivariate_polynomial_height_1 (G.coeff k) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [h_arg_4920]
    exact add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => polynomial_size_nonneg _)
  have h_loc_22652 : B ≤ 1 + (N + 1) * (((a * N + 1) ^ 2 : ℕ) * Real.exp L) := by
    have h := Finset.sum_le_sum (s := Finset.range (N + 1)) (fun k _ => hco_100 k)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    push_cast at h ⊢
    rw [h_arg_4920]
    linarith
  have hM : ∀ i j, bivariate_polynomial_height_1
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' h_measurable_43).basis (AdjoinRoot.root G) i j) ≤ B := by
    intro i j
    rw [h_arg_4920, ← h_le_4422]
    exact root_multiplication_entry_height_le G h_measurable_43 i j
  have hcard : Fintype.card (Fin (AdjoinRoot.powerBasis' h_measurable_43).dim) = N := by
    rw [Fintype.card_fin, AdjoinRoot.powerBasis'_dim, h_le_4422]
  have hP : ∀ i j, bivariate_polynomial_height_1
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' h_measurable_43).basis (AdjoinRoot.mk G H) i j) ≤
      ∑ k ∈ Finset.range (N + 1), ((a * N + 1) ^ 2 : ℕ) * Real.exp L * (N * B) ^ k := by
    intro i j
    rw [← AdjoinRoot.aeval_eq, ← Polynomial.aeval_algHom_apply,
      Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hHN), Matrix.sum_apply]
    refine (bivariate_height_sum_le_1 _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [Matrix.smul_apply, smul_eq_mul]
    refine (polynomial_height_mul_le _ _).trans (mul_le_mul (h_loc_1738 k) ?_ (polynomial_size_nonneg _) (by positivity))
    have h := matrix_pow_entry_height_le _ hB0 hM k i j
    rwa [hcard] at h
  have dif_105 : bivariate_polynomial_height_1 (bivariate_resultant_1 G H) ≤ N.factorial *
      (∑ k ∈ Finset.range (N + 1), ((a * N + 1) ^ 2 : ℕ) * Real.exp L * (N * B) ^ k) ^ N := by
    have h := det_height_le_factorial_mul_pow _ hP
    rw [hcard, ← Algebra.norm_eq_matrix_det] at h
    exact h
  have hsum := geometric_sum_bound N hs1 number_field_polynomial_4 hB0 h_loc_22652
  refine log_max_le_polynomial_size_bound a N d hL ?_
  calc house (((bivariate_resultant_1 G H).coeff m : 𝓞 F) : F) ≤ bivariate_polynomial_height_1 (bivariate_resultant_1 G H) := house_coeff_le_height_1 _ m
    _ ≤ N.factorial *
        (∑ k ∈ Finset.range (N + 1), ((a * N + 1) ^ 2 : ℕ) * Real.exp L * (N * B) ^ k) ^ N := dif_105
    _ ≤ N.factorial * (((N + 1) * (N + 2) * ((a * N + 1) ^ 2 : ℕ) * Real.exp L) ^ (N + 1)) ^ N := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ hsum N) (Nat.cast_nonneg _)
        exact Finset.sum_nonneg fun k _ =>
          mul_nonneg (by positivity) (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hB0) _)
    _ = _ := by
        have hq : ((N : ℝ) + 1) * (N + 2) * ((a * N + 1) ^ 2 : ℕ) * Real.exp L =
            (((N + 1) * (N + 2) * (a * N + 1) ^ 2 : ℕ) : ℝ) * Real.exp L := by
          push_cast
          ring
        rw [← pow_mul', hq, mul_pow, ← mul_assoc]
        congr 1
        norm_cast

end w_arith.IntegralPoints_1.AllDegrees_1
