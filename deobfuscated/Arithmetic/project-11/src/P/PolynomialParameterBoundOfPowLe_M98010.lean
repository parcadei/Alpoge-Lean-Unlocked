import P.AbsoluteValueConditionZero_M80657

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.bounded_directional_polynomial_tests
namespace univariate_abs_bound
open Polynomial NumberFieldPolynomials_7.dedekind_domain_field_condition_2

variable {L : Type} [Field L] [CharZero L]

theorem coeff_zero_of_constant_coeff_zero {m : ℕ} {P : (PowerSeries L)[X]} (hP : P.Monic)
    (hm : P.natDegree = m)
    (hs : ∀ s ∈ dedekind_domain_field_condition_2.recursive_coefficients m P, PowerSeries.coeff 0 s = 0 → s = 0) (k : ℕ)
    (hk : PowerSeries.coeff 0 (P.coeff k) = 0) : P.coeff k = 0 := by
  rcases lt_trichotomy k m with h | rfl | h
  · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    apply hs _ _ hk
    simp only [dedekind_domain_field_condition_2.recursive_coefficients, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl (Or.inl ⟨k, h, rfl⟩)
  · rw [← hm, hP.coeff_natDegree] at hk
    simp at hk
  · exact coeff_eq_zero_of_natDegree_lt (hm ▸ h)

theorem monic_and_nat_degree_pred {n : ℕ} {g : (PowerSeries L)[X]} (hg : g.Monic)
    (hd : g.natDegree = n + 1) :
    (indexed_polynomial_transform_1 n g).Monic ∧ (indexed_polynomial_transform_1 n g).natDegree = n := by
  have hle : (indexed_polynomial_transform_1 n g).natDegree ≤ n := by
    unfold indexed_polynomial_transform_1
    refine (natDegree_smul_le _ _).trans ((natDegree_derivative_le g).trans ?_)
    omega
  have hc : (indexed_polynomial_transform_1 n g).coeff n = 1 := by
    have h1 : g.coeff (n + 1) = 1 := by rw [← hd]; exact hg.coeff_natDegree
    simp only [indexed_polynomial_transform_1, coeff_smul, coeff_derivative, h1, one_mul]
    rw [show ((n : PowerSeries L) + 1) =
        algebraMap ℚ (PowerSeries L) (n + 1) by simp, Algebra.smul_def,
      ← map_mul, inv_mul_cancel₀ (Nat.cast_add_one_ne_zero n), map_one]
  refine ⟨monic_of_natDegree_le_of_coeff_eq_one n hle hc, le_antisymm hle ?_⟩
  exact le_natDegree_of_ne_zero (by rw [hc]; exact one_ne_zero)

theorem transform_monic_and_degree (n k : ℕ) (g : (PowerSeries L)[X]) :
    (polynomial_transform n k g).Monic ∧ (polynomial_transform n k g).natDegree = n := by
  refine ⟨Matrix.charpoly_monic _, ?_⟩
  rw [polynomial_transform, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem recursive_coefficients_successor {n : ℕ} {g : (PowerSeries L)[X]} {s : PowerSeries L} :
    (s ∈ dedekind_domain_field_condition_2.recursive_coefficients n (indexed_polynomial_transform_1 n g) → s ∈ dedekind_domain_field_condition_2.recursive_coefficients (n + 1) g) ∧
    (∀ k ≤ n, s ∈ dedekind_domain_field_condition_2.recursive_coefficients n (polynomial_transform n k g) → s ∈ dedekind_domain_field_condition_2.recursive_coefficients (n + 1) g) ∧
    (∀ k ≤ n, s = g.coeff k → s ∈ dedekind_domain_field_condition_2.recursive_coefficients (n + 1) g) := by
  simp only [dedekind_domain_field_condition_2.recursive_coefficients, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨fun h => Or.inl (Or.inr h), fun k hk h => Or.inr ⟨k, by omega, h⟩,
    fun k hk h => Or.inl (Or.inl ⟨k, by omega, h.symm⟩)⟩

omit [CharZero L] in
theorem hasse_deriv_nat_degree_of_monic {n : ℕ} {g : (PowerSeries L)[X]} (hg : g.Monic) (hd : g.natDegree = n + 1) :
    hasseDeriv (n + 1) g = 1 := by
  have h0 : (hasseDeriv (n + 1) g).natDegree = 0 := by
    have := natDegree_hasseDeriv_le g (n + 1)
    omega
  have h1 : g.coeff (n + 1) = 1 := by rw [← hd]; exact hg.coeff_natDegree
  rw [eq_C_of_natDegree_eq_zero h0, hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one,
      one_mul, h1, C_1]

omit [CharZero L] in
theorem hasse_deriv_eval_zero_eq_coeff (k : ℕ) (g : (PowerSeries L)[X]) : (hasseDeriv k g).eval 0 =
    g.coeff k := by
  rw [← coeff_zero_eq_eval_zero, hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one, one_mul]

omit [CharZero L] in
theorem witt_coeff_zero_eval (p : (PowerSeries L)[X]) (a : PowerSeries L) :
    PowerSeries.coeff 0 (p.eval a) = (p.map PowerSeries.constantCoeff).eval
        (PowerSeries.coeff 0 a) := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    eval_map, eval₂_hom]

omit [CharZero L] in
theorem derivative_eval_one_eq_sum {N : ℕ} {G : L[X]} (hG : G.natDegree ≤ N) :
    (derivative G).eval 1 = ∑ k ∈ Finset.range (N + 1), (k : L) * G.coeff k := by
  have hlt : (derivative G).natDegree < N + 1 := by
    have := natDegree_derivative_le G
    omega
  rw [eval_eq_sum_range' hlt, Finset.sum_range_succ' (fun k => (k : L) * G.coeff k),
    Finset.sum_range_succ, coeff_derivative,
        coeff_eq_zero_of_natDegree_lt (show G.natDegree < N + 1 by omega)]
  simp only [one_pow, mul_one, zero_mul, add_zero, Nat.cast_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_derivative]
  push_cast
  ring

omit [CharZero L] in
theorem constant_mul_witt_coordinate {s : PowerSeries L} (hs : s = 0 ∨ PowerSeries.coeff 0 s ≠ 0) :
    PowerSeries.coeff 0 s * witt_coordinate s = PowerSeries.coeff 1 s := by
  rcases hs with rfl | hs
  · simp [witt_coordinate]
  · rw [witt_coordinate]
    field_simp

theorem pol_103 {n d : ℕ} {M : ℝ} (hnd : n + 1 ≤ d) (hM : 1 ≤ M) :
    2 + (n + 2 : ℝ) * 4 ^ (n + 1) * M ≤ 4 * d * 4 ^ d * M := by
  have h4 : (4 : ℝ) ^ (n + 1) ≤ 4 ^ d := pow_le_pow_right₀ (by norm_num) hnd
  have h_loc_135 : (n : ℝ) + 1 ≤ d := by exact_mod_cast hnd
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ d := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h_loc_2831 : (4 : ℝ) ≤ 4 ^ d := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (by omega : 1 ≤ d)
  have hP : (4 : ℝ) ≤ 4 ^ d * M := by nlinarith
  have h1 : (n + 2 : ℝ) * 4 ^ (n + 1) ≤ (d + 1) * 4 ^ d :=
    mul_le_mul (by linarith) h4 (by positivity) (by positivity)
  have h2 : (n + 2 : ℝ) * 4 ^ (n + 1) * M ≤ (d + 1) * (4 ^ d * M) := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 exists_normalized_moment_derivative) (by positivity : (0 : ℝ) ≤ 4 ^ d * M)]

end univariate_abs_bound

open Polynomial NumberFieldPolynomials_7.dedekind_domain_field_condition_2 univariate_abs_bound in
theorem univariate_abs_estimate : univariate_abs_bound := by
  intro hCB h_loc_10601 h_loc_17646 h_loc_10562 h_le_822 h_le_5627 L _ _ _ w d n hnd ih g hg exists_weighted_homogeneous_monic_relation hsym x hx hx0
  set M := max 1 (w (d.factorial : L))⁻¹ with h_arg_5284
  set c := 4 * (d : ℝ) * 4 ^ d * M with h_arg_12545
  set B := c ^ n with h_arg_4920
  have hM : 1 ≤ M := le_max_left _ _
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ 4 * d := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    linarith
  have hc : 1 ≤ c :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le exists_normalized_moment_derivative
        (one_le_pow₀ (by norm_num))) hM
  have hB : 1 ≤ B := one_le_pow₀ hc
  have h_loc_21234 : local_power_series_bound w n (indexed_polynomial_transform_1 n g) := by
    intro s hs
    exact hsym s (recursive_coefficients_successor.1 hs)
  have h_le_4295 : ∀ k ≤ n, local_power_series_bound w n (polynomial_transform n k g) := by
    intro k hk s hs
    exact hsym s (recursive_coefficients_successor.2.1 k hk hs)
  have h_le_3150 : ∀ k ≤ n, w (witt_coordinate (g.coeff k)) ≤ 1 :=
      fun k hk => (hsym _ (recursive_coefficients_successor.2.2 k hk rfl)).2
  obtain ⟨h_loc_21879, h_le_2598⟩ := monic_and_nat_degree_pred hg exists_weighted_homogeneous_monic_relation
  have hxu : PowerSeries.coeff 0 x ≠ 0 :=
    h_loc_10601 L g x hg (coeff_zero_of_constant_coeff_zero hg exists_weighted_homogeneous_monic_relation fun s hs => (hsym s hs).1) hx hx0
  obtain ⟨a, ha, hy, hyx, hyb, hc0, h_le_1258⟩ := h_le_822 L w n g x hg exists_weighted_homogeneous_monic_relation (fun s hs => (hsym s hs).1) hx
  have hle_124 : witt_coordinate (0 : PowerSeries L) = 0 := by simp [witt_coordinate]
  have h_loc_12726 : witt_coordinate (1 : PowerSeries L) = 0 := by simp [witt_coordinate]
  have h_lt_297 : w (witt_coordinate a) ≤ B := by
    rcases eq_or_ne a 0 with rfl | ha0
    · rw [hle_124, map_zero]
      linarith
    · exact ih _ h_loc_21879 h_le_2598 h_loc_21234 a (ha.resolve_left ha0) ha0
  have hau : a = 0 ∨ PowerSeries.coeff 0 a ≠ 0 := by
    rcases eq_or_ne a 0 with h | ha0
    · exact Or.inl h
    · exact Or.inr (h_loc_10601 L _ a h_loc_21879 (coeff_zero_of_constant_coeff_zero h_loc_21879 h_le_2598 fun s hs => (h_loc_21234 s hs).1)
        (ha.resolve_left ha0) ha0)
  have h_loc_24255 : ∀ k < n + 1 + 1, w (witt_coordinate ((hasseDeriv k g).eval a)) ≤ B := by
    intro k hk
    by_cases hz : (hasseDeriv k g).eval a = 0
    · rw [hz, hle_124, map_zero]
      linarith
    by_cases analytic_bound_of_normalizer_reduction : k ≤ n
    · rcases eq_or_ne a 0 with rfl | ha0
      · rw [hasse_deriv_eval_zero_eq_coeff]
        exact (h_le_3150 k analytic_bound_of_normalizer_reduction).trans hB
      · obtain ⟨mem_of_coeff_mem, h_loc_18780⟩ := transform_monic_and_degree n k g
        exact ih _ mem_of_coeff_mem h_loc_18780 (h_le_4295 k analytic_bound_of_normalizer_reduction) _ (h_le_1258 ha0 k analytic_bound_of_normalizer_reduction) hz
    · obtain rfl : k = n + 1 := by omega
      rw [hasse_deriv_nat_degree_of_monic hg exists_weighted_homogeneous_monic_relation, eval_one, h_loc_12726, map_zero]
      linarith
  rcases hy with hy0 | h_loc_99
  · obtain rfl : x = a := sub_eq_zero.1 hy0
    calc w (witt_coordinate x) ≤ B := h_lt_297
      _ ≤ c * B := le_mul_of_one_le_left (by linarith) hc
      _ = c ^ (n + 1) := by rw [pow_succ, mul_comm]
  have eva_108 : PowerSeries.coeff 0 a ≠ PowerSeries.coeff 0 x := by
    intro h
    apply h_loc_99
    rw [map_sub, h, sub_self]
  have hg0 : (g.map PowerSeries.constantCoeff).eval (PowerSeries.coeff 0 x) = 0 := by
    rw [← witt_coeff_zero_eval, hx, map_zero]
  have h_loc_19040 : ∀ b, (derivative (g.map PowerSeries.constantCoeff)).eval b = 0 →
      w (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) ≤ w (PowerSeries.coeff 0 x - b) := by
    intro b hb
    rw [← map_sub]
    exact hyb b hb
  obtain ⟨continuous_matrix_eq, h_loc_19712, hgd, hco_100, h_loc_16545⟩ := h_loc_10562 L w _ _ _ hg0 eva_108 h_loc_19040
  have h_le_8386 : ((g.map PowerSeries.constantCoeff).comp (C (PowerSeries.coeff 0 a) +
      C (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) * X)).natDegree ≤ n + 1 := by
    refine natDegree_comp_le.trans ?_
    have h1 : (C (PowerSeries.coeff 0 a) + C
        (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) * X).natDegree ≤ 1 := by
      compute_degree
    have h2 := (natDegree_map_le (f := PowerSeries.constantCoeff) (p := g)).trans exists_weighted_homogeneous_monic_relation.le
    nlinarith
  generalize (g.map PowerSeries.constantCoeff).comp (C (PowerSeries.coeff 0 a) +
      C (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) * X) = G at continuous_matrix_eq h_loc_19712 hco_100 h_loc_16545 h_le_8386
  have hz : ∀ k, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 (x - a) ^ k =
      G.coeff k := by
    intro k
    rw [h_loc_16545 k, witt_coeff_zero_eval, ← hasseDeriv_map, map_sub]
  obtain ⟨-, polynomial_relation_iff⟩ := h_loc_17646 L g a (x - a) (by rw [show a + (x - a) = x by ring]; exact hx) h_loc_99 hc0
  rw [exists_weighted_homogeneous_monic_relation] at polynomial_relation_iff
  simp only [hz] at polynomial_relation_iff
  rw [← derivative_eval_one_eq_sum h_le_8386] at polynomial_relation_iff
  have h_loc_14352 : (derivative G).eval 1 ≠ 0 := by
    rw [h_loc_19712]
    exact mul_ne_zero (sub_ne_zero.2 eva_108.symm) hgd
  have h_loc_1919 : ∀ k, w (G.coeff k) ≤ 4 ^ (n + 1) * M * w ((derivative G).eval 1) := by
    intro k
    refine (hCB L w G (n + 1) k h_le_8386 continuous_matrix_eq hco_100).1.trans ?_
    gcongr
    exact h_le_5627 L w (n + 1) d hnd
  have h_loc_10244 : w (witt_coordinate (x - a)) ≤ (n + 2) * 4 ^ (n + 1) * M * B := by
    have h_mem_1693 : 0 < w ((derivative G).eval 1) := w.pos h_loc_14352
    have h1 : w ((derivative G).eval 1) * w (witt_coordinate (x - a)) ≤
        ∑ k ∈ Finset.range (n + 1 + 1), 4 ^ (n + 1) * M * w ((derivative G).eval 1) * B := by
      rw [← map_mul, eq_neg_of_add_eq_zero_left polynomial_relation_iff, AbsoluteValue.map_neg]
      refine (AbsoluteValue.sum_le w _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      rw [map_mul]
      exact mul_le_mul (h_loc_1919 k) (h_loc_24255 k (Finset.mem_range.1 hk)) (w.nonneg _) (by positivity)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    refine le_of_mul_le_mul_left (h1.trans_eq ?_) h_mem_1693
    push_cast
    ring
  have hsum : PowerSeries.coeff 0 x * witt_coordinate x =
      PowerSeries.coeff 0 a * witt_coordinate a + PowerSeries.coeff 0 (x - a) * witt_coordinate (x - a) := by
    rw [constant_mul_witt_coordinate (Or.inr hxu), constant_mul_witt_coordinate hau,
      constant_mul_witt_coordinate (Or.inr h_loc_99), ← map_add]
    congr 1
    ring
  have ha0 : w (PowerSeries.coeff 0 a) ≤ 2 * w (PowerSeries.coeff 0 x) := by
    have h : PowerSeries.coeff 0 a = PowerSeries.coeff 0 x + -PowerSeries.coeff 0 (x - a) := by
      rw [map_sub]
      ring
    rw [h]
    refine (w.add_le _ _).trans ?_
    rw [AbsoluteValue.map_neg]
    linarith
  have hwx : 0 < w (PowerSeries.coeff 0 x) := w.pos hxu
  have hfin : w (PowerSeries.coeff 0 x) * w (witt_coordinate x) ≤
      w (PowerSeries.coeff 0 x) * ((2 + (n + 2) * 4 ^ (n + 1) * M) * B) := by
    rw [← map_mul, hsum]
    refine (w.add_le _ _).trans ?_
    rw [map_mul, map_mul]
    have e1 := mul_le_mul ha0 h_lt_297 (w.nonneg _) (by positivity)
    have e2 := mul_le_mul hyx h_loc_10244 (w.nonneg _) (w.nonneg _)
    calc _ ≤ 2 * w (PowerSeries.coeff 0 x) * B +
          w (PowerSeries.coeff 0 x) * ((n + 2) * 4 ^ (n + 1) * M * B) := add_le_add e1 e2
      _ = _ := by ring
  calc w (witt_coordinate x) ≤ (2 + (n + 2) * 4 ^ (n + 1) * M) * B := le_of_mul_le_mul_left hfin hwx
    _ ≤ c * B := mul_le_mul_of_nonneg_right (pol_103 hnd hM) (by linarith)
    _ = c ^ (n + 1) := by rw [pow_succ, mul_comm]

end ExplicitBounds_1.NumberFieldPolynomials_7.bounded_directional_polynomial_tests
