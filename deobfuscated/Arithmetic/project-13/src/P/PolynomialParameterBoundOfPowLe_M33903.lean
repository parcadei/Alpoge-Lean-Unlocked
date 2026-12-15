import P.ExistsCommonNumberField_M31033

section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.bounded_directional_polynomial_tests
namespace univariate_abs_bound
open Polynomial w_arith.One

variable {L : Type} [Field L] [CharZero L]

theorem coeff_zero_of_constant_coeff_zero {m : ℕ} {P : (PowerSeries L)[X]} (hP : P.Monic)
    (hm : P.natDegree = m)
    (hs : ∀ s ∈ recursive_coefficients m P, PowerSeries.coeff 0 s = 0 → s = 0) (k : ℕ)
    (hk : PowerSeries.coeff 0 (P.coeff k) = 0) : P.coeff k = 0 := by
  rcases lt_trichotomy k m with h | rfl | h
  · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    apply hs _ _ hk
    simp only [recursive_coefficients, List.mem_append, List.mem_map, List.mem_range]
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
    (s ∈ recursive_coefficients n (indexed_polynomial_transform_1 n g) → s ∈ recursive_coefficients (n + 1) g) ∧
    (∀ k ≤ n, s ∈ recursive_coefficients n (polynomial_transform n k g) → s ∈ recursive_coefficients (n + 1) g) ∧
    (∀ k ≤ n, s = g.coeff k → s ∈ recursive_coefficients (n + 1) g) := by
  simp only [recursive_coefficients, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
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
      eval_map,
    eval₂_hom]

omit [CharZero L] in
theorem derivative_eval_one_eq_sum {N : ℕ} {G : L[X]} (hG : G.natDegree ≤ N) :
    (derivative G).eval 1 = ∑ k ∈ Finset.range (N + 1), (k : L) * G.coeff k := by
  have hlt : (derivative G).natDegree < N + 1 := by
    have := natDegree_derivative_le G
    omega
  rw [eval_eq_sum_range' hlt, Finset.sum_range_succ' (fun k => (k : L) * G.coeff k),
      Finset.sum_range_succ,
    coeff_derivative, coeff_eq_zero_of_natDegree_lt (show G.natDegree < N + 1 by omega)]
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

open Polynomial w_arith.One univariate_abs_bound in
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
        constant_mul_witt_coordinate (Or.inr h_loc_99),
      ← map_add]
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

end w_arith.Variants_1.PrimeFamilyCompatibility.bounded_directional_polynomial_tests

end

end

section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.bounded_directional_polynomial_tests

private lemma non_102 {L : Type} [Field L] {w : AbsoluteValue L ℝ} (hw : IsNonarchimedean w)
    (n : ℤ) :
    w (n : L) ≤ 1 :=
  hw.apply_intCast_le_one (by simp) (by simp) (fun a => w.map_neg a)

private lemma one_le_abs_of_not_dvd {L : Type} [Field L] {w : AbsoluteValue L ℝ} {q n : ℕ} (hq : q.Prime)
    (hw : IsNonarchimedean w) (hwq : w (q : L) = (q : ℝ)⁻¹) (hn : ¬ q ∣ n) : 1 ≤ w (n : L) := by
  have hcop : Nat.Coprime n q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hn).symm
  have h_loc_9115 := Nat.gcd_eq_gcd_ab n q
  rw [hcop.gcd_eq_one] at h_loc_9115
  have hL : (1 : L) = (n : L) * (Nat.gcdA n q : L) + (q : L) * (Nat.gcdB n q : L) := by
    have h := congrArg (Int.cast : ℤ → L) h_loc_9115
    push_cast at h
    exact h
  have h_loc_19775 : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hq.one_lt)
  by_contra hle
  have hlt := not_le.mp hle
  have h1 : w ((n : L) * (Nat.gcdA n q : L)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (non_102 hw _)) hlt
  have h2 : w ((q : L) * (Nat.gcdB n q : L)) < 1 := by
    rw [map_mul, hwq]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (non_102 hw _)) h_loc_19775
  have := hw ((n : L) * (Nat.gcdA n q : L)) ((q : L) * (Nat.gcdB n q : L))
  rw [← hL, map_one] at this
  exact absurd (lt_of_le_of_lt this (max_lt h1 h2)) (lt_irrefl 1)

private lemma abs_rat_le_one_of_not_dvd_den {L : Type} [Field L] [CharZero L] {w : AbsoluteValue L ℝ} {q : ℕ}
    (hq : q.Prime)
    (hw : IsNonarchimedean w) (hwq : w (q : L) = (q : ℝ)⁻¹) {r : ℚ} (hr : ¬ q ∣ r.den) :
        w (r : L) ≤ 1 := by
  rw [Rat.cast_def, map_div₀]
  have hden := one_le_abs_of_not_dvd (L := L) hq hw hwq hr
  rw [div_le_one (by linarith)]
  exact (non_102 hw r.num).trans hden

private lemma prime_not_dvd_den_add {q : ℕ} (hq : q.Prime) {a b : ℚ} (ha : ¬ q ∣ a.den)
    (hb : ¬ q ∣ b.den) :
    ¬ q ∣ (a + b).den :=
  fun h => (hq.dvd_mul.mp (h.trans (Rat.add_den_dvd a b))).elim ha hb

private lemma not_dvd_den_mul {q : ℕ} (hq : q.Prime) {a b : ℚ} (ha : ¬ q ∣ a.den)
    (hb : ¬ q ∣ b.den) :
    ¬ q ∣ (a * b).den :=
  fun h => (hq.dvd_mul.mp (h.trans (Rat.mul_den_dvd a b))).elim ha hb

private lemma prime_not_dvd_den_add_nat_mul {q : ℕ} (hq : q.Prime) {e f : ℚ} (k : ℕ) (he : ¬ q ∣ e.den)
    (hf : ¬ q ∣ f.den) : ¬ q ∣ (e + k * f).den := by
  refine prime_not_dvd_den_add hq he (not_dvd_den_mul hq ?_ hf)
  simpa using hq.one_lt.ne'

private lemma nonarchimedean_sum_lt_1 {L : Type} [Field L] {w : AbsoluteValue L ℝ} (hw : IsNonarchimedean w)
    {s : Finset ℕ}
    (hs : s.Nonempty) (t : ℕ → L) {C : ℝ} (ht : ∀ i ∈ s, w (t i) < C) : w (∑ i ∈ s, t i) < C := by
  obtain ⟨b, hb, hle⟩ := hw.finset_image_add_of_nonempty t hs
  exact lt_of_le_of_lt hle (ht b hb)

theorem polynomial_absolute_value_condition_holds : zero_case_polynomial_absolute_value_condition := by
  intro L _ _ w q N ρ j z automorphy_factor_norm_bounds e f hq hw hwq hρ hf h_loc_8439 hG h_le_6314 integral_linear_independence heq
  set G := ∑ i ∈ Finset.range (N + 1), (i : L) * z i with h_loc_7129
  have eva_108 : (Finset.range (N + 1)).Nonempty := ⟨0, by simp⟩
  obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_max_image (Finset.range (N + 1)) (fun k => w (z k)) eva_108
  have h_ne_zero_794 : z k₀ ≠ 0 := by
    intro h0
    apply hG
    refine Finset.sum_eq_zero fun i hi => ?_
    have hle : w (z i) ≤ 0 := by simpa [h0] using hmax i hi
    have hzi : z i = 0 := by
      by_contra hzi
      exact absurd (w.pos hzi) (not_lt.mpr hle)
    rw [hzi, mul_zero]
  have h_le_1038 : k₀ ≤ N := Finset.mem_range_succ_iff.mp hk₀
  obtain ⟨he₀, hv₀, -⟩ := integral_linear_independence k₀ h_le_1038 h_ne_zero_794
  have h_lt_1250 : 0 < w G := w.pos hG
  set μ : ℚ := e k₀ + k₀ * f with hμ
  set t : ℕ → L := fun i => z i * (automorphy_factor_norm_bounds i - ρ * e i) + ρ *
      (z i * (((e i + i * f : ℚ) : L) - (μ : L))) with ht
  have hsum : ∑ i ∈ Finset.range (N + 1), t i
      = ∑ i ∈ Finset.range (N + 1), z i * automorphy_factor_norm_bounds i + ρ * f * G - ρ * μ * ∑ i ∈ Finset.range (N + 1),
          z i := by
    rw [h_loc_7129, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ht]
    push_cast
    ring
  rw [h_loc_8439, mul_zero, sub_zero] at hsum
  have hlo_102 : G * (j - ρ * f) = -∑ i ∈ Finset.range (N + 1), t i := by
    rw [hsum]
    linear_combination heq
  have hlt : w (G * (j - ρ * f)) < w G := by
    rw [hlo_102, w.map_neg]
    refine nonarchimedean_sum_lt_1 hw ⟨0, by simp⟩ t fun i hi => ?_
    have nonnegative_scale_3 : i ≤ N := Finset.mem_range_succ_iff.mp hi
    by_cases hzi : z i = 0
    · simpa [ht, hzi] using h_lt_1250
    obtain ⟨five_dimensional_bracket, h_loc_18471, h_loc_8760⟩ := integral_linear_independence i nonnegative_scale_3 hzi
    have hzpos : 0 < w (z i) := w.pos hzi
    have h1 : w (z i * (automorphy_factor_norm_bounds i - ρ * e i)) < w G := by
      rw [map_mul]
      exact lt_of_lt_of_le (mul_lt_of_lt_one_right hzpos h_loc_8760) (h_le_6314 i nonnegative_scale_3)
    have h2 : w (ρ * (z i * (((e i + i * f : ℚ) : L) - (μ : L)))) < w G := by
      by_cases wed_100 : e i + i * f = μ
      · simpa [wed_100] using h_lt_1250
      have h_loc_8775 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
      have h_lt_97 : w (z i) < w (z k₀) := by
        refine lt_of_le_of_ne (hmax i hi) fun h_loc_23565 => wed_100 ?_
        rw [h_loc_18471, hv₀] at h_loc_23565
        have hr := le_antisymm ((Real.rpow_le_rpow_left_iff h_loc_8775).mp h_loc_23565.le)
          ((Real.rpow_le_rpow_left_iff h_loc_8775).mp h_loc_23565.ge)
        exact_mod_cast neg_injective hr
      have hdiff : w (((e i + i * f : ℚ) : L) - (μ : L)) ≤ 1 := by
        rw [← Rat.cast_sub]
        refine abs_rat_le_one_of_not_dvd_den hq hw hwq ?_
        rw [sub_eq_add_neg]
        refine prime_not_dvd_den_add hq (prime_not_dvd_den_add_nat_mul hq i five_dimensional_bracket hf) ?_
        rw [Rat.neg_den]
        exact prime_not_dvd_den_add_nat_mul hq k₀ he₀ hf
      rw [map_mul, map_mul]
      calc w ρ * (w (z i) * w (((e i + i * f : ℚ) : L) - (μ : L))) ≤ 1 * (w (z i) * 1) := by
            gcongr
        _ < w (z k₀) := by rw [one_mul, mul_one]; exact h_lt_97
        _ ≤ w G := h_le_6314 k₀ h_le_1038
    exact lt_of_le_of_lt (hw _ _) (max_lt h1 h2)
  rw [map_mul] at hlt
  exact (mul_lt_iff_lt_one_right h_lt_1250).mp hlt

end w_arith.Variants_1.PrimeFamilyCompatibility.bounded_directional_polynomial_tests

end

end
