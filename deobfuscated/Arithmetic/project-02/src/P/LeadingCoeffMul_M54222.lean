import P.ModelLiftingPrinciples_M31198

noncomputable section

open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.DerivationEmbeddingInvariance.PolynomialDegree

open w_arith.PolynomialLinearAlgebra_1.Genus_1
open HahnSeries (single)

variable {R : Type} [CommRing R]

private theorem leading_coeff_mul_1 {u v : R⸨X⸩} {p q : ℤ} (hu : ∀ m < p, u.coeff m = 0)
    (wed_100 : ∀ m < q, v.coeff m = 0) :
    (∀ m < p + q, (u * v).coeff m = 0) ∧ (u * v).coeff (p + q) = u.coeff p * v.coeff q := by
  have hle : ∀ {m : ℤ} {weighted_polynomial_degree : ℤ × ℤ},
      weighted_polynomial_degree ∈ Finset.antidiagonal u.isPWO_support v.isPWO_support m → p ≤ weighted_polynomial_degree.1 ∧ q ≤ weighted_polynomial_degree.2 ∧ weighted_polynomial_degree.1 + weighted_polynomial_degree.2 = m := by
    intro m weighted_polynomial_degree h
    rw [Finset.mem_antidiagonal] at h
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨not_lt.1 fun hlt => h1 (hu _ hlt), not_lt.1 fun hlt => h2 (wed_100 _ hlt), h3⟩
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun weighted_polynomial_degree hij => ?_
    obtain ⟨h1, h2, h3⟩ := hle hij
    omega
  · rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_single (p, q) (fun weighted_polynomial_degree hij eva_108 => ?_) (fun hnot => ?_)
    · obtain ⟨h1, h2, h3⟩ := hle hij
      exact absurd (Prod.ext (by omega) (by omega)) eva_108
    · by_contra h
      apply hnot
      rw [Finset.mem_antidiagonal]
      exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h, rfl⟩

private theorem pow_initial_coeff {u : R⸨X⸩} {p : ℤ} (hu : ∀ m < p, u.coeff m = 0) (k : ℕ) :
    (∀ m < k * p, (u ^ k).coeff m = 0) ∧ (u ^ k).coeff (k * p) = u.coeff p ^ k := by
  induction k with
  | zero =>
    refine ⟨fun m hm => ?_, ?_⟩
    · simp only [Nat.cast_zero, zero_mul] at hm
      simp [HahnSeries.coeff_one, hm.ne]
    · simp [HahnSeries.coeff_one]
  | succ k ih =>
    have h := leading_coeff_mul_1 ih.1 hu
    have e : ((k + 1 : ℕ) : ℤ) * p = k * p + p := by push_cast; ring
    rw [e, pow_succ, pow_succ, ← ih.2]
    exact h

private theorem geometric_sum_leading_coeff {u v : R⸨X⸩} {p : ℤ} (hu : ∀ m < p, u.coeff m = 0)
    (wed_100 : ∀ m < p, v.coeff m = 0) (hu1 : u.coeff p = 1) (hv1 : v.coeff p = 1) (k : ℕ) :
    (∀ m < ((k : ℤ) - 1) * p, (∑ i ∈ Finset.range k, u ^ i * v ^ (k - 1 - i)).coeff m = 0) ∧
      (∑ i ∈ Finset.range k, u ^ i * v ^ (k - 1 - i)).coeff (((k : ℤ) - 1) * p) = k := by
  have h_loc_5629 : ∀ i ∈ Finset.range k, (∀ m < ((k : ℤ) - 1) * p, (u ^ i * v ^ (k - 1 - i)).coeff m = 0) ∧
      (u ^ i * v ^ (k - 1 - i)).coeff (((k : ℤ) - 1) * p) = 1 := by
    intro i hi
    have hik : i < k := Finset.mem_range.1 hi
    have h := leading_coeff_mul_1 (pow_initial_coeff hu i).1 (pow_initial_coeff wed_100 (k - 1 - i)).1
    have e : (i : ℤ) * p + ((k - 1 - i : ℕ) : ℤ) * p = ((k : ℤ) - 1) * p := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [e] at h
    refine ⟨h.1, ?_⟩
    rw [h.2, (pow_initial_coeff hu i).2, (pow_initial_coeff wed_100 (k - 1 - i)).2, hu1, hv1, one_pow, one_pow,
      one_mul]
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [HahnSeries.coeff_sum]
    exact Finset.sum_eq_zero fun i hi => (h_loc_5629 i hi).1 m hm
  · rw [HahnSeries.coeff_sum, Finset.sum_congr rfl fun i hi => (h_loc_5629 i hi).2]
    simp

private theorem weighted_relation_leading_terms {a b : ℕ} {y z : R⸨X⸩} {F : MvPolynomial (Fin 2) R} (ha : 0 < a)
    (hF : matrix_local_bound a b y z F) :
    F.coeff (Finsupp.single 1 a) = 1 ∧
      ∀ d ∈ F.support, d 1 ≠ 0 → d ≠ Finsupp.single 1 a → d 0 * a + d 1 * b < a * b := by
  classical
  have eva_108 : (Finsupp.single 0 b : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 a := by
    intro h
    have := congrArg (fun d : Fin 2 →₀ ℕ => d 1) h
    simp at this
    omega
  refine ⟨?_, fun d hd exists_normalized_moment_derivative hda => ?_⟩
  · have h : Finsupp.single 1 a ∉ (F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b).support := by
      intro hmem
      have := hF.2 _ hmem
      simp at this
    rw [MvPolynomial.notMem_support_iff] at h
    simp [MvPolynomial.coeff_X_pow, eva_108] at h
    linear_combination h
  · apply hF.2
    have hdb : Finsupp.single 0 b ≠ d := by
      intro h
      apply exists_normalized_moment_derivative
      rw [← h]
      simp
    rw [MvPolynomial.mem_support_iff]
    simpa [MvPolynomial.coeff_X_pow, Ne.symm hda, hdb] using MvPolynomial.mem_support_iff.1 hd

private theorem eval_sub_eval_factorization (F : MvPolynomial (Fin 2) R) (y z t : R⸨X⸩) :
    MvPolynomial.aeval ![y, z] F - MvPolynomial.aeval ![y, t] F =
      ∑ d ∈ F.support, algebraMap R R⸨X⸩ (F.coeff d) *
        (y ^ d 0 * (∑ i ∈ Finset.range (d 1), z ^ i * t ^ (d 1 - 1 - i)) * (z - t)) := by
  simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [mul_assoc (y ^ d 0), geom_sum₂_mul]
  ring

private theorem laurent_eval_difference_coeff {a b : ℕ} {y z : R⸨X⸩} {F : MvPolynomial (Fin 2) R} (ha : 0 < a)
    (hy : laurent_series_condition a y) (hz : laurent_series_condition b z) (hF : matrix_local_bound a b y z F) {n : ℤ} (hn : -(b : ℤ) < n) :
    (MvPolynomial.aeval ![y, z] F - MvPolynomial.aeval ![y, HahnSeries.truncLT n z] F).coeff
      (n - ((a : ℤ) - 1) * b) = a * z.coeff n := by
  classical
  set t : R⸨X⸩ := HahnSeries.truncLT n z with ht
  have htv : ∀ m < -(b : ℤ), t.coeff m = 0 := by
    intro m hm
    rw [ht, HahnSeries.coeff_truncLT]
    split_ifs
    exacts [hz.2 m hm, rfl]
  have mem_base_of_mem_dvr_localizations : t.coeff (-(b : ℤ)) = 1 := by rw [ht, HahnSeries.coeff_truncLT_of_lt hn, hz.1]
  have exi_115 : ∀ m < n, (z - t).coeff m = 0 := by
    intro m hm
    rw [HahnSeries.coeff_sub, ht, HahnSeries.coeff_truncLT_of_lt hm, sub_self]
  have smo_100 : (z - t).coeff n = z.coeff n := by
    rw [HahnSeries.coeff_sub, ht, HahnSeries.coeff_truncLT_of_le le_rfl, sub_zero]
  have hyv : ∀ m < -(a : ℤ), y.coeff m = 0 := hy.2
  have hG := geometric_sum_leading_coeff hz.2 htv hz.1 mem_base_of_mem_dvr_localizations
  obtain ⟨hFa, hei_109⟩ := weighted_relation_leading_terms ha hF
  rw [eval_sub_eval_factorization, HahnSeries.coeff_sum]
  simp only [algebra_map_eq_single_zero_3, HahnSeries.coeff_single_zero_mul]
  rw [Finset.sum_eq_single (Finsupp.single 1 a)]
  · have h := leading_coeff_mul_1 (hG a).1 exi_115
    have e : n - ((a : ℤ) - 1) * b = ((a : ℤ) - 1) * (-(b : ℤ)) + n := by ring
    have h0 : (Finsupp.single 1 a : Fin 2 →₀ ℕ) 0 = 0 := by simp
    rw [hFa, one_mul, h0, pow_zero, one_mul, Finsupp.single_eq_same, e]
    exact h.2.trans (by rw [(hG a).2, smo_100])
  · intro d hd hda
    by_cases exists_normalized_moment_derivative : d 1 = 0
    · simp [exists_normalized_moment_derivative]
    · have hw := hei_109 d hd exists_normalized_moment_derivative hda
      have h := leading_coeff_mul_1
        (leading_coeff_mul_1 (pow_initial_coeff hyv (d 0)).1 (hG (d 1)).1).1 exi_115
      have hlt : n - ((a : ℤ) - 1) * b < (d 0 : ℤ) * -(a : ℤ) + ((d 1 : ℤ) - 1) * -(b : ℤ) + n := by
        have hw' : ((d 0 : ℤ) * a + (d 1 : ℤ) * b) < (a : ℤ) * b := by exact_mod_cast hw
        nlinarith
      rw [h.1 _ hlt, mul_zero]
  · intro hnot
    rw [MvPolynomial.notMem_support_iff.1 hnot, zero_mul]

private theorem matrix_bound_congr_coeff {a b : ℕ} {y z z' : R⸨X⸩} {F : MvPolynomial (Fin 2) R} (ha : 0 < a)
    (hy : laurent_series_condition a y) (hz : laurent_series_condition b z) (hz' : laurent_series_condition b z') (hF : matrix_local_bound a b y z F)
    (h_loc_19329 : ∀ m : ℤ, m ≤ ((a * b : ℕ) : ℤ) - b → z.coeff m = z'.coeff m) {n : ℤ} (hn : n ≤ 0) :
    (MvPolynomial.aeval ![y, z'] F).coeff n = 0 := by
  classical
  have e : MvPolynomial.aeval ![y, z'] F =
      MvPolynomial.aeval ![y, z'] F - MvPolynomial.aeval ![y, z] F := by
    rw [hF.1, sub_zero]
  obtain ⟨-, hei_109⟩ := weighted_relation_leading_terms ha hF
  have hG := geometric_sum_leading_coeff hz'.2 hz.2 hz'.1 hz.1
  have exi_115 : ∀ m < ((a * b : ℕ) : ℤ) - b + 1, (z' - z).coeff m = 0 := by
    intro m hm
    rw [HahnSeries.coeff_sub, h_loc_19329 m (by omega), sub_self]
  rw [e, eval_sub_eval_factorization, HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun d hd => ?_
  simp only [algebra_map_eq_single_zero_3, HahnSeries.coeff_single_zero_mul]
  by_cases exists_normalized_moment_derivative : d 1 = 0
  · simp [exists_normalized_moment_derivative]
  have hw : d 0 * a + d 1 * b ≤ a * b := by
    by_cases hda : d = Finsupp.single 1 a
    · subst hda
      simp
    · exact (hei_109 d hd exists_normalized_moment_derivative hda).le
  have h := leading_coeff_mul_1
    (leading_coeff_mul_1 (pow_initial_coeff hy.2 (d 0)).1 (hG (d 1)).1).1 exi_115
  have hlt : n < (d 0 : ℤ) * -(a : ℤ) + ((d 1 : ℤ) - 1) * -(b : ℤ) + (((a * b : ℕ) : ℤ) - b + 1) := by
    have hw' : ((d 0 : ℤ) * a + (d 1 : ℤ) * b) ≤ (a : ℤ) * b := by exact_mod_cast hw
    push_cast
    nlinarith
  rw [h.1 _ hlt, mul_zero]

private theorem eq_zero_of_nonpos_coeff_zero (hbl : absolute_polynomial_bound) {g : ℕ} {C : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing) {h : R⸨X⸩}
    (hh : h ∈ C.ring) (h0 : ∀ n ≤ 0, h.coeff n = 0) : h = 0 := by
  rw [((hbl R g C hC).1 h).1 hh]
  have : ∀ l : ℕ, h.coeff (-(l : ℤ)) • C.f l = 0 := fun l => by rw [h0 _ (by omega), zero_smul]
  simp [this]

private theorem aeval_mem_of_integral_coeffs {A : Subalgebra R R⸨X⸩} {y z : R⸨X⸩} (hy : y ∈ A) (hz : z ∈ A)
    (F : MvPolynomial (Fin 2) R) : MvPolynomial.aeval ![y, z] F ∈ A := by
  induction F using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C]; exact A.algebraMap_mem a
  | add p q hp hq => rw [map_add]; exact A.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.aeval_X]
    refine A.mul_mem hp ?_
    fin_cases i
    exacts [hy, hz]

variable {L : Type} [Field L] [CharZero L]

private theorem matrix_local_bound_unique {a b : ℕ} {y z z' : L⸨X⸩} {F : MvPolynomial (Fin 2) L} (ha : 0 < a)
    (hy : laurent_series_condition a y) (hz : laurent_series_condition b z) (hz' : laurent_series_condition b z') (hF : matrix_local_bound a b y z F)
    (hF' : matrix_local_bound a b y z' F) : z = z' := by
  have key : ∀ k : ℕ, ∀ m < -(b : ℤ) + k, z.coeff m = z'.coeff m := by
    intro k
    induction k with
    | zero =>
      intro m hm
      rw [hz.2 m (by simpa using hm), hz'.2 m (by simpa using hm)]
    | succ k ih =>
      intro m hm
      have hm' : m < -(b : ℤ) + k + 1 := by push_cast at hm; omega
      rcases lt_or_eq_of_le (Int.lt_add_one_iff.1 hm') with h | h
      · exact ih m h
      · subst h
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp [hz.1, hz'.1]
        · have trace_bound_of_entry_bounds : HahnSeries.truncLT (-(b : ℤ) + k) z = HahnSeries.truncLT (-(b : ℤ) + k) z' := by
            ext m
            simp only [HahnSeries.coeff_truncLT]
            split_ifs with hm
            exacts [ih m hm, rfl]
          have e1 := laurent_eval_difference_coeff ha hy hz hF (n := -(b : ℤ) + k) (by omega)
          have e2 := laurent_eval_difference_coeff ha hy hz' hF' (n := -(b : ℤ) + k) (by omega)
          rw [hF.1] at e1
          rw [hF'.1, ← trace_bound_of_entry_bounds] at e2
          exact mul_left_cancel₀ (Nat.cast_ne_zero.2 ha.ne') (e1.symm.trans e2)
  ext n
  exact key ((n + b).toNat + 1) n (by omega)

private theorem laurent_series_eval_condition (hbl : absolute_polynomial_bound) (hrel : polynomial_absolute_value_bound) {g : ℕ} {C C' : FixedPairDecomposition L g} (hC : C.theta_value_entry_nonvanishing)
    (hC' : C'.theta_value_entry_nonvanishing) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) {y z z' : L⸨X⸩} (hy : laurent_series_condition a y)
    (hz : laurent_series_condition b z) (hz' : laurent_series_condition b z') (h_loc_14410 : y ∈ C.ring) (h_arg_13353 : y ∈ C'.ring) (hzC : z ∈ C.ring)
    (h_loc_18852 : z' ∈ C'.ring) (h_loc_19329 : ∀ m : ℤ, m ≤ ((a * b : ℕ) : ℤ) - b → z.coeff m = z'.coeff m) : z = z' := by
  obtain ⟨F, hF⟩ := (hrel L a b y z ha hb hab hy hz).2.2.2 g C inferInstance hC h_loc_14410 hzC
  have h0 : MvPolynomial.aeval ![y, z'] F = 0 :=
    eq_zero_of_nonpos_coeff_zero hbl hC' (aeval_mem_of_integral_coeffs h_arg_13353 h_loc_18852 F) fun n hn =>
      matrix_bound_congr_coeff ha hy hz hz' hF h_loc_19329 hn
  exact matrix_local_bound_unique ha hy hz hz' hF ⟨h0, hF.2⟩

private theorem coeff_eq_zero_below_gap_bound {g : ℕ} {C : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing) {l : ℕ} (hl : l < 2 * g) {n : ℤ}
    (hn : n < -(2 * g : ℤ)) : (C.f l).coeff n = 0 := by
  by_cases hlg : l ∈ C.card_mul_error_le
  · rw [hC.zero l hlg, HahnSeries.coeff_zero]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) := ⟨(-n).toNat, by omega⟩
    have hk : k ∉ C.card_mul_error_le := fun hk => by have := (hC.range k hk).2; omega
    rw [hC.exists_optimal_coeff_minor l hlg k hk]
    split_ifs with h
    · omega
    · rfl

theorem scaled_monomial_bound (hbl : absolute_polynomial_bound) (hrel : polynomial_absolute_value_bound) {g : ℕ} (hg : 0 < g) {C C' : FixedPairDecomposition L g}
    (hC : C.theta_value_entry_nonvanishing) (hC' : C'.theta_value_entry_nonvanishing) (hN : C.RelatedMatrixImages) (hN' : C'.RelatedMatrixImages) (h_loc_11985 : C.card_mul_error_le = C'.card_mul_error_le)
    (height_bound_scaled_monomial : ∀ p ∈ bounded_standard_monomials g, C.c p.1 p.2 = C'.c p.1 p.2) : C = C' := by
  obtain ⟨-, h_monic_17, -, hadj, -⟩ := hbl L g C hC
  obtain ⟨-, h_loc_17476, h_arg_25, h_loc_8137, -⟩ := hbl L g C' hC'
  have mem : ∀ j, C.f j ∈ C.ring := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  have mem' : ∀ j, C'.f j ∈ C'.ring := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  have co_mul_vec_eq_map_of_real_mul_vec : ∀ j < 4 * g + 2, ∀ w : ℤ, -(2 * g : ℤ) ≤ w → w ≤ (4 * (g : ℤ) + 2) ^ 2 →
      (C.f j).coeff (w - j) = (C'.f j).coeff (w - j) := by
    intro j hj w h1 h2
    refine height_bound_scaled_monomial (j, w) ?_
    simp only [bounded_standard_monomials, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
    exact ⟨hj, by exact_mod_cast h1, by exact_mod_cast h2⟩
  have chain : ∀ k ≤ 2 * g + 1, C.f (2 * g + k) = C'.f (2 * g + k) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.add_zero, hN.1, hN'.1]
    | succ k ih =>
      intro hk
      have e := ih (by omega)
      have hb := h_monic_17 (2 * g + (k + 1)) (by omega)
      have hb' := h_loc_17476 (2 * g + (k + 1)) (by omega)
      refine laurent_series_eval_condition hbl hrel hC hC' (a := 2 * g + k) (by omega) (by omega)
        (by rw [show 2 * g + (k + 1) = 2 * g + k + 1 by omega]
            exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _))
        (h_monic_17 _ (by omega)) hb hb' (mem _) (e ▸ mem' _) (mem _) (mem' _) ?_
      intro m hm
      by_cases hmb : m < -((2 * g + (k + 1) : ℕ) : ℤ)
      · rw [hb.2 m hmb, hb'.2 m hmb]
      · have hk' : (k : ℤ) ≤ 2 * g := by exact_mod_cast (show k ≤ 2 * g by omega)
        have h := co_mul_vec_eq_map_of_real_mul_vec (2 * g + (k + 1)) (by omega) (m + ((2 * g + (k + 1) : ℕ) : ℤ)) (by push_cast at hmb ⊢; omega)
          (by push_cast at hm ⊢; nlinarith)
        rwa [add_sub_cancel_right] at h
  have low : ∀ j < 2 * g, C.f j = C'.f j := by
    intro j hj
    by_cases h_le_8357 : j ∈ C.card_mul_error_le
    · rw [hC.zero j h_le_8357, hC'.zero j (h_loc_11985 ▸ h_le_8357)]
    have h0 := fun n (hn : n < -(2 * g : ℤ)) => coeff_eq_zero_below_gap_bound hC hj hn
    have h_loc_23187 := fun n (hn : n < -(2 * g : ℤ)) => coeff_eq_zero_below_gap_bound hC' hj hn
    have hB := h_monic_17 (2 * g + 1) (by omega)
    have hB' := h_loc_17476 (2 * g + 1) (by omega)
    have e1 : C.f (2 * g + 1) = C'.f (2 * g + 1) := chain 1 (by omega)
    have hz : laurent_series_condition (2 * g + 1) (C.f (2 * g + 1) + C.f j) := by
      refine ⟨?_, fun n hn => ?_⟩
      · rw [HahnSeries.coeff_add, hB.1, h0 _ (by push_cast; omega), add_zero]
      · rw [HahnSeries.coeff_add, hB.2 n hn, h0 n (by push_cast at hn; omega), add_zero]
    have hz' : laurent_series_condition (2 * g + 1) (C'.f (2 * g + 1) + C'.f j) := by
      refine ⟨?_, fun n hn => ?_⟩
      · rw [HahnSeries.coeff_add, hB'.1, h_loc_23187 _ (by push_cast; omega), add_zero]
      · rw [HahnSeries.coeff_add, hB'.2 n hn, h_loc_23187 n (by push_cast at hn; omega), add_zero]
    have e := laurent_series_eval_condition hbl hrel hC hC' (a := 2 * g) (by omega) (by omega)
      (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)) (h_monic_17 _ le_rfl) hz hz' (mem _)
      (by rw [← Nat.add_zero (2 * g), chain 0 (by omega)]; exact mem' _) (C.ring.add_mem (mem _) (mem _))
      (C'.ring.add_mem (mem' _) (mem' _)) (by
        intro m hm
        rw [HahnSeries.coeff_add, HahnSeries.coeff_add, e1]
        congr 1
        by_cases par_101 : m < -(2 * g : ℤ)
        · rw [h0 m par_101, h_loc_23187 m par_101]
        · have hj' : (j : ℤ) < 2 * g := by exact_mod_cast hj
          have h := co_mul_vec_eq_map_of_real_mul_vec j (by omega) (m + j) (by omega) (by push_cast at hm ⊢; nlinarith)
          rwa [add_sub_cancel_right] at h)
    rw [e1] at e
    exact add_left_cancel e
  have all : ∀ j ∈ Set.Iic (4 * g + 1), C.f j = C'.f j := by
    intro j hj
    rcases lt_or_ge j (2 * g) with h | h
    · exact low j h
    · obtain ⟨k, rfl⟩ : ∃ k, j = 2 * g + k := ⟨j - 2 * g, by omega⟩
      exact chain k (by simp only [Set.mem_Iic] at hj; omega)
  have h_loc_16034 : C'.ring = C.ring := by rw [hadj, h_loc_8137, Set.image_congr all]
  exact (h_arg_25 C hC h_loc_11985 h_loc_16034.symm)

end w_arith.PolynomialLinearAlgebra_1.Genus_1.DerivationEmbeddingInvariance.PolynomialDegree
