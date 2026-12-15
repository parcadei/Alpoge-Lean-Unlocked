import P.CoreHypotheses_M83913

noncomputable section

open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization

open w_arith.PolynomialLinearAlgebra_1.Genus_1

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

private def bounded_laurent_subring (S : Subring R) : Subring R⸨X⸩ where
  carrier := {u | BoundedFiltration (S : Set R) u}
  mul_mem' {u v} hu wed_100 n := by
    rw [HahnSeries.coeff_mul]
    exact S.sum_mem fun weighted_polynomial_degree _ => S.mul_mem (hu _) (wed_100 _)
  one_mem' n := by
    rw [HahnSeries.coeff_one]
    split_ifs
    exacts [S.one_mem, S.zero_mem]
  add_mem' {u v} hu wed_100 n := by
    rw [HahnSeries.coeff_add]
    exact S.add_mem (hu n) (wed_100 n)
  zero_mem' n := S.zero_mem
  neg_mem' {u} hu n := by
    rw [HahnSeries.coeff_neg]
    exact S.neg_mem (hu n)

private theorem bounded_filtration_aeval {S : Subring R} {F : MvPolynomial (Fin 2) R} (hF : ∀ m, F.coeff m ∈ S)
    {y t : R⸨X⸩} (hy : BoundedFiltration (S : Set R) y) (ht : BoundedFiltration (S : Set R) t) :
    BoundedFiltration (S : Set R) (MvPolynomial.aeval ![y, t] F) := by
  change MvPolynomial.aeval ![y, t] F ∈ bounded_laurent_subring S
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Subring.sum_mem _ fun d _ => Subring.mul_mem _ ?_ (Subring.prod_mem _ fun i _ => Subring.pow_mem _ ?_ _)
  · intro n
    rw [algebra_map_eq_single_zero_3, HahnSeries.coeff_single]
    split_ifs
    exacts [hF d, S.zero_mem]
  · fin_cases i
    exacts [hy, ht]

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

private theorem bounded_filtration_coeff_estimate {S : Subring R} {a b : ℕ} {y z : R⸨X⸩} {F : MvPolynomial (Fin 2) R}
    (ha : 0 < a) (hy : laurent_series_condition a y) (hz : laurent_series_condition b z) (hF : matrix_local_bound a b y z F) (h_mem_2241 : ∀ m, F.coeff m ∈ S)
    (hyS : BoundedFiltration (S : Set R) y) {n : ℤ} (hn : -(b : ℤ) < n) (h_mem_158 : ∀ m < n, z.coeff m ∈ S) :
    (a : R) * z.coeff n ∈ S := by
  classical
  set t : R⸨X⸩ := HahnSeries.truncLT n z with ht
  have htS : BoundedFiltration (S : Set R) t := by
    intro m
    rw [ht, HahnSeries.coeff_truncLT]
    split_ifs with h
    exacts [h_mem_158 m h, S.zero_mem]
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
  let G : ℕ → R⸨X⸩ := fun k => ∑ i ∈ Finset.range k, z ^ i * t ^ (k - 1 - i)
  have hG := geometric_sum_leading_coeff hz.2 htv hz.1 mem_base_of_mem_dvr_localizations
  have hdiff : MvPolynomial.aeval ![y, z] F - MvPolynomial.aeval ![y, t] F =
      ∑ d ∈ F.support, algebraMap R R⸨X⸩ (F.coeff d) * (y ^ d 0 * G (d 1) * (z - t)) := by
    simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [mul_assoc (y ^ d 0), geom_sum₂_mul]
    ring
  set N : ℤ := n - ((a : ℤ) - 1) * b with hN
  have hcoeff : (MvPolynomial.aeval ![y, z] F - MvPolynomial.aeval ![y, t] F).coeff N = a * z.coeff n := by
    obtain ⟨hFa, hei_109⟩ := weighted_relation_leading_terms ha hF
    rw [hdiff, HahnSeries.coeff_sum]
    simp only [algebra_map_eq_single_zero_3, HahnSeries.coeff_single_zero_mul]
    rw [Finset.sum_eq_single (Finsupp.single 1 a)]
    · have h := leading_coeff_mul_1 (hG a).1 exi_115
      have e : N = ((a : ℤ) - 1) * (-(b : ℤ)) + n := by rw [hN]; ring
      have h0 : (Finsupp.single 1 a : Fin 2 →₀ ℕ) 0 = 0 := by simp
      rw [hFa, one_mul, h0, pow_zero, one_mul, Finsupp.single_eq_same, e]
      exact h.2.trans (by rw [(hG a).2, smo_100])
    · intro d hd hda
      by_cases exists_normalized_moment_derivative : d 1 = 0
      · simp [G, exists_normalized_moment_derivative]
      · have hw := hei_109 d hd exists_normalized_moment_derivative hda
        have h := leading_coeff_mul_1
          (leading_coeff_mul_1 (pow_initial_coeff hyv (d 0)).1 (hG (d 1)).1).1 exi_115
        have hlt : N < (d 0 : ℤ) * -(a : ℤ) + ((d 1 : ℤ) - 1) * -(b : ℤ) + n := by
          have hw' : ((d 0 : ℤ) * a + (d 1 : ℤ) * b) < (a : ℤ) * b := by exact_mod_cast hw
          rw [hN]
          nlinarith
        rw [h.1 N hlt, mul_zero]
    · intro hnot
      rw [MvPolynomial.notMem_support_iff.1 hnot, zero_mul]
  have h0 : (MvPolynomial.aeval ![y, z] F).coeff N = 0 := by rw [hF.1]; rfl
  rw [← hcoeff, HahnSeries.coeff_sub, h0, zero_sub]
  exact S.neg_mem (bounded_filtration_aeval h_mem_2241 hyS htS N)

theorem pair_condition : Pair := by
  intro R _ S a b y z F ha haS hy hz hF h_mem_2241 hyS
  obtain ⟨u, hu⟩ := haS.exists_left_inv
  have hu' : (u : R) * a = 1 := by simpa using congrArg Subtype.val hu
  have key : ∀ k : ℕ, ∀ m < -(b : ℤ) + k, z.coeff m ∈ S := by
    intro k
    induction k with
    | zero =>
      intro m hm
      rw [hz.2 m (by simpa using hm)]
      exact S.zero_mem
    | succ k ih =>
      intro m hm
      have hm' : m < -(b : ℤ) + k + 1 := by push_cast at hm; omega
      rcases lt_or_eq_of_le (Int.lt_add_one_iff.1 hm') with h | h
      · exact ih m h
      · subst h
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp [hz.1]
        · have hmem := bounded_filtration_coeff_estimate ha hy hz hF h_mem_2241 hyS (by omega) ih
          have e : z.coeff (-(b : ℤ) + k) = (u : R) * ((a : R) * z.coeff (-(b : ℤ) + k)) := by
            rw [← mul_assoc, hu', one_mul]
          rw [e]
          exact S.mul_mem u.2 hmem
  intro n
  exact key ((n + b).toNat + 1) n (by omega)

end w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization
