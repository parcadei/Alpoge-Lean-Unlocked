import P.DominatedFunctional_M50448

noncomputable section
namespace w_arith.RelativeForm_1
open NumberField IsDedekindDomain Module

namespace dominated_functional_archimedean_bound

variable {F : Type} [Field F] [NumberField F]

theorem place_factor_eq_count_pow (P : FinitePlace F) {z : F} (hz : z ≠ 0) :
    P z = (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ) ^ (-order P z) := by
  have wed_100 : P.maximalIdeal.valuation F z ≠ 0 := by simpa using hz
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding, HeightOneSpectrum.adicAbv_def,
      order, neg_neg,
    WithZeroMulInt.toNNReal_neg_apply _ wed_100]
  push_cast
  congr 1
  revert wed_100
  generalize (HeightOneSpectrum.valuation F P.maximalIdeal) z = x
  intro wed_100
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp wed_100
  rfl

theorem one_lt_abs_norm_height_one (P : FinitePlace F) : (1 : ℝ) < Ideal.absNorm P.maximalIdeal.asIdeal := by
  exact_mod_cast HeightOneSpectrum.one_lt_absNorm P.maximalIdeal

theorem log_place_eq_order_mul_log_norm (P : FinitePlace F) {z : F} (hz : z ≠ 0) :
    -Real.log (P z) = order P z * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) := by
  rw [place_factor_eq_count_pow P hz, Real.log_zpow]
  push_cast
  ring

theorem one_le_order_of_constant_zero (P : FinitePlace F) {z : F} (hz : z ≠ 0) (h : P z < 1) : 1 ≤ order P z := by
  have h1 := log_place_eq_order_mul_log_norm P hz
  have h2 : Real.log (P z) < 0 := Real.log_neg (FinitePlace.pos_iff.2 hz) h
  have h3 : 0 < Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) := Real.log_pos (one_lt_abs_norm_height_one P)
  have h4 : (0 : ℝ) < order P z := by
    by_contra hc
    push Not at hc
    nlinarith
  have h5 : 0 < order P z := by exact_mod_cast h4
  omega

theorem finite_place_nat_cast_le_one (P : FinitePlace F) (n : ℕ) : P n ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  simpa using FinitePlace.norm_le_one F P.maximalIdeal (n : 𝓞 F)

theorem exists_prime_dvd_of_abs_lt_one (P : FinitePlace F) {m : ℕ} (hm : m ≠ 0) (h : P m < 1) :
    ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ P q < 1 := by
  by_contra H
  push Not at H
  have hm1 : P m = 1 := by
    rw [← Nat.prod_primeFactorsList hm, Nat.cast_list_prod, map_list_prod, List.map_map]
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    exact le_antisymm (finite_place_nat_cast_le_one P q)
      (H q (Nat.prime_of_mem_primeFactorsList hq) (Nat.dvd_of_mem_primeFactorsList hq))
  linarith

theorem prime_le_abs_norm (P : FinitePlace F) {q : ℕ} (hq : q.Prime) (h : P q < 1) :
    (q : ℝ) ≤ Ideal.absNorm P.maximalIdeal.asIdeal := by
  have hmem : (q : 𝓞 F) ∈ P.maximalIdeal.asIdeal :=
    (FinitePlace.norm_lt_one_iff_mem F P.maximalIdeal (q : 𝓞 F)).1
        (by rw [FinitePlace.norm_embedding_eq]; simpa using h)
  have hdvd : Ideal.absNorm P.maximalIdeal.asIdeal ∣ q ^ finrank ℤ (𝓞 F) := by
    have := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 hmem)
    rwa [Ideal.absNorm_span_singleton, show (q : 𝓞 F) = algebraMap ℤ (𝓞 F) (q : ℤ) by simp,
      Algebra.norm_algebraMap, Int.natAbs_pow, Int.natAbs_natCast] at this
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hq).1 hdvd
  have h1 := HeightOneSpectrum.one_lt_absNorm P.maximalIdeal
  rw [hj] at h1 ⊢
  have hj0 : j ≠ 0 := by
    rintro rfl
    simp at h1
  exact_mod_cast Nat.le_self_pow hj0 q

theorem sum_neg_log_places_le (T : Finset (FinitePlace F)) {n : ℕ} (hn : n ≠ 0) :
    ∑ P ∈ T, -Real.log (P n) ≤ finrank ℚ F * Real.log n := by
  classical
  have hn' : (n : F) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hfin := FinitePlace.hasFiniteMulSupport hn'
  have hpos : ∀ P : FinitePlace F, 0 < P n := fun P => FinitePlace.pos_iff.2 hn'
  calc ∑ P ∈ T, -Real.log (P n) ≤ ∑ P ∈ T ∪ hfin.toFinset, -Real.log (P n) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun P _ _ =>
          neg_nonneg.2 (Real.log_nonpos (hpos P).le (finite_place_nat_cast_le_one P n))
    _ = -Real.log (∏ᶠ P : FinitePlace F, P n) := by
        rw [finprod_eq_prod_of_mulSupport_subset _ (s := T ∪ hfin.toFinset)
          (fun P hP => Finset.mem_union_right _ (hfin.mem_toFinset.2 hP)),
          Real.log_prod fun P _ => (hpos P).ne', Finset.sum_neg_distrib]
    _ = finrank ℚ F * Real.log n := by
        rw [FinitePlace.prod_eq_inv_abs_norm hn', show (n : F) =
            algebraMap ℚ F n by simp, Algebra.norm_algebraMap]
        push_cast
        rw [abs_pow, Nat.abs_cast, Real.log_inv, Real.log_pow]
        ring

theorem log_four_mul_pow_le {d : ℕ} (hd : 1 ≤ d) : Real.log (4 * d * 4 ^ d) ≤ 5 * d := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h4 : Real.log 4 ≤ 2 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [this]
    linarith [Real.log_two_lt_d9]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]
  have := Real.log_le_self (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  have h_loc_2751 : (d : ℝ) * Real.log 4 ≤ d * 2 := mul_le_mul_of_nonneg_left h4 (by positivity)
  linarith

theorem finite_place_contribution_le {k : Type} [Field k] [NumberField k] [Algebra k F] {d : ℕ} (x₀ : F)
    {e : FinitePlace F → ℤ}
    (he : finite_place_exponent_condition k e) (P : FinitePlace F) (hP : P (d.factorial : F) ≠ 1) :
    finite_place_contribution d x₀ e P ≤ (d + 1) * -Real.log (P (d.factorial : F)) +
      d * Real.log (4 * d * 4 ^ d) *
        ∑ q ∈ (Finset.range (d + 1)).filter Nat.Prime, -Real.log (P q) / Real.log q := by
  obtain ⟨w, π, ⟨m, -, h_loc_2631⟩, hπ, h_mem_2474⟩ := he P
  have hlt : P (d.factorial : F) < 1 := lt_of_le_of_ne (finite_place_nat_cast_le_one P _) hP
  obtain ⟨q, hq, h_loc_3709, h_loc_3991⟩ := exists_prime_dvd_of_abs_lt_one P (Nat.factorial_ne_zero d) hlt
  have h_le_3395 : q ≤ d := hq.dvd_factorial.1 h_loc_3709
  have tan_101 : (q : F) ≠ 0 := Nat.cast_ne_zero.2 hq.ne_zero
  have uniformizer_ne_zero_1 : π ≠ 0 := by
    rintro rfl
    simp [order] at hπ
  have h_le_1960 : 0 < Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := Real.log_pos (one_lt_abs_norm_height_one w)
  have h_loc_16092 : (e P : ℝ) * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) =
      m * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
    have h1 := log_place_eq_order_mul_log_norm P ((map_ne_zero (algebraMap k F)).2 uniformizer_ne_zero_1)
    have h2 := log_place_eq_order_mul_log_norm w uniformizer_ne_zero_1
    rw [h_mem_2474] at h1
    rw [hπ] at h2
    push_cast at h2
    rw [← h1, h_loc_2631, Real.log_pow, show Real.log (w π) =
        -Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) by linarith]
    ring
  have hqw : P (q : F) = w q ^ m := by simpa using h_loc_2631 q
  have hwq : w q < 1 := by
    by_contra hc
    push Not at hc
    have := one_le_pow₀ (n := m) hc
    linarith
  have h_loc_12810 := one_le_order_of_constant_zero w (Nat.cast_ne_zero.2 hq.ne_zero) hwq
  have h_loc_25033 : (m : ℝ) * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ -Real.log (P q) := by
    rw [hqw, Real.log_pow, neg_mul_eq_mul_neg, log_place_eq_order_mul_log_norm w (Nat.cast_ne_zero.2 hq.ne_zero)]
    have : (1 : ℝ) ≤ order w q := by exact_mod_cast h_loc_12810
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left h_le_1960.le this) (Nat.cast_nonneg m)
  have h_le_2669 : -Real.log (P q) ≤ -Real.log (P (d.factorial : F)) := by
    obtain ⟨r, hr⟩ := h_loc_3709
    have hr0 : (r : F) ≠ 0 := by
      rintro h0
      have : r = 0 := by exact_mod_cast h0
      subst this
      simp at hr
      exact Nat.factorial_ne_zero d hr
    have hfac : P (d.factorial : F) = P q * P r := by rw [hr]; push_cast; exact map_mul P _ _
    have hle : P (d.factorial : F) ≤ P q := by
      rw [hfac]
      exact mul_le_of_le_one_right (apply_nonneg P _) (finite_place_nat_cast_le_one P r)
    have hpos : 0 < P (d.factorial : F) :=
        FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero d))
    linarith [Real.log_le_log hpos hle]
  have h_loc_3603 : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have bounded_field_representation_one : 1 ≤ -Real.log (P q) / Real.log q := by
    rw [le_div_iff₀ h_loc_3603, one_mul, log_place_eq_order_mul_log_norm P tan_101]
    have h1 : (1 : ℝ) ≤ order P q := by exact_mod_cast one_le_order_of_constant_zero P tan_101 h_loc_3991
    have h2 : Real.log q ≤ Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) :=
      Real.log_le_log (by exact_mod_cast hq.pos) (prime_le_abs_norm P hq h_loc_3991)
    have h3 : 0 ≤ Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) :=
        (Real.log_pos (one_lt_abs_norm_height_one P)).le
    nlinarith
  have hsum : 1 ≤ ∑ q ∈ (Finset.range (d + 1)).filter Nat.Prime, -Real.log (P q) / Real.log q := by
    refine bounded_field_representation_one.trans (Finset.single_le_sum (f := fun q : ℕ => -Real.log (P q) / Real.log q)
        (fun q' _ => ?_)
      (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le h_le_3395), hq⟩))
    refine div_nonneg (neg_nonneg.2 ?_) (Real.log_natCast_nonneg q')
    rcases eq_or_ne q' 0 with rfl | hq'
    · simp
    · exact Real.log_nonpos (apply_nonneg P _) (finite_place_nat_cast_le_one P q')
  have hc : 0 ≤ (d : ℝ) * Real.log (4 * d * 4 ^ d) := by
    have exists_normalized_moment_derivative : (1 : ℝ) ≤ d := by exact_mod_cast (hq.two_le.trans h_le_3395).trans' (by norm_num)
    have : (1 : ℝ) ≤ 4 * d * 4 ^ d := by
      have : (1 : ℝ) ≤ 4 ^ d := one_le_pow₀ (by norm_num)
      nlinarith
    exact mul_nonneg (by positivity) (Real.log_nonneg this)
  have h_mem_621 := le_mul_of_one_le_right hc hsum
  simp only [finite_place_contribution, hP, ↓reduceIte]
  nlinarith

end dominated_functional_archimedean_bound

open dominated_functional_archimedean_bound in
theorem factorial_bad_places_sum_le : dominated_functional_archimedean_bound := by
  intro k F _ _ _ _ _ d x₀ e s he
  set Q := (Finset.range (d + 1)).filter Nat.Prime
  set c : ℝ := d * Real.log (4 * d * 4 ^ d)
  set r : ℝ := (finrank ℚ F : ℝ)
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hc : 0 ≤ c ∧ c ≤ 5 * d ^ 2 := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [c]
    · have h := log_four_mul_pow_le hd
      have h1 : (1 : ℝ) ≤ 4 * d * 4 ^ d := by
        have : (1 : ℝ) ≤ d := by exact_mod_cast hd
        have : (1 : ℝ) ≤ 4 ^ d := one_le_pow₀ (by norm_num)
        nlinarith
      refine ⟨mul_nonneg (by positivity) (Real.log_nonneg h1), ?_⟩
      have := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
      nlinarith
  have hL : Real.log (d.factorial : ℕ) ≤ (d : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · have h1 : Real.log (d.factorial : ℕ) ≤ Real.log ((d : ℝ) ^ d) :=
        Real.log_le_log (by exact_mod_cast Nat.factorial_pos d)
            (by exact_mod_cast Nat.factorial_le_pow d)
      rw [Real.log_pow] at h1
      have h2 := Real.log_le_self (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
      have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
      nlinarith
  have hQ : (Q.card : ℝ) ≤ d + 1 := by
    have := (Finset.card_filter_le (Finset.range (d + 1)) Nat.Prime).trans
        (Finset.card_range (d + 1)).le
    exact_mod_cast this
  calc ∑ P ∈ s.filter (fun P => P (d.factorial : F) ≠ 1), finite_place_contribution d x₀ e P
      ≤ ∑ P ∈ s.filter (fun P => P (d.factorial : F) ≠ 1),
          ((d + 1) * -Real.log (P (d.factorial : F)) + c * ∑ q ∈ Q, -Real.log (P q) / Real.log q) :=
        Finset.sum_le_sum fun P hP => finite_place_contribution_le x₀ he P (Finset.mem_filter.1 hP).2
    _ = (d + 1) * ∑ P ∈ s.filter (fun P => P (d.factorial : F) ≠ 1),
        -Real.log (P (d.factorial : F)) +
          c * ∑ q ∈ Q, (∑ P ∈ s.filter (fun P => P (d.factorial : F) ≠ 1), -Real.log (P q)) /
              Real.log q := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
        simp_rw [Finset.sum_div]
    _ ≤ (d + 1) * (r * Real.log (d.factorial : ℕ)) + c * ∑ q ∈ Q, r * Real.log q / Real.log q := by
        gcongr with q hq
        all_goals first
          | exact sum_neg_log_places_le _ (Nat.factorial_ne_zero d)
          | exact hc.1
          | exact Real.log_natCast_nonneg _
          | exact sum_neg_log_places_le _ (Finset.mem_filter.1 hq).2.ne_zero
    _ = (d + 1) * (r * Real.log (d.factorial : ℕ)) + c * (Q.card * r) := by
        congr 2
        rw [Finset.sum_congr rfl fun q hq => mul_div_cancel_right₀ r
          (Real.log_pos (by exact_mod_cast (Finset.mem_filter.1 hq).2.one_lt)).ne',
              Finset.sum_const, nsmul_eq_mul]
    _ ≤ r * (10 * (d + 1) ^ 3) := by
        have h1 : (d + 1) * (r * Real.log (d.factorial : ℕ)) ≤ (d + 1) * (r * d ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL hr) (by positivity)
        have h2 : c * (Q.card * r) ≤ 5 * d ^ 2 * ((d + 1) * r) :=
          mul_le_mul hc.2 (mul_le_mul_of_nonneg_right hQ hr) (by positivity) (by positivity)
        have h3 : (6 : ℝ) * d ^ 2 * (d + 1) ≤ 10 * (d + 1) ^ 3 := by
          have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
          nlinarith
        have h4 := mul_le_mul_of_nonneg_left h3 hr
        nlinarith

end w_arith.RelativeForm_1
