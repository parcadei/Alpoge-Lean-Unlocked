module
public import P.SizeRoot_M66928
public import P.IntegralCurveLogEstimate_M36988
public import P.WeierstrassBoundOfNaturalInequality_M33618
public import P.AnalyticWeierstrassConditionHolds_M10162
public import P.WeierstrassAnalyticity_M29441
public import P.SharpSzpiro_M19604

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private lemma central_binom_le_pow_card_prime_factors {n M : ℕ} (hn : 0 < n)
    (h : ∀ p : ℕ, p.Prime → p ≤ 2 * n → p ∣ M) (hM : M ≠ 0) :
    n.centralBinom ≤ (2 * n) ^ M.primeFactors.card := by
  set C := n.centralBinom with hC
  have analytic_geometry : C ≠ 0 := (Nat.centralBinom_pos n).ne'
  have hsub : C.primeFactors ⊆ M.primeFactors := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have h_lt_457 := Nat.dvd_of_mem_primeFactors hp
    have hfac : C ∣ (2 * n).factorial := by
      rw [hC, Nat.centralBinom_eq_two_mul_choose,
        ← Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega), mul_assoc]
      exact Dvd.intro _ rfl
    have hle : p ≤ 2 * n := (hpp.dvd_factorial).1 (h_lt_457.trans hfac)
    exact Nat.mem_primeFactors.2 ⟨hpp, h p hpp hle, hM⟩
  have height_bound_prod : C = ∏ p ∈ C.primeFactors, p ^ C.factorization p :=
    (Nat.prod_factorization_pow_eq_self analytic_geometry).symm
  have hbound : ∀ p ∈ C.primeFactors, p ^ C.factorization p ≤ 2 * n := by
    intro p _
    rw [hC, Nat.centralBinom_eq_two_mul_choose]
    exact Nat.pow_factorization_choose_le (by omega)
  calc C = ∏ p ∈ C.primeFactors, p ^ C.factorization p := height_bound_prod
    _ ≤ (2 * n) ^ C.primeFactors.card := Finset.prod_le_pow_card _ _ _ hbound
    _ ≤ (2 * n) ^ M.primeFactors.card :=
        Nat.pow_le_pow_right (by omega) (Finset.card_le_card hsub)

private lemma exists_prime_not_dvd_le_factor_count_bound (M : ℕ) (hM : M ≠ 0) :
    ∃ l : ℕ, l.Prime ∧ ¬ l ∣ M ∧ l ≤ 32 * (M.primeFactors.card + 1) ^ 2 := by
  set k := M.primeFactors.card with hk
  by_contra hcon
  push Not at hcon
  set n := 16 * (k + 1) ^ 2 with hn
  have form_nonneg_of_mem : 0 < n := by positivity
  have szp_100 : ∀ p : ℕ, p.Prime → p ≤ 2 * n → p ∣ M := by
    intro p hp hle
    by_contra hnd
    exact absurd (hcon p hp hnd) (by omega)
  have h1 := Nat.four_pow_le_two_mul_self_mul_centralBinom n form_nonneg_of_mem
  have h2 := central_binom_le_pow_card_prime_factors form_nonneg_of_mem szp_100 hM
  have h3 : 4 ^ n ≤ (2 * n) ^ (k + 1) := by
    calc 4 ^ n ≤ 2 * n * n.centralBinom := h1
      _ ≤ 2 * n * (2 * n) ^ k := Nat.mul_le_mul_left _ h2
      _ = (2 * n) ^ (k + 1) := by ring
  have valuation_condition_of_analytic_hypotheses : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
  have h2n : 2 * n ≤ 2 ^ (2 * k + 5) := by
    have : (k + 1) ^ 2 ≤ (2 ^ k) ^ 2 := Nat.pow_le_pow_left valuation_condition_of_analytic_hypotheses 2
    calc 2 * n = 32 * (k + 1) ^ 2 := by rw [hn]; ring
      _ ≤ 32 * (2 ^ k) ^ 2 := Nat.mul_le_mul_left _ this
      _ = 2 ^ (2 * k + 5) := by ring
  have h4 : (2 * n) ^ (k + 1) ≤ 2 ^ ((2 * k + 5) * (k + 1)) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left h2n _
  have h5 : 2 ^ ((2 * k + 5) * (k + 1)) < 4 ^ n := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    apply Nat.pow_lt_pow_right (by norm_num)
    rw [hn]
    nlinarith
  omega

private lemma card_prime_factors_le_twice_log {M : ℕ} (hM : 1 ≤ M) :
    (M.primeFactors.card : ℝ) ≤ 2 * log M := by
  have ten_101 : 2 ^ M.primeFactors.card ≤ M := by
    calc 2 ^ M.primeFactors.card ≤ ∏ p ∈ M.primeFactors, p :=
          Finset.pow_card_le_prod _ _ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ M := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd M)
  have hR : (2 : ℝ) ^ M.primeFactors.card ≤ M := by exact_mod_cast ten_101
  have exh_100 := Real.log_le_log (by positivity) hR
  rw [Real.log_pow] at exh_100
  have exc_100 : (1 / 2 : ℝ) < log 2 := by have := Real.log_two_gt_d9; linarith
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ M.primeFactors.card := Nat.cast_nonneg _
  nlinarith

private lemma exists_prime_not_dvd_le_log_bound {M : ℕ} (hM : 1 ≤ M) :
    ∃ l : ℕ, l.Prime ∧ ¬ l ∣ M ∧ (l : ℝ) ≤ 128 * (1 + log M) ^ 2 := by
  obtain ⟨l, hl, h_le_912, hle⟩ := exists_prime_not_dvd_le_factor_count_bound M (by omega)
  refine ⟨l, hl, h_le_912, ?_⟩
  have hk := card_prime_factors_le_twice_log hM
  have exh_100 : 0 ≤ log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  have h_loc_46 : (l : ℝ) ≤ 32 * ((M.primeFactors.card : ℝ) + 1) ^ 2 := by exact_mod_cast hle
  have val_151 : (M.primeFactors.card : ℝ) + 1 ≤ 2 * (1 + log M) := by linarith
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ (M.primeFactors.card : ℝ) + 1 := by positivity
  nlinarith [pow_le_pow_left₀ matrix_comparison_of_local_data val_151 2]

private lemma hasse_card_bounds {l : ℕ} (hl : 2 ≤ l) {a : ℤ} (h : a ^ 2 ≤ 4 * l) :
    0 < (l : ℤ) + 1 - a ∧ (l : ℤ) + 1 - a ≤ 3 * l := by
  have hl' : (2 : ℤ) ≤ l := by exact_mod_cast hl
  constructor
  · by_contra hc
    nlinarith
  · by_contra hc
    nlinarith

private lemma prime_dvd_conductor_of_dvd_discriminant {W : WeierstrassCurve ℤ} {l : ℕ} (hl : l.Prime)
    (hΔ : W.Δ ≠ 0) (h : (l : ℤ) ∣ W.Δ) : l ∣ weierstrass_conductor_1 W := by
  have hmem : l ∈ W.Δ.natAbs.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hl, Int.natCast_dvd.mp h, Int.natAbs_ne_zero.mpr hΔ⟩
  unfold weierstrass_conductor_1 integer_pair_size
  refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hmem)
  split_ifs
  · exact dvd_pow_self l two_ne_zero
  · exact dvd_rfl

private lemma card_divisors_le_twice_sqrt (n : ℕ) :
    (n.divisors.card : ℝ) ≤ 2 * √(n : ℝ) := by
  have hsub : n.divisors ⊆ Finset.Icc 1 n.sqrt ∪ (Finset.Icc 1 n.sqrt).image (n / ·) := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    obtain ⟨⟨e, he⟩, hn⟩ := hd
    have has_matrix_derivative_at_ratio : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; exact hn (by simpa using he))
    have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; exact hn (by simpa using he))
    rcases Nat.le_sqrt_of_eq_mul he with h | h
    · exact Finset.mem_union_left _ (Finset.mem_Icc.2 ⟨has_matrix_derivative_at_ratio, h⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨e, Finset.mem_Icc.2 ⟨he0, h⟩, ?_⟩)
      rw [he, Nat.mul_div_cancel _ he0]
  have hcard : n.divisors.card ≤ 2 * n.sqrt := by
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_image_le (s := Finset.Icc 1 n.sqrt) (f := (n / ·))
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at h1 h2
    omega
  calc (n.divisors.card : ℝ) ≤ ((2 * n.sqrt : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ 2 * √(n : ℝ) := by
      push_cast
      exact mul_le_mul_of_nonneg_left Real.nat_sqrt_le_real_sqrt (by norm_num)

private lemma norm_l_series_term_le (a : ℕ → ℤ) (ha : admissible_coefficients a) {s : ℂ}
    (hs : 4 ≤ s.re) (n : ℕ) :
    ‖LSeries.term (fun n => (a n : ℂ)) s n‖ ≤ 2 / ((n : ℝ) ^ 3) := by
  rw [LSeries.norm_term_eq]
  split_ifs with hn
  · subst hn; simp
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
    have form_nonneg_of_mem : (0 : ℝ) < n := by linarith
    have h1 : ‖(a n : ℂ)‖ ≤ 2 * n := by
      rw [Complex.norm_intCast]
      calc |(a n : ℝ)| ≤ n.divisors.card * √(n : ℝ) := ha n
        _ ≤ 2 * √(n : ℝ) * √(n : ℝ) := by
          gcongr; exact card_divisors_le_twice_sqrt   n
        _ = 2 * n := by rw [mul_assoc, Real.mul_self_sqrt form_nonneg_of_mem.le]
    have h2 : (n : ℝ) ^ (4 : ℝ) ≤ (n : ℝ) ^ s.re := Real.rpow_le_rpow_of_exponent_le hn1 hs
    have h3 : (n : ℝ) ^ (4 : ℝ) = (n : ℝ) ^ (4 : ℕ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc ‖(a n : ℂ)‖ * (n : ℝ) ^ 3 ≤ 2 * n * n ^ 3 := by gcongr
      _ = 2 * (n : ℝ) ^ (4 : ℝ) := by rw [h3]; ring
      _ ≤ 2 * (n : ℝ) ^ s.re := by gcongr

private lemma tsum_shifted_inverse_cube_le : ∑' n : ℕ, 2 / (((n : ℝ) + 2) ^ 3) ≤ 1 / 2 := by
  have key : ∀ N : ℕ, ∑ i ∈ Finset.range N, 2 / (((i : ℝ) + 2) ^ 3) ≤
      1 / 2 - 1 / (((N : ℝ) + 1) * ((N : ℝ) + 2)) := by
    intro N
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hx : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have he : 1 / (((N : ℝ) + 1) * ((N : ℝ) + 2)) - 1 / (((N : ℝ) + 2) * ((N : ℝ) + 3)) =
          2 / (((N : ℝ) + 1) * ((N : ℝ) + 2) * ((N : ℝ) + 3)) := by
        field_simp; ring
      have hb : 2 / (((N : ℝ) + 2) ^ 3) ≤ 2 / (((N : ℝ) + 1) * ((N : ℝ) + 2) * ((N : ℝ) + 3)) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        nlinarith
      have hc : 1 / ((((N + 1 : ℕ) : ℝ) + 1) * (((N + 1 : ℕ) : ℝ) + 2)) =
          1 / (((N : ℝ) + 2) * ((N : ℝ) + 3)) := by
        push_cast; ring_nf
      rw [hc]
      linarith
  exact Real.tsum_le_of_sum_range_le (fun n => by positivity)
    fun N => (key N).trans (sub_le_self _ (by positivity))

private lemma norm_series_sub_one_le (a : ℕ → ℤ) (G : ℂ → ℂ) (h1 : a 1 = 1) (ha : admissible_coefficients a)
    (hG : l_series_condition_1 a G) (s : ℂ) (hs : 4 ≤ s.re) : ‖G s - 1‖ ≤ 1 / 2 := by
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℂ, T = LSeries.term (fun n => (a n : ℂ)) s := ⟨_, rfl⟩
  have hb : ∀ n : ℕ, ‖T (n + 2)‖ ≤ 2 / (((n : ℝ) + 2) ^ 3) := fun n => by
    have := norm_l_series_term_le a ha hs (n + 2)
    rw [hT]; push_cast at this; exact this
  have hsum : Summable fun n : ℕ => 2 / (((n : ℝ) + 2) ^ 3) := by
    have h := (summable_nat_add_iff 2).2 ((Real.summable_one_div_nat_pow (p := 3)).2 (by norm_num))
    refine (h.mul_left 2).congr fun n => ?_
    push_cast; ring
  have h_loc_23778 : Summable fun n => ‖T (n + 2)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hsum
  have hT' : Summable T := (summable_nat_add_iff 2).1 (Summable.of_norm h_loc_23778)
  have h_le_3485 : G s = 1 + ∑' n, T (n + 2) := by
    rw [hG.2 s (by linarith), LSeries, ← hT, ← hT'.sum_add_tsum_nat_add 2]
    simp [Finset.sum_range_succ, hT, h1]
  rw [h_le_3485, add_sub_cancel_left]
  calc ‖∑' n, T (n + 2)‖ ≤ ∑' n, ‖T (n + 2)‖ := norm_tsum_le_tsum_norm h_loc_23778
    _ ≤ ∑' n : ℕ, 2 / (((n : ℝ) + 2) ^ 3) := h_loc_23778.tsum_le_tsum hb hsum
    _ ≤ 1 / 2 := tsum_shifted_inverse_cube_le

private lemma admissible_l_series_estimate (h_arg_10951 : cusp_form_derivative_bound_at_one) (h_arg_11423 : szpiro_condition_1)
    (h_le_5674 : entire_derivative_bound_at_one) {M : ℕ} (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ) (B : ℝ)
    (hM : 1 ≤ M) (hf : has_fourier_coefficients f a) (h1 : a 1 = 1) (ha : admissible_coefficients a)
    (hG : l_series_condition_1 a G) (hB : cusp_form_approximation f G 0 B) : ‖G 1‖ ≤ B := by
  have first_period_eq : (0 : ℝ) < M := by exact_mod_cast hM
  rcases hB with ⟨hF, rfl⟩ | ⟨hz, n, rfl⟩
  · have := h_arg_10951 0 M f a G hM hf ha hG hF
    rwa [iteratedDeriv_zero] at this
  · have := h_le_5674 0 n G (log M) (Real.log_nonneg (by exact_mod_cast hM)) hG.1 hz
      (norm_series_sub_one_le a G h1 ha hG) (fun s h0 h12 => h_arg_11423 M f a G hM hf ha hG s h0 h12)
    rwa [iteratedDeriv_zero, ← mul_one_div, ← Real.rpow_def_of_pos first_period_eq] at this

private lemma complex_curve_height_pos_of_discr_ne_zero_1 {W : WeierstrassCurve ℤ} (hΔ : W.Δ ≠ 0) :
    0 < complex_curve_height (W.map (Int.castRingHom ℂ)) := by
  unfold complex_curve_height
  by_contra hle
  push Not at hle
  have h4 : ‖(W.map (Int.castRingHom ℂ)).c₄‖ ^ 3 ≤ 0 := (le_max_left _ _).trans hle
  have abv_100 : ‖(W.map (Int.castRingHom ℂ)).c₆‖ ^ 2 ≤ 0 := (le_max_right _ _).trans hle
  have h_loc_2751 : (W.map (Int.castRingHom ℂ)).c₄ = 0 := by
    have := pow_eq_zero_iff (n := 3) (by norm_num) |>.1
      (le_antisymm h4 (by positivity))
    exact norm_eq_zero.1 this
  have h_ne_zero_575 : (W.map (Int.castRingHom ℂ)).c₆ = 0 := by
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1
      (le_antisymm abv_100 (by positivity))
    exact norm_eq_zero.1 this
  have hrel := (W.map (Int.castRingHom ℂ)).c_relation
  rw [h_loc_2751, h_ne_zero_575, WeierstrassCurve.map_Δ] at hrel
  apply hΔ
  simp only [eq_intCast] at hrel
  norm_num at hrel
  exact_mod_cast hrel

theorem szpiro_variant_of_l_series_estimates (h_arg_10951 : cusp_form_derivative_bound_at_one) (h_arg_11423 : szpiro_condition_1) (h_le_5674 : entire_derivative_bound_at_one) :
    period_ratio_numerator_bound := by
  intro ε K hε hε' hK h_loc_4785 W L M f G B hW hG hB Ω h_mem_2487 s hs continuous_matrix_eq
  obtain ⟨hΔ, stable_subspace_of_commuting_span, hL, hM, hf⟩ := hW
  set a : ℕ → ℤ := ⇑(W.baseChange ℚ).LFunction with ha
  have hE : weierstrass_coefficient_condition_1 W a := weierstrass_analyticity W hΔ stable_subspace_of_commuting_span
  have hR : admissible_coefficients a := analytic_weierstrass_condition_holds W a hE
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h_le_2254 : 0 ≤ log (M : ℝ) := Real.log_nonneg hM1
  obtain ⟨c, hc1, h_loc_19548, h_loc_21733⟩ := integral_curve_log_estimate W L M f a hΔ hL hM hE hf
  obtain ⟨l, mul_map_div_of_fixed, h_le_912, h_loc_11375⟩ := exists_prime_not_dvd_le_log_bound hM
  have hNM : weierstrass_conductor_1 W ∣ M := weierstrass_analytic_criterion_1 W M f a hΔ hE hf
  have h_loc_24547 : ¬ (l : ℤ) ∣ W.Δ := fun h => h_le_912 (dvd_trans (prime_dvd_conductor_of_dvd_discriminant mul_map_div_of_fixed hΔ h) hNM)
  obtain ⟨γ, hγ, h_loc_11626⟩ := curve_prime_property W M l f a G hM hE hf hG mul_map_div_of_fixed h_le_912 h_loc_24547
  obtain ⟨h_lt_269, h_le_5982⟩ := hasse_card_bounds mul_map_div_of_fixed.two_le ((weierstrass_analytic_condition_holds W l mul_map_div_of_fixed).1 h_loc_24547)
  set t : ℤ := (l : ℤ) + 1 - frobenius_trace W l with ht
  have hmem := h_loc_21733 γ hγ I
  rw [← h_loc_11626] at hmem
  have h_loc_17422 : (((c : ℝ) * t * s * Ω : ℝ) : ℂ) ∈ L.lattice := by
    convert hmem using 1
    rw [hs]
    push_cast
    ring
  obtain ⟨k, hk⟩ := (h_mem_2487 _).mp h_loc_17422
  have h_ne_zero_348 : Ω ≠ 0 := by
    rintro rfl
    apply continuous_matrix_eq
    rw [hs]
    simp
  have h_loc_23798 : (c : ℝ) * t * s = k := mul_right_cancel₀ h_ne_zero_348 (by rw [hk])
  set m : ℕ := c * t.toNat with hm
  have hmt : (m : ℤ) = c * t := by
    rw [hm]
    push_cast
    rw [Int.toNat_of_nonneg h_lt_269.le]
  have h_loc_23855 : (m : ℝ) = c * t := by exact_mod_cast hmt
  have hm0 : 0 < m := by
    rw [hm]
    exact Nat.mul_pos (by omega) (by omega)
  have h_le_6249 : (m : ℚ) * s = k := by
    have : ((m : ℚ) : ℝ) * (s : ℝ) = ((k : ℚ) : ℝ) := by
      push_cast
      rw [h_loc_23855]
      exact h_loc_23798
    exact_mod_cast this
  have hnum : (m : ℤ) * s.num = k * s.den := by
    have h1 : (m : ℚ) * s.num = k * s.den := by
      rw [← Rat.mul_den_eq_num, ← mul_assoc, h_le_6249]
    exact_mod_cast h1
  have hden : (s.den : ℤ) ∣ m := by
    have hcop : IsCoprime (s.den : ℤ) s.num := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
      exact s.reduced
    exact hcop.dvd_of_dvd_mul_right ⟨k, by rw [hnum, mul_comm]⟩
  have h_loc_7911 : (s.den : ℝ) ≤ m := by
    have := Int.le_of_dvd (by exact_mod_cast hm0) hden
    exact_mod_cast this
  have h_loc_4039 : |(s.num : ℝ)| = |(s : ℝ)| * s.den := by
    have : ((s.num : ℚ) : ℝ) = (s : ℝ) * (s.den : ℝ) := by
      rw [← Rat.mul_den_eq_num]
      push_cast
      ring
    rw [show ((s.num : ℤ) : ℝ) = ((s.num : ℚ) : ℝ) by push_cast; rfl, this, abs_mul,
      Nat.abs_cast]
  have h_le_7775 : ‖G 1‖ = |(s : ℝ)| * |Ω| := by
    rw [hs, norm_mul, ← Complex.ofReal_ratCast, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
  have h_le_2615 : ‖G 1‖ ≤ B :=
    admissible_l_series_estimate h_arg_10951 h_arg_11423 h_le_5674 f a G B hM hf hE.2.1 hR hG hB
  set S := complex_curve_height (W.map (Int.castRingHom ℂ)) with h_loc_17124
  have hS0 : 0 < S := complex_curve_height_pos_of_discr_ne_zero_1 hΔ
  have h_loc_24452 : S ^ (-(1 / 12 : ℝ)) ≤ |Ω| := by
    have h_loc_3002 : (Ω : ℂ) ∈ L.lattice := (h_mem_2487 Ω).mpr ⟨1, by simp⟩
    have := sharp_szpiro_1 _ L hL (Ω : ℂ) h_loc_3002 (Complex.ofReal_ne_zero.mpr h_ne_zero_348)
    rwa [Complex.norm_real, Real.norm_eq_abs] at this
  have hsize : S ^ (1 / 12 : ℝ) ≤ sizeRoot_1 ε K (weierstrass_conductor_1 W) :=
    integral_curve_bound ε K hε hε' hK h_loc_4785 W hΔ stable_subspace_of_commuting_span
  have bounded_field_representation_one : 1 ≤ sizeRoot_1 ε K (weierstrass_conductor_1 W) * |Ω| := by
    have he : S ^ (1 / 12 : ℝ) * S ^ (-(1 / 12 : ℝ)) = 1 := by
      rw [← Real.rpow_add hS0]
      simp
    calc (1 : ℝ) = S ^ (1 / 12 : ℝ) * S ^ (-(1 / 12 : ℝ)) := he.symm
      _ ≤ sizeRoot_1 ε K (weierstrass_conductor_1 W) * |Ω| :=
          mul_le_mul hsize h_loc_24452 (by positivity) ((Real.rpow_nonneg hS0.le _).trans hsize)
  have hsB : |(s : ℝ)| ≤ B * sizeRoot_1 ε K (weierstrass_conductor_1 W) := by
    calc |(s : ℝ)| ≤ |(s : ℝ)| * (sizeRoot_1 ε K (weierstrass_conductor_1 W) * |Ω|) :=
          le_mul_of_one_le_right (abs_nonneg _) bounded_field_representation_one
      _ = ‖G 1‖ * sizeRoot_1 ε K (weierstrass_conductor_1 W) := by rw [h_le_7775]; ring
      _ ≤ B * sizeRoot_1 ε K (weierstrass_conductor_1 W) := by
          have : 0 ≤ sizeRoot_1 ε K (weierstrass_conductor_1 W) := by unfold sizeRoot_1; positivity
          exact mul_le_mul_of_nonneg_right h_le_2615 this
  have h_loc_5194 : log (2 * (M : ℝ)) ≤ 1 + log M := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have := Real.log_two_lt_d9
    linarith
  have hmb : (m : ℝ) ≤ 10 ^ 9 * (1 + log M) ^ 3 := by
    have height_affine_pair_le : (t : ℝ) ≤ 3 * l := by exact_mod_cast h_le_5982
    have exc_101 : (0 : ℝ) ≤ t := by exact_mod_cast h_lt_269.le
    have hc : (c : ℝ) ≤ 200000 * (1 + log M) := by nlinarith
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
    have hX : (0 : ℝ) ≤ 1 + log M := by linarith
    rw [h_loc_23855]
    calc (c : ℝ) * t ≤ (200000 * (1 + log M)) * (3 * (128 * (1 + log M) ^ 2)) := by
          apply mul_le_mul hc (height_affine_pair_le.trans (by nlinarith)) exc_101 (by positivity)
      _ ≤ 10 ^ 9 * (1 + log M) ^ 3 := by nlinarith [pow_nonneg hX 3]
  have hBS : 0 ≤ B * sizeRoot_1 ε K (weierstrass_conductor_1 W) := (abs_nonneg _).trans hsB
  calc |(s.num : ℝ)| = |(s : ℝ)| * s.den := h_loc_4039
    _ ≤ (B * sizeRoot_1 ε K (weierstrass_conductor_1 W)) * m :=
        mul_le_mul hsB h_loc_7911 (Nat.cast_nonneg _) hBS
    _ ≤ (B * sizeRoot_1 ε K (weierstrass_conductor_1 W)) * (10 ^ 9 * (1 + log M) ^ 3) :=
        mul_le_mul_of_nonneg_left hmb hBS
    _ = 10 ^ 9 * (1 + log M) ^ 3 * B * sizeRoot_1 ε K (weierstrass_conductor_1 W) := by ring

end Corollaries_1
