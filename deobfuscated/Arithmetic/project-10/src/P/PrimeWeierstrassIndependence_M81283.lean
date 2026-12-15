module
public import P.LinearIndependenceBound_M54080

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private lemma dvd_nat_abs_of_padic_bounds {n m : ℕ} {q : ℚ} {k : ℤ} (hn : n ≠ 0) (hm : m ≠ 0)
    (hq : q ≠ 0) (hk : (m : ℚ) * q = k)
    (wed_100 : ∀ p : ℕ, p.Prime → p ∣ n → (padicValNat p n : ℤ) ≤ padicValRat p q) :
    n ∣ k.natAbs := by
  have matrix_comparison_of_local_data : k ≠ 0 := by
    rintro rfl
    have : (m : ℚ) * q ≠ 0 := mul_ne_zero (by exact_mod_cast hm) hq
    exact this (by exact_mod_cast hk)
  rw [← Nat.factorization_le_iff_dvd hn (Int.natAbs_ne_zero.mpr matrix_comparison_of_local_data), Finsupp.le_def]
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
    by_cases hpn : p ∣ n
    · have := Fact.mk hp
      have h1 := wed_100 p hp hpn
      have h2 : padicValRat p k = padicValRat p m + padicValRat p q := by
        rw [← hk, padicValRat.mul (by exact_mod_cast hm) hq]
      rw [padicValRat.of_int, padicValRat.of_nat] at h2
      have h3 : padicValInt p k = padicValNat p k.natAbs := rfl
      omega
    · rw [padicValNat.eq_zero_of_not_dvd hpn]
      exact Nat.zero_le _
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma log_sq_le_rpow_1 {M : ℝ} (hM : 1 ≤ M) {δ : ℝ} (hδ : 0 < δ) :
    log (2 * M) ^ 2 ≤ 16 * 2 ^ (δ / 2) / δ ^ 2 * M ^ (δ / 2) := by
  have hX : 0 ≤ log (2 * M) := log_nonneg (by linarith)
  have h := log_le_rpow_div (x := 2 * M) (ε := δ / 4) (by linarith) (by positivity)
  have he : δ / 4 * ((2 : ℕ) : ℝ) = δ / 2 := by push_cast; ring
  have hsq : ((2 * M) ^ (δ / 4)) ^ 2 = 2 ^ (δ / 2) * M ^ (δ / 2) := by
    rw [← rpow_natCast, ← rpow_mul (by linarith), he, mul_rpow (by norm_num) (by linarith)]
  calc log (2 * M) ^ 2 ≤ ((2 * M) ^ (δ / 4) / (δ / 4)) ^ 2 := pow_le_pow_left₀ hX h 2
    _ = 16 / δ ^ 2 * ((2 * M) ^ (δ / 4)) ^ 2 := by field_simp; ring
    _ = 16 * 2 ^ (δ / 2) / δ ^ 2 * M ^ (δ / 2) := by rw [hsq]; ring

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

private lemma log_double_sq_le_rpow {M : ℝ} (hM : 1 ≤ M) (n : ℕ) :
    log (2 * M) ^ 2 ≤ 32 * ((n : ℝ) + 1) ^ 2 * M ^ (1 / ((n : ℝ) + 1) / 2) := by
  set δ : ℝ := 1 / ((n : ℝ) + 1) with hδ
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have prime_bound_le : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one (by positivity)]; linarith
  have h := log_sq_le_rpow_1 hM prime_bound_le
  have h2 : (2 : ℝ) ^ (δ / 2) ≤ 2 := by
    calc (2 : ℝ) ^ (δ / 2) ≤ 2 ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := rpow_one 2
  have heq : 16 * 2 ^ (δ / 2) / δ ^ 2 = 16 * 2 ^ (δ / 2) * ((n : ℝ) + 1) ^ 2 := by
    rw [hδ]
    field_simp
  rw [heq] at h
  have hMp : 0 ≤ M ^ (δ / 2) := by positivity
  have hn2 : 0 ≤ ((n : ℝ) + 1) ^ 2 := by positivity
  nlinarith [mul_nonneg (sub_nonneg.2 h2) (mul_nonneg hn2 hMp)]

theorem prime_weierstrass_independence : independence_estimate_condition := by
  intro com_124 lc C P h_mem_2554 hCoeff h_arg_5855 h_arg_10203 h_arg_9889 h_loc_16063 h_loc_5159 h_arg_4630 h_loc_3734 n W L M f G θ hW hG hθ
    Ω h_mem_2487 r hr continuous_matrix_eq q hq tan_101
  set δ : ℝ := 1 / ((n : ℝ) + 1) with h_arg_13908
  have hδ : 0 < δ := by positivity
  have hidx : (1 : ℝ) / (((4 * n + 3 : ℕ) : ℝ) + 1) = δ / 4 := by
    rw [h_arg_13908]
    push_cast
    field_simp
    ring
  obtain ⟨hΔ, stable_subspace_of_commuting_span, hL, hM, hf⟩ := hW
  set a : ℕ → ℤ := ⇑(W.baseChange ℚ).LFunction with ha
  have hE : weierstrass_coefficient_condition_1 W a := h_mem_2554 W hΔ stable_subspace_of_commuting_span
  have hR : admissible_coefficients a := hCoeff W a hE
  obtain ⟨c, hc1, h_loc_19548, h_loc_21733⟩ := h_arg_9889 W L M f a hΔ hL hM hE hf
  obtain ⟨l, mul_map_div_of_fixed, h_le_912, h_loc_11375⟩ := h_loc_5159 M hM
  have hNM : weierstrass_conductor_1 W ∣ M := h_arg_10203 W M f a hΔ hE hf
  have h_loc_24547 : ¬ (l : ℤ) ∣ W.Δ := fun h => h_le_912 (dvd_trans (prime_dvd_conductor_of_dvd_discriminant mul_map_div_of_fixed hΔ h) hNM)
  obtain ⟨γ, hγ, h_loc_11626⟩ := h_loc_16063 W M l f a G hM hE hf hG mul_map_div_of_fixed h_le_912 h_loc_24547
  obtain ⟨h_lt_269, h_le_5982⟩ := hasse_card_bounds mul_map_div_of_fixed.two_le ((h_arg_5855 W l mul_map_div_of_fixed).1 h_loc_24547)
  set t : ℤ := (l : ℤ) + 1 - frobenius_trace W l with ht
  have hmem := h_loc_21733 γ hγ I
  rw [← h_loc_11626] at hmem
  have h_loc_17422 : (((c : ℝ) * t * r * Ω : ℝ) : ℂ) ∈ L.lattice := by
    convert hmem using 1
    rw [hr]
    push_cast
    ring
  obtain ⟨k, hk⟩ := (h_mem_2487 _).mp h_loc_17422
  have h_ne_zero_348 : Ω ≠ 0 := by
    rintro rfl
    apply continuous_matrix_eq
    rw [hr]
    simp
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply continuous_matrix_eq
    rw [hr]
    simp
  have h_loc_23798 : (c : ℝ) * t * r = k := mul_right_cancel₀ h_ne_zero_348 (by rw [hk])
  set m : ℕ := c * t.toNat with hm
  have hmt : (m : ℤ) = c * t := by
    rw [hm]
    push_cast
    rw [Int.toNat_of_nonneg h_lt_269.le]
  have h_loc_23855 : (m : ℝ) = c * t := by exact_mod_cast hmt
  have hm0 : m ≠ 0 := by
    rw [hm]
    exact Nat.mul_ne_zero (by omega) (by omega)
  have h_le_6249 : (m : ℚ) * r = k := by
    have : ((m : ℚ) : ℝ) * (r : ℝ) = ((k : ℚ) : ℝ) := by
      push_cast
      rw [h_loc_23855]
      exact h_loc_23798
    exact_mod_cast this
  have hdvd := dvd_nat_abs_of_padic_bounds tan_101 hm0 hr0 h_le_6249 hq
  have matrix_comparison_of_local_data : k ≠ 0 := by
    rintro rfl
    have : (m : ℚ) * r ≠ 0 := mul_ne_zero (by exact_mod_cast hm0) hr0
    exact this (by rw [h_le_6249]; simp)
  have h_ne_zero_1187 : (q : ℝ) ≤ |(k : ℝ)| := by
    have h1 := Nat.le_of_dvd (Int.natAbs_pos.mpr matrix_comparison_of_local_data) hdvd
    have h2 : (q : ℤ) ≤ |k| := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h1
    exact_mod_cast h2
  have h_le_7775 : ‖G 1‖ = |(r : ℝ)| * |Ω| := by
    rw [hr, norm_mul, ← Complex.ofReal_ratCast, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
  have h_loc_11690 : 0 < |Ω| := abs_pos.mpr h_ne_zero_348
  have h_le_2893 : (q : ℝ) ≤ m * ‖G 1‖ * |Ω|⁻¹ := by
    have global_bound_of_local_estimates_1 : |(k : ℝ)| = m * |(r : ℝ)| := by
      rw [← h_loc_23798, ← h_loc_23855, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have h_loc_19910 : |Ω| ≠ 0 := h_loc_11690.ne'
    have heq : (m : ℝ) * ‖G 1‖ * |Ω|⁻¹ = |(k : ℝ)| := by
      rw [h_le_7775, global_bound_of_local_estimates_1]
      field_simp
    rw [heq]
    exact h_ne_zero_1187
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have first_period_eq : (0 : ℝ) < M := by linarith
  have hmb : (m : ℝ) ≤ 3 * com_124 * lc * (32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 2)) := by
    have height_affine_pair_le : (t : ℝ) ≤ 3 * l := by exact_mod_cast h_le_5982
    have nonvanishing_on_closed_ball_of_frequently : (c : ℝ) * l ≤ (com_124 * log (2 * M)) * (lc * log (2 * M)) :=
      mul_le_mul h_loc_19548 h_loc_11375 (Nat.cast_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by linarith)))
    have exh_100 := log_double_sq_le_rpow hM1 n
    rw [h_loc_23855]
    calc (c : ℝ) * t ≤ c * (3 * l) := mul_le_mul_of_nonneg_left height_affine_pair_le (Nat.cast_nonneg _)
      _ = 3 * (c * l) := by ring
      _ ≤ 3 * ((com_124 * log (2 * M)) * (lc * log (2 * M))) := by linarith
      _ = 3 * com_124 * lc * log (2 * M) ^ 2 := by ring
      _ ≤ 3 * com_124 * lc * (32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 2)) :=
          mul_le_mul_of_nonneg_left exh_100 (by positivity)
  have h_loc_1919 : ‖G 1‖ ≤ C 0 (4 * n + 3) * (M : ℝ) ^ (θ + δ / 4) := by
    have := h_arg_4630 0 (4 * n + 3) M f a G θ hM hf hE.2.1 hR hG hθ
    rwa [iteratedDeriv_zero, hidx] at this
  have h_le_6503 : (weierstrass_conductor_1 W : ℝ) ≤ M := by exact_mod_cast Nat.le_of_dvd hM hNM
  have hN1 : (1 : ℝ) ≤ weierstrass_conductor_1 W := by
    have := Nat.pos_of_dvd_of_pos hNM hM
    exact_mod_cast this
  have h_le_8618 : |Ω|⁻¹ ≤ P (4 * n + 3) * (M : ℝ) ^ (1 / 2 + δ / 4) := by
    have h_loc_3002 : (Ω : ℂ) ∈ L.lattice := (h_mem_2487 Ω).mpr ⟨1, by simp⟩
    have h1 := (h_loc_3734 (4 * n + 3) W hΔ stable_subspace_of_commuting_span).2 L hL (Ω : ℂ) h_loc_3002 (Complex.ofReal_ne_zero.mpr h_ne_zero_348)
    rw [Complex.norm_real, Real.norm_eq_abs, hidx] at h1
    have h2 : (M : ℝ) ^ (-(1 / 2 + δ / 4)) ≤ (weierstrass_conductor_1 W : ℝ) ^ (-(1 / 2 + δ / 4)) :=
      rpow_le_rpow_of_nonpos (by linarith) h_le_6503 (by linarith)
    have h3 := h2.trans h1
    have h_le_2281 : (M : ℝ) ^ (1 / 2 + δ / 4) * (M : ℝ) ^ (-(1 / 2 + δ / 4)) = 1 := by
      rw [← rpow_add first_period_eq]
      simp
    calc |Ω|⁻¹ = (M : ℝ) ^ (1 / 2 + δ / 4) * (M : ℝ) ^ (-(1 / 2 + δ / 4)) * |Ω|⁻¹ := by
          rw [h_le_2281, one_mul]
      _ ≤ (M : ℝ) ^ (1 / 2 + δ / 4) * (P (4 * n + 3) * |Ω|) * |Ω|⁻¹ := by gcongr
      _ = P (4 * n + 3) * (M : ℝ) ^ (1 / 2 + δ / 4) := by
          rw [mul_assoc, mul_assoc, mul_inv_cancel₀ h_loc_11690.ne', mul_one, mul_comm]
  have ten_101 : (M : ℝ) ^ (1 / 2 + θ + δ) =
      (M : ℝ) ^ (δ / 2) * (M : ℝ) ^ (θ + δ / 4) * (M : ℝ) ^ (1 / 2 + δ / 4) := by
    rw [← rpow_add first_period_eq, ← rpow_add first_period_eq]
    congr 1
    ring
  have h_loc_3895 : (0 : ℝ) ≤ 3 * com_124 * lc * (32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 2)) :=
    le_trans (Nat.cast_nonneg _) hmb
  unfold linear_independence_bound
  push_cast
  calc (q : ℝ) ≤ m * ‖G 1‖ * |Ω|⁻¹ := h_le_2893
    _ ≤ (3 * com_124 * lc * (32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 2))) *
          (C 0 (4 * n + 3) * (M : ℝ) ^ (θ + δ / 4)) *
          (P (4 * n + 3) * (M : ℝ) ^ (1 / 2 + δ / 4)) := by
        apply mul_le_mul (mul_le_mul hmb h_loc_1919 (norm_nonneg _) h_loc_3895) h_le_8618
          (inv_nonneg.mpr h_loc_11690.le)
        exact mul_nonneg h_loc_3895 (le_trans (norm_nonneg _) h_loc_1919)
    _ = 96 * com_124 * lc * ((n : ℝ) + 1) ^ 2 * C 0 (4 * n + 3) * P (4 * n + 3) *
          (M : ℝ) ^ (1 / 2 + θ + δ) := by
        rw [ten_101]
        ring

end Corollaries_1
