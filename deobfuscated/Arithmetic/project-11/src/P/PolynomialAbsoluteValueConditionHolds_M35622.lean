import P.AbsoluteValueConditionZero_M80657

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.bounded_directional_polynomial_tests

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

end ExplicitBounds_1.NumberFieldPolynomials_7.bounded_directional_polynomial_tests
