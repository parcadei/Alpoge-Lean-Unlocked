module

public import P.GaloisPrimeWeight_M29208

@[expose] public section

namespace com_125

open Real MeasureTheory Filter Topology NumberField


theorem tendsto_mul_exp_neg_at_top {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => t * rexp (-a * t)) atTop (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_id.const_mul_atTop ha)).const_mul a⁻¹
  rw [mul_zero] at h
  refine h.congr fun t => ?_
  simp only [Function.comp_apply, id, pow_one, neg_mul]
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]

theorem tendsto_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => rexp (-a * t)) atTop (𝓝 0) := by
  refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ha)).congr
    fun t => ?_
  simp only [Function.comp_apply, id, neg_mul]

theorem exists_pair_in_exp_interval {𝒬 : Set ℕ} (h : reciprocal_sum_power_interval_condition 𝒬) {A η σ : ℝ} (hA : 0 < A) (hη : 0 < η)
    (hσ : 0 < σ) :
    ∃ B : ℝ, ∀ᶠ t : ℝ in atTop, ∃ q ∈ 𝒬, ∃ q' ∈ 𝒬,
      rexp (A * t) ≤ q ∧ (q : ℝ) ≤ rexp (B * t) ∧ rexp (A * t) ≤ q' ∧ (q' : ℝ) ≤ rexp (B * t) ∧
        rexp (-σ * t) ≤ Real.log ((q' : ℝ) / q) ∧ Real.log ((q' : ℝ) / q) ≤ η := by
  classical
  obtain ⟨B, c, hc, hab⟩ := h A hA
  refine ⟨B, ?_⟩
  have h_loc_18716 : ∀ᶠ t : ℝ in atTop,
      (|B| / η * t + 1) * (2 * rexp (-σ * t) + rexp (-A * t)) < c := by
    have hlim := (((tendsto_mul_exp_neg_at_top hσ).const_mul 2).add
      (tendsto_mul_exp_neg_at_top hA)).const_mul (|B| / η) |>.add
      (((tendsto_exp_neg_mul hσ).const_mul 2).add (tendsto_exp_neg_mul hA))
    simp only [mul_zero, add_zero] at hlim
    exact (hlim.congr fun t => by ring).eventually (gt_mem_nhds hc)
  filter_upwards [tendsto_exp_atTop.eventually hab, h_loc_18716, eventually_ge_atTop (0 : ℝ)]
    with t hsum hlt exc_101
  rw [← Real.exp_mul, ← Real.exp_mul] at hsum
  by_contra hno
  push Not at hno
  set ρ := rexp (-σ * t) with hρ
  have h_lt_505 : 0 < ρ := Real.exp_pos _
  have h_le_5827 : ρ ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  set kf : ℕ → ℕ := fun q => ⌊Real.log q / η⌋₊ with hkf
  have hmem : ∀ q ∈ (Finset.Icc ⌈rexp (t * A)⌉₊ ⌊rexp (t * B)⌋₊).filter (· ∈ 𝒬),
      rexp (A * t) ≤ q ∧ (q : ℝ) ≤ rexp (B * t) ∧ q ∈ 𝒬 := by
    intro q hq
    rw [Finset.mem_filter, Finset.mem_Icc] at hq
    refine ⟨?_, ?_, hq.2⟩
    · rw [mul_comm]
      exact Nat.ceil_le.mp hq.1.1
    · rw [mul_comm]
      exact (Nat.le_floor_iff (Real.exp_pos _).le).mp hq.1.2
  have hmaps : ∀ q ∈ (Finset.Icc ⌈rexp (t * A)⌉₊ ⌊rexp (t * B)⌋₊).filter (· ∈ 𝒬),
      kf q ∈ Finset.range (⌊|B| * t / η⌋₊ + 1) := by
    intro q hq
    obtain ⟨h1, h2, -⟩ := hmem q hq
    have tan_101 : (0 : ℝ) < q := lt_of_lt_of_le (Real.exp_pos _) h1
    rw [Finset.mem_range, Nat.lt_succ_iff]
    refine Nat.floor_le_floor ?_
    have exh_100 : Real.log q ≤ B * t := by
      rw [← Real.log_exp (B * t)]
      exact Real.log_le_log tan_101 h2
    have hBt : B * t ≤ |B| * t := mul_le_mul_of_nonneg_right (le_abs_self B) exc_101
    exact div_le_div_of_nonneg_right (exh_100.trans hBt) hη.le
  have hlo_133 : ∀ k : ℕ,
      ∑ q ∈ ((Finset.Icc ⌈rexp (t * A)⌉₊ ⌊rexp (t * B)⌋₊).filter (· ∈ 𝒬)).filter
          (fun q => kf q = k), (1 : ℝ) / q ≤ 2 * ρ + rexp (-A * t) := by
    intro k
    set G := ((Finset.Icc ⌈rexp (t * A)⌉₊ ⌊rexp (t * B)⌋₊).filter (· ∈ 𝒬)).filter
      (fun q => kf q = k) with hG
    rcases G.eq_empty_or_nonempty with hne_106 | eva_108
    · rw [hne_106, Finset.sum_empty]
      positivity
    set m := G.min' eva_108 with hm
    have h_le_6811 : m ∈ G := Finset.min'_mem G eva_108
    have definable_is_homogeneous := (Finset.mem_filter.mp h_le_6811).1
    obtain ⟨hm1, -, h_loc_17958⟩ := hmem m definable_is_homogeneous
    have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (Real.exp_pos _) hm1
    have hle : ∀ q ∈ G, m ≤ q ∧ q ≤ ⌊(m : ℝ) * rexp ρ⌋₊ := by
      intro q h_mem_205
      have h_loc_17049 := (Finset.mem_filter.mp h_mem_205).1
      have h_ne_zero_1187 := (Finset.mem_filter.mp h_mem_205).2
      have uniform_intermediate_valuation_condition_1 := (Finset.mem_filter.mp h_le_6811).2
      obtain ⟨tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one, h_loc_1783⟩ := hmem q h_loc_17049
      have parabolic_lie_automorphism_iff_real : m ≤ q := Finset.min'_le G q h_mem_205
      refine ⟨parabolic_lie_automorphism_iff_real, ?_⟩
      by_contra hgt
      push Not at hgt
      have tan_101 : (0 : ℝ) < q := lt_of_lt_of_le (Real.exp_pos _) tangent_size_one_of_height_axioms
      have hlt' : (m : ℝ) * rexp ρ < q := (Nat.floor_lt (by positivity)).mp hgt
      have h_le_4430 : 0 ≤ Real.log m := Real.log_nonneg (by
        have : (1 : ℝ) ≤ rexp (A * t) := Real.one_le_exp (by positivity)
        linarith)
      have h_loc_3603 : 0 ≤ Real.log q := Real.log_nonneg (by
        have : (1 : ℝ) ≤ rexp (A * t) := Real.one_le_exp (by positivity)
        linarith)
      have h_lt_1009 : ρ < Real.log ((q : ℝ) / m) := by
        rw [Real.lt_log_iff_exp_lt (div_pos tan_101 hm0), lt_div_iff₀ hm0, mul_comm]
        exact hlt'
      have complex_coordinates : Real.log ((q : ℝ) / m) < η := by
        rw [Real.log_div tan_101.ne' hm0.ne']
        have e1 := (Nat.floor_eq_iff (div_nonneg h_loc_3603 hη.le)).mp h_ne_zero_1187
        have e2 := (Nat.floor_eq_iff (div_nonneg h_le_4430 hη.le)).mp uniform_intermediate_valuation_condition_1
        have : Real.log q / η - Real.log m / η < 1 := by linarith [e1.2, e2.1]
        rw [← sub_div, div_lt_one hη] at this
        exact this
      have := hno m h_loc_17958 q h_loc_1783 hm1 (by linarith [(hmem m definable_is_homogeneous).2.1]) tangent_size_one_of_height_axioms rat_norm_inv_two_le_one h_lt_1009.le
      linarith
    calc ∑ q ∈ G, (1 : ℝ) / q ≤ ∑ q ∈ G, (1 : ℝ) / m := by
          refine Finset.sum_le_sum fun q hq => ?_
          exact one_div_le_one_div_of_le hm0 (by exact_mod_cast (hle q hq).1)
      _ = G.card / m := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ (Finset.Icc m ⌊(m : ℝ) * rexp ρ⌋₊).card / m := by
          refine div_le_div_of_nonneg_right ?_ hm0.le
          exact_mod_cast Finset.card_le_card fun q hq =>
            Finset.mem_Icc.mpr (hle q hq)
      _ ≤ ((m : ℝ) * rexp ρ + 1 - m) / m := by
          refine div_le_div_of_nonneg_right ?_ hm0.le
          have h_le_7634 : m ≤ ⌊(m : ℝ) * rexp ρ⌋₊ + 1 := by
            have := (hle m h_le_6811).2
            omega
          rw [Nat.card_Icc, Nat.cast_sub h_le_7634, Nat.cast_add, Nat.cast_one]
          have := Nat.floor_le (by positivity : (0 : ℝ) ≤ m * rexp ρ)
          linarith
      _ = (rexp ρ - 1) + 1 / m := by field_simp; ring
      _ ≤ 2 * ρ + rexp (-A * t) := by
          have h1 : rexp ρ - 1 ≤ 2 * ρ := by
            have := Real.abs_exp_sub_one_le (x := ρ) (by rw [abs_of_pos h_lt_505]; exact h_le_5827)
            rw [abs_of_pos h_lt_505] at this
            exact (le_abs_self _).trans this
          have h2 : 1 / (m : ℝ) ≤ rexp (-A * t) := by
            rw [neg_mul, Real.exp_neg, ← one_div]
            exact one_div_le_one_div_of_le (Real.exp_pos _) hm1
          linarith
  rw [← Finset.sum_fiberwise_of_maps_to hmaps] at hsum
  have h_le_3987 : ∑ k ∈ Finset.range (⌊|B| * t / η⌋₊ + 1),
      ∑ q ∈ ((Finset.Icc ⌈rexp (t * A)⌉₊ ⌊rexp (t * B)⌋₊).filter (· ∈ 𝒬)).filter
          (fun q => kf q = k), (1 : ℝ) / q ≤
      (|B| / η * t + 1) * (2 * ρ + rexp (-A * t)) := by
    refine (Finset.sum_le_sum fun k _ => hlo_133 k).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have := Nat.floor_le (by positivity : (0 : ℝ) ≤ |B| * t / η)
    push_cast
    have e : |B| * t / η = |B| / η * t := by ring
    linarith
  linarith

theorem reciprocal_sum_power_interval_condition.exists_mem_exp_interval {𝒬 : Set ℕ} (h : reciprocal_sum_power_interval_condition 𝒬) {A : ℝ} (hA : 0 < A) :
    ∃ B : ℝ, ∀ᶠ t : ℝ in atTop, ∃ q ∈ 𝒬, rexp (A * t) ≤ q ∧ (q : ℝ) ≤ rexp (B * t) := by
  classical
  obtain ⟨B, c, hc, hab⟩ := h A hA
  refine ⟨B, ?_⟩
  filter_upwards [tendsto_exp_atTop.eventually hab] with t hsum
  rw [← Real.exp_mul, ← Real.exp_mul] at hsum
  have eva_108 : ∑ q ∈ Finset.Icc ⌈rexp (t * A)⌉₊ ⌊rexp (t * B)⌋₊ with q ∈ 𝒬, (1 : ℝ) / q ≠ 0 :=
    (lt_of_lt_of_le hc hsum).ne'
  obtain ⟨q, hq, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero eva_108
  rw [Finset.mem_filter, Finset.mem_Icc] at hq
  refine ⟨q, hq.2, ?_, ?_⟩
  · rw [mul_comm]
    exact Nat.ceil_le.mp hq.1.1
  · rw [mul_comm]
    exact (Nat.le_floor_iff (Real.exp_pos _).le).mp hq.1.2

end com_125
