module

public import P.FinitePlaceLeOneOfMem_M45845
public import P.IntegrablePositivePartMulKernel_M16688
public import P.ExpNegNatMul_M10533

@[expose] public section

namespace com_125

open Real MeasureTheory Filter

theorem reciprocal_sum_power_interval_condition.eventually_exists_between_powers {𝒬 : Set ℕ} (h : reciprocal_sum_power_interval_condition 𝒬) {A : ℝ} (hA : 0 < A) :
    ∃ B : ℝ, ∀ᶠ x : ℝ in atTop, ∃ q ∈ 𝒬, x ^ A ≤ q ∧ (q : ℝ) ≤ x ^ B := by
  classical
  obtain ⟨B, c, hc, exi_115⟩ := h A hA
  refine ⟨B, ?_⟩
  filter_upwards [exi_115, eventually_ge_atTop 0] with x hx hx0
  by_contra eva_108
  push Not at eva_108
  rw [Finset.sum_eq_zero fun q hq => ?_] at hx
  · linarith
  obtain ⟨hq, h_arg_6641⟩ := Finset.mem_filter.1 hq
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hq
  exact ((eva_108 q h_arg_6641 (Nat.ceil_le.1 h1)).not_ge
    ((Nat.le_floor_iff (rpow_nonneg hx0 B)).1 h2)).elim

theorem log_add_div_le_rpow_neg {x δ : ℝ} (hx : 1 ≤ x) (hδ : δ ≤ 1 / 2) :
    (25 / 12 + Real.log x) / x ≤ 49 / 12 * x ^ (-δ) := by
  have hx0 : 0 < x := by linarith
  have exh_100 : Real.log x ≤ x ^ (1 / 2 : ℝ) / (1 / 2) :=
    Real.log_le_rpow_div hx0.le (by norm_num)
  have bounded_field_representation_one : 1 ≤ x ^ (1 / 2 : ℝ) := Real.one_le_rpow hx (by norm_num)
  have hnum : 25 / 12 + Real.log x ≤ 49 / 12 * x ^ (1 / 2 : ℝ) := by
    rw [div_div_eq_mul_div, div_one] at exh_100
    linarith
  have hsub : x ^ (1 / 2 : ℝ) / x = x ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_sub_one hx0.ne']
    norm_num
  have hmono : x ^ (-(1 / 2) : ℝ) ≤ x ^ (-δ) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  calc (25 / 12 + Real.log x) / x ≤ 49 / 12 * x ^ (1 / 2 : ℝ) / x :=
        div_le_div_of_nonneg_right hnum hx0.le
    _ = 49 / 12 * (x ^ (1 / 2 : ℝ) / x) := by ring
    _ ≤ 49 / 12 * x ^ (-δ) := by rw [hsub]; gcongr

theorem prime_scale_difference_le_1 {x x' p : ℝ} (hp : 1 ≤ p) (hpx : p ≤ x) (hxx : x ≤ x') :
    prime_scale_1 (x / p) / x - prime_scale_1 (x' / p) / x' ≤
      (25 / 12 + Real.log x) / x := by
  have hp0 : 0 < p := by linarith
  have hx0 : 0 < x := by linarith
  have h1 : 1 ≤ x / p := (one_le_div hp0).2 hpx
  have h2 : 1 ≤ x' / p := (one_le_div hp0).2 (hpx.trans hxx)
  rw [prime_scale_of_one_le h1, prime_scale_of_one_le h2]
  have h_loc_12726 : Real.log (x / p) ≤ Real.log x := by
    rw [Real.log_div hx0.ne' hp0.ne']
    linarith [Real.log_nonneg hp]
  have hnn : 0 ≤ (25 / 12 + Real.log (x' / p)) / x' :=
    div_nonneg (by linarith [Real.log_nonneg h2]) (by linarith)
  have : (25 / 12 + Real.log (x / p)) / x ≤ (25 / 12 + Real.log x) / x :=
    div_le_div_of_nonneg_right (by linarith) hx0.le
  linarith

theorem measure_condition_of_prime_estimate {Γ : Type*} [Fintype Γ] [Nonempty Γ] {sh : Γ → ℕ → ℝ}
    (h_loc_20222 : measure_profile_condition sh) {𝒬 : Set ℕ} (coordinate_pairing : reciprocal_sum_power_interval_condition 𝒬) {δ : ℝ} (hδ : 0 < δ) (prime_measure_eq_3 : δ ≤ 1 / 2)
    (h : shift_density_condition sh 𝒬 δ) : eventual_prime_scale_difference_bound δ := by
  classical
  obtain ⟨A, hA1, hCB⟩ := h
  obtain ⟨B, hB⟩ := coordinate_pairing.eventually_exists_between_powers (by linarith : (0 : ℝ) < A)
  obtain ⟨C, hC⟩ := hCB B
  set F := h_loc_20222.2.2.toFinset with hF
  set M := ∑ p ∈ F, Real.log p with hM
  have first_period_eq : 0 ≤ M := Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p
  have hn : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.2 Fintype.card_pos
  refine ⟨Fintype.card Γ * C + M * (49 / 12), ?_⟩
  filter_upwards [hB, hC, eventually_ge_atTop (2 : ℝ), eventually_ge_atTop ((F.sup id : ℕ) : ℝ)]
    with x hxB hxC hx2 hxF
  obtain ⟨q, h_arg_6641, hlo_100, h_loc_18040⟩ := hxB
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hxA : x ≤ x ^ A := by
    simpa using Real.rpow_le_rpow_of_exponent_le hx1 hA1
  have hxq : x ≤ (q : ℝ) := hxA.trans hlo_100
  have rat_norm_inv_two_le_one : (2 : ℝ) ≤ q := hx2.trans hxq
  have hxx : x ≤ q * x := by nlinarith
  refine ⟨q * x, by nlinarith, fun S hS => ?_⟩
  have h_loc_3603 : Real.log (q * x / x) = Real.log q := by
    rw [mul_div_assoc, div_self hx0.ne', mul_one]
  rw [h_loc_3603]
  set b : ℕ → ℝ := fun p =>
    prime_scale_1 (x / p) / x - prime_scale_1 (q * x / p) / (q * x) with hb
  have h_loc_18616 : ∀ p ∈ S, 0 ≤ b p := fun p hp =>
    prime_scale_ratio_sub_nonneg hx1 hxx (Nat.cast_pos.2 (hS p hp).pos)
  have hsplit : ∑ p ∈ S, Real.log p * b p =
      ∑ c, ∑ p ∈ S, sh c p * Real.log p * b p +
        ∑ p ∈ S, (1 - ∑ c, sh c p) * (Real.log p * b p) := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    ring
  have h_loc_5256 : ∑ c, ∑ p ∈ S, sh c p * Real.log p * b p ≤
      4 * Real.log q + Fintype.card Γ * C * x ^ (-δ) := by
    refine (Finset.sum_le_sum fun c _ => hxC q h_arg_6641 hlo_100 h_loc_18040 c S hS).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  have hcompl : ∑ p ∈ S, (1 - ∑ c, sh c p) * (Real.log p * b p) ≤ M * (49 / 12 * x ^ (-δ)) := by
    have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ p ∈ S, (1 - ∑ c, sh c p) * (Real.log p * b p) ≤
        if p ∈ F then Real.log p * ((25 / 12 + Real.log x) / x) else 0 := by
      intro p hp
      have hpr := hS p hp
      have hlb : 0 ≤ Real.log p * b p := mul_nonneg (Real.log_natCast_nonneg p) (h_loc_18616 p hp)
      have hc := h_loc_20222.prime_remainder_mem_unit_interval p
      simp only [hpr, ite_true] at hc
      split_ifs with h_loc_17082
      · have hpx : (p : ℝ) ≤ x := le_trans (by exact_mod_cast Finset.le_sup (f := id) h_loc_17082) hxF
        have hb' : b p ≤ (25 / 12 + Real.log x) / x :=
          prime_scale_difference_le_1 (by exact_mod_cast hpr.one_lt.le) hpx hxx
        calc (1 - ∑ c, sh c p) * (Real.log p * b p) ≤ 1 * (Real.log p * b p) :=
              mul_le_mul_of_nonneg_right hc.2 hlb
          _ ≤ Real.log p * ((25 / 12 + Real.log x) / x) := by
              rw [one_mul]
              exact mul_le_mul_of_nonneg_left hb' (Real.log_natCast_nonneg p)
      · have h1 : ∑ c, sh c p = 1 := by
          by_contra eva_108
          exact h_loc_17082 (h_loc_20222.2.2.mem_toFinset.2 ⟨hpr, eva_108⟩)
        rw [h1, sub_self, zero_mul]
    refine (Finset.sum_le_sum exists_ad_nilpotent_eigenvector_of_row_pairings).trans ?_
    rw [Finset.sum_ite_mem]
    refine (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun p _ _ =>
      mul_nonneg (Real.log_natCast_nonneg p)
        (div_nonneg (by linarith [Real.log_nonneg hx1]) hx0.le)).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_left (log_add_div_le_rpow_neg hx1 prime_measure_eq_3) first_period_eq
  have hgoal : ∑ p ∈ S, Real.log p * b p ≤
      4 * Real.log q + (Fintype.card Γ * C + M * (49 / 12)) * x ^ (-δ) := by
    rw [hsplit]
    nlinarith [h_loc_5256, hcompl]
  exact hgoal

end com_125
