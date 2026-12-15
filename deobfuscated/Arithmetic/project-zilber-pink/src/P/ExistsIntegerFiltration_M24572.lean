module
public import P.LengthLeLog_M41901
public import P.LogFourLtTwo_M28970
public import P.PrimeScaleNonneg_M64688

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped BigOperators
namespace com_125.FinitePrimeSets
open Ari_102

private theorem ball_index_le_of_le {g : FiniteSetWithZeroAndFinset} {i j : ℕ} {μ μ' : ℝ} (hμ : μ ∈ g.tendsto_centered_value_log i) (hμ' : μ' ∈ g.tendsto_centered_value_log j)
    (h : μ ≤ μ') : i ≤ j := by
  simp only [FiniteSetWithZeroAndFinset.tendsto_centered_value_log, Set.mem_Ioc] at hμ hμ'
  have h1 : g.β * Real.exp (i * g.η) < g.β * Real.exp ((j + 1) * g.η) := by linarith [hμ.1, hμ'.2]
  have h2 : Real.exp (i * g.η) < Real.exp ((j + 1) * g.η) := lt_of_mul_lt_mul_left h1 g.beta_condition.le
  rw [Real.exp_lt_exp] at h2
  have h3 : (i : ℝ) < j + 1 := lt_of_mul_lt_mul_right h2 g.inv_sq_pos.le
  exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast h3)

private theorem exists_integer_filtration {g : FiniteSetWithZeroAndFinset} {μ : ℝ} (hμ : g.β < μ) : ∃ i : ℕ, μ ∈ g.tendsto_centered_value_log i := by
  have hpos : 0 < Real.log (μ / g.β) / g.η :=
    div_pos (Real.log_pos ((one_lt_div g.beta_condition).mpr hμ)) g.inv_sq_pos
  set x := Real.log (μ / g.β) / g.η with hx
  have hn : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.mpr (by positivity)
  refine ⟨⌈x⌉₊ - 1, ?_⟩
  have hcast : ((⌈x⌉₊ - 1 : ℕ) : ℝ) = (⌈x⌉₊ : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  have hlt : (⌈x⌉₊ : ℝ) - 1 < x := by linarith [Nat.ceil_lt_add_one hpos.le]
  have hle : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
  have exh_100 : Real.log (μ / g.β) = x * g.η := by rw [hx]; field_simp [g.inv_sq_pos.ne']
  have h_le_3748 : μ = g.β * Real.exp (x * g.η) := by
    rw [← exh_100, Real.exp_log (div_pos (g.beta_condition.trans hμ) g.beta_condition)]; field_simp [g.beta_condition.ne']
  simp only [FiniteSetWithZeroAndFinset.tendsto_centered_value_log, Set.mem_Ioc, hcast]
  constructor
  · rw [h_le_3748]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hlt g.inv_sq_pos)) g.beta_condition
  · rw [h_le_3748]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ g.inv_sq_pos.le))
      g.beta_condition.le
    linarith

private theorem measure_scale_on_interval {g : FiniteSetWithZeroAndFinset} {L : ℕ} (t : Tow_100 g L) {i : ℕ} {μ : ℝ} (hβ : g.β < μ)
    (hμ : μ ∈ g.tendsto_centered_value_log i) : t.real_scale_1 μ = t.exists_common_period_mod_ideal i := by
  unfold Tow_100.real_scale_1
  simp only [show ¬μ ≤ g.β from not_le.mpr hβ, ↓reduceIte]
  by_cases hi : i < g.K
  · rw [Finset.sum_eq_single i]
    · simp [Set.indicator_of_mem hμ]
    · intro j _ hji
      have : μ ∉ g.tendsto_centered_value_log j := fun hj =>
        hji (le_antisymm (ball_index_le_of_le hj hμ le_rfl) (ball_index_le_of_le hμ hj le_rfl))
      simp [Set.indicator_of_notMem this]
    · intro h; exact absurd (Finset.mem_range.mpr hi) h
  · rw [t.zero i (not_lt.mp hi), Nat.cast_zero]
    refine Finset.sum_eq_zero fun j hj => ?_
    have : μ ∉ g.tendsto_centered_value_log j := fun hmem => by
      have := le_antisymm (ball_index_le_of_le hmem hμ le_rfl) (ball_index_le_of_le hμ hmem le_rfl)
      exact hi (this ▸ Finset.mem_range.mp hj)
    simp [Set.indicator_of_notMem this]

private theorem exists_ball_index_of_scale {g : FiniteSetWithZeroAndFinset} {L : ℕ} (t : Tow_100 g L) (μ : ℝ) :
    ∃ i : ℕ, t.real_scale_1 μ = t.exists_common_period_mod_ideal i ∧ (g.β < μ → μ ∈ g.tendsto_centered_value_log i) := by
  by_cases hβ : μ ≤ g.β
  · exact ⟨0, by simp [Tow_100.real_scale_1, hβ], fun h => absurd hβ (not_le.mpr h)⟩
  · obtain ⟨i, hi⟩ := exists_integer_filtration (not_le.mp hβ)
    exact ⟨i, measure_scale_on_interval t (not_le.mp hβ) hi, fun _ => hi⟩

theorem measure_scale_antitone {g : FiniteSetWithZeroAndFinset} {L : ℕ} (t : Tow_100 g L) : Antitone t.real_scale_1 := by
  intro μ μ' h
  obtain ⟨j, hj, hj'⟩ := exists_ball_index_of_scale t μ'
  rw [hj]
  by_cases hβ : μ ≤ g.β
  · rw [show t.real_scale_1 μ = t.exists_common_period_mod_ideal 0 by simp [Tow_100.real_scale_1, hβ]]
    exact_mod_cast t.anti (Nat.zero_le j)
  · have hβ' : g.β < μ := not_le.mp hβ
    obtain ⟨i, hi⟩ := exists_integer_filtration hβ'
    rw [measure_scale_on_interval t hβ' hi]
    exact_mod_cast t.anti (ball_index_le_of_le hi (hj' (hβ'.trans_le h)) h)

theorem measure_scale_bounds {g : FiniteSetWithZeroAndFinset} {L : ℕ} (t : Tow_100 g L) (μ : ℝ) :
    0 ≤ t.real_scale_1 μ ∧ t.real_scale_1 μ ≤ t.n := by
  obtain ⟨i, hi, -⟩ := exists_ball_index_of_scale t μ
  rw [hi]
  exact ⟨Nat.cast_nonneg _, by exact_mod_cast t.anti (Nat.zero_le i)⟩

theorem measure_scale_eq_zero_of_ge {g : FiniteSetWithZeroAndFinset} {L : ℕ} (t : Tow_100 g L) {is_term_binary_apply : ℕ} (htA : is_term_binary_apply < g.K)
    (h0 : ∀ i, is_term_binary_apply ≤ i → t.exists_common_period_mod_ideal i = 0) {μ : ℝ} (hμ : g.β * Real.exp (g.K * g.η) ≤ μ) : t.real_scale_1 μ = 0 := by
  have hK : 1 ≤ g.K := by omega
  have hβ : g.β < μ := by
    refine lt_of_lt_of_le ?_ hμ
    have : 1 < Real.exp (g.K * g.η) :=
      by
        rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (mul_pos (by exact_mod_cast hK) g.inv_sq_pos)
    nlinarith [g.beta_condition]
  obtain ⟨i, hi⟩ := exists_integer_filtration hβ
  rw [measure_scale_on_interval t hβ hi]
  have norm_inv_two_mul_i_le_one := hi.2
  have h2 : g.β * Real.exp (g.K * g.η) ≤ g.β * Real.exp ((i + 1) * g.η) := hμ.trans norm_inv_two_mul_i_le_one
  have h3 : Real.exp (g.K * g.η) ≤ Real.exp ((i + 1) * g.η) := le_of_mul_le_mul_left h2 g.beta_condition
  rw [Real.exp_le_exp] at h3
  have h4 : (g.K : ℝ) ≤ i + 1 := le_of_mul_le_mul_right h3 g.inv_sq_pos
  have h5 : g.K ≤ i + 1 := by exact_mod_cast h4
  rw [h0 i (by omega), Nat.cast_zero]


theorem sum_log_div_prime_le_1 (N : ℕ) {Z : ℝ} (int_109 : 1 ≤ Z) :
    ∑ P ∈ (Finset.Icc N ⌊Z⌋₊).subtype Nat.Prime, Real.log ((P : ℕ) : ℝ) ≤ 2 * Z ∧
      ∑ P ∈ (Finset.Icc N ⌊Z⌋₊).subtype Nat.Prime, Real.log ((P : ℕ) : ℝ) / ((P : ℕ) : ℝ) ≤
        2 * Real.log Z + 2 := by
  have hsub : ((Finset.Icc N ⌊Z⌋₊).filter Nat.Prime) ⊆ (Finset.Ioc 0 ⌊Z⌋₊).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp ⊢
    exact ⟨⟨hp.2.pos, hp.1.2⟩, hp.2⟩
  rw [Finset.sum_subtype_eq_sum_filter (f := fun p : ℕ => Real.log (p : ℝ)),
    Finset.sum_subtype_eq_sum_filter (f := fun p : ℕ => Real.log (p : ℝ) / (p : ℝ))]
  constructor
  · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_) (sum_log_primes_le (by linarith))
    intro p hp _
    exact Real.log_natCast_nonneg p
  · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_) (sum_log_primes_div_prime_le int_109)
    intro p hp _
    exact div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)

theorem prime_scale_sum_le {c m vr Z : ℝ} (hc : 0 < c) (hm : 1 ≤ m) (h_loc_306 : 0 < vr) :
    ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, Real.log p *
        (prime_scale_1 (m ^ 2 / p) / m ^ 2 - prime_scale_1 (vr * m ^ 2 / p) / (vr * m ^ 2)) ≤
      ∑ P ∈ (Finset.Icc ⌈8 * c * m⌉₊ ⌊Z⌋₊).subtype Nat.Prime, Real.log ((P : ℕ) : ℝ) *
        (prime_scale_1 (m ^ 2 / ((P : ℕ) : ℝ)) / m ^ 2 -
          prime_scale_1 (vr * m ^ 2 / ((P : ℕ) : ℝ)) / (vr * m ^ 2)) +
        16 * c * (4 + 2 * Real.log m) / m := by
  set κ := prime_scale_1 with h_loc_12486
  set N := ⌈8 * c * m⌉₊ with hN
  have par_101 : 0 < m ^ 2 := by positivity
  rw [Finset.sum_subtype_eq_sum_filter (f := fun p : ℕ => Real.log (p : ℝ) *
    (κ (m ^ 2 / (p : ℝ)) / m ^ 2 - κ (vr * m ^ 2 / (p : ℝ)) / (vr * m ^ 2)))]
  rw [← Finset.sum_filter_add_sum_filter_not ((Finset.Iic ⌊Z⌋₊).filter Nat.Prime) (fun p => N ≤ p)]
  have e1 : ((Finset.Iic ⌊Z⌋₊).filter Nat.Prime).filter (fun p => N ≤ p) =
      (Finset.Icc N ⌊Z⌋₊).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Iic]
    tauto
  rw [e1]
  have h_loc_18716 := sum_small_prime_weights_le (κ := κ)
    (fun y hy => ⟨prime_scale_nonneg hy.le, prime_scale_le_log hy⟩) hc hm
  have hsub : ((Finset.Iic ⌊Z⌋₊).filter Nat.Prime).filter (fun p => ¬ N ≤ p) ⊆
      (Finset.Ioo 0 N).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Iic, not_le] at hp ⊢
    exact ⟨⟨hp.1.2.pos, hp.2⟩, hp.1.2⟩
  have h2 : ∑ p ∈ ((Finset.Iic ⌊Z⌋₊).filter Nat.Prime).filter (fun p => ¬ N ≤ p),
      Real.log (p : ℝ) * (κ (m ^ 2 / (p : ℝ)) / m ^ 2 - κ (vr * m ^ 2 / (p : ℝ)) / (vr * m ^ 2)) ≤
      ∑ p ∈ (Finset.Ioo 0 N).filter Nat.Prime, Real.log (p : ℝ) * (κ (m ^ 2 / (p : ℝ)) / m ^ 2) := by
    refine le_trans (Finset.sum_le_sum fun p _ => ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)
    · refine mul_le_mul_of_nonneg_left (sub_le_self _ ?_) (Real.log_natCast_nonneg p)
      exact div_nonneg (prime_scale_nonneg (by positivity)) (by positivity)
    · intro p _ _
      exact mul_nonneg (Real.log_natCast_nonneg p)
        (div_nonneg (prime_scale_nonneg (by positivity)) par_101.le)
  linarith


end com_125.FinitePrimeSets
