module
public import P.MeasureParameterBounds_M06398
public import P.LocalComponentLifting_M51577

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace com_125
namespace ArithmeticAverages

section PrimeMatrixArithmetic
variable {κ : ℕ} {ω : indexed_polynomial_family_parameter_condition} {g : FiniteSetWithZeroAndFinset} {L m h k Y : ℕ} {ℓ S G wd : ℝ}

theorem scale_pow_le_width (h_le_8075 : MeasureParameterBounds κ ω g L m h k Y ℓ S G wd) : S ^ 10 ≤ wd := by
  have hS : (100 : ℝ) ≤ S := h_le_8075.ultrafilter_scale_of_bounds.1
  have h_loc_306 : 1 ≤ g.finite_ball_bound L := by
    unfold FiniteSetWithZeroAndFinset.finite_ball_bound
    exact Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.inv_sq_pos.le)
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) h_le_8075.m_ge
  have h1 : S ^ 10 ≤ S ^ κ := pow_le_pow_right₀ (by linarith) h_le_8075.kappa_bound
  have h2 : S ^ κ ≤ (S * g.finite_ball_bound L) ^ κ :=
    pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_right (by linarith) h_loc_306) κ
  have h3 : g.β ≤ g.ball_scale_bound L := by
    unfold FiniteSetWithZeroAndFinset.ball_scale_bound
    exact le_mul_of_one_le_right g.beta_condition.le h_loc_306
  have h4 : g.ball_scale_bound L ≤ g.ball_scale_bound L * (m : ℝ) ^ (40 * κ + 2) :=
    le_mul_of_one_le_right (g.beta_condition.le.trans h3) (one_le_pow₀ hm1)
  linarith [h_le_8075.finite_sum_log_bound, h_le_8075.half_le_step]

theorem uniform_encoding_size_bounds (h_le_8075 : MeasureParameterBounds κ ω g L m h k Y ℓ S G wd) {n q : ℕ}
    (hq : polynomial_scale_bound κ ω m ℓ S wd n q) (ι : Type) [Fintype ι] [DecidableEq ι] :
    EncodingSizeBounds ω S n (fun _ : ι => q) ∧ ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n * S ^ 40 ≤ q := by
  have hS : (100 : ℝ) ≤ S := h_le_8075.ultrafilter_scale_of_bounds.1
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) h_le_8075.m_ge
  have h_loc_18223 := scale_pow_le_width h_le_8075
  have hX : S ^ 11 ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by
    have : S ^ 10 ≤ 4 * ((m : ℝ) ^ 2 * wd) := by
      have h_loc_20383 : 0 < wd := lt_of_lt_of_le (by positivity) h_loc_18223
      have : wd ≤ (m : ℝ) ^ 2 * wd := le_mul_of_one_le_left h_loc_20383.le (one_le_pow₀ hm1)
      linarith
    calc S ^ 11 = S ^ 10 * S := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this (by linarith)
  have hX1 : (1 : ℝ) ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := le_trans (one_le_pow₀ (by linarith)) hX
  have h_loc_3096 : 8 * S ^ 40 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ := by
    have hlo_156 : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ 10 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ :=
      pow_le_pow_right₀ hX1 h_le_8075.kappa_bound
    have h_loc_5274 : (S ^ 11) ^ 10 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ 10 :=
      pow_le_pow_left₀ (by positivity) hX 10
    have h_le_7608 : (8 : ℝ) ≤ S ^ 70 := le_trans (by norm_num) (le_trans hS (le_self_pow₀ (by linarith) (by norm_num)))
    have : 8 * S ^ 40 ≤ (S ^ 11) ^ 10 := by
      rw [← pow_mul]
      calc 8 * S ^ 40 ≤ S ^ 70 * S ^ 40 := mul_le_mul_of_nonneg_right h_le_7608 (by positivity)
        _ = S ^ 110 := by ring
    linarith
  have hℓ : ℓ ≤ m := by
    have h1 : (1 : ℝ) ≤ 200 * ℓ := by linarith [h_le_8075.log_bound_3]
    have : 200 * ℓ ≤ (200 * ℓ) ^ κ := le_self_pow₀ h1 (by linarith [h_le_8075.kappa_bound] : κ ≠ 0)
    linarith [h_le_8075.log_sum_identity, h_le_8075.log_bound_3]
  have exh_100 : Real.log q ≤ S := by
    have h3 : (m : ℝ) * ℓ ^ 2 ≤ (m : ℝ) ^ 3 := by
      have : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith [h_le_8075.log_bound_3]) hℓ 2
      nlinarith
    have h4 : (m : ℝ) ^ 3 ≤ (m : ℝ) ^ (40 * κ) := pow_le_pow_right₀ hm1 (by linarith [h_le_8075.kappa_bound])
    linarith [hq.2, h_le_8075.bound_refl]
  have hP : ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n * S ^ 40 ≤ q := by
    intro P hP
    have := hq.1 P hP
    have h_mem_1963 : (0 : ℝ) ≤ (P : ℝ) ^ n := by positivity
    nlinarith
  refine ⟨fun _ => ⟨exh_100, fun P hP' => ?_⟩, hP⟩
  have h_loc_9582 := hP P hP'
  have h_mem_1963 : (0 : ℝ) ≤ (P : ℝ) ^ n := by positivity
  have h_le_7443 : S ^ 20 ≤ S ^ 40 := pow_le_pow_right₀ (by linarith) (by norm_num)
  show 4 * (P : ℝ) ^ n * S ^ 20 ≤ q
  have : 4 * (P : ℝ) ^ n * S ^ 20 ≤ 8 * (P : ℝ) ^ n * S ^ 40 := by
    have : (0 : ℝ) ≤ S ^ 20 := by positivity
    nlinarith
  linarith

theorem polynomial_scale_bound_mono (h_le_8075 : MeasureParameterBounds κ ω g L m h k Y ℓ S G wd) {κ' n q : ℕ} (hκ : κ' ≤ κ)
    (hq : polynomial_scale_bound κ ω m ℓ S wd n q) : polynomial_scale_bound κ' ω m ℓ S wd n q := by
  have hS : (100 : ℝ) ≤ S := h_le_8075.ultrafilter_scale_of_bounds.1
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) h_le_8075.m_ge
  have h_loc_18223 := scale_pow_le_width h_le_8075
  have hX1 : (1 : ℝ) ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by
    have h1 : (1 : ℝ) ≤ wd := le_trans (one_le_pow₀ (by linarith)) h_loc_18223
    have h2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm1
    have : (1 : ℝ) ≤ (m : ℝ) ^ 2 * wd := one_le_mul_of_one_le_of_one_le h2 h1
    nlinarith
  refine ⟨fun P hP => le_trans ?_ (hq.1 P hP), hq.2⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX1 hκ) (by positivity)

theorem polynomial_scale_bound_one (h_le_8075 : MeasureParameterBounds κ ω g L m h k Y ℓ S G wd) {q : ℕ}
    (hq : polynomial_scale_bound κ ω m ℓ S wd (2 * m) q) : polynomial_scale_bound κ ω m ℓ S wd 1 q := by
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) h_le_8075.m_ge
  have hm : 1 ≤ 2 * m := by
    have : 1 ≤ m := by exact_mod_cast hm1
    omega
  have hS : (100 : ℝ) ≤ S := h_le_8075.ultrafilter_scale_of_bounds.1
  have h_loc_20383 : 0 < wd := lt_of_lt_of_le (by positivity) (scale_pow_le_width h_le_8075)
  refine ⟨fun P hP => le_trans ?_ (hq.1 P hP), hq.2⟩
  have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (le_trans (by norm_num) (ω.seven_le_mem P hP))
  exact mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_right₀ hP1 hm)
    (pow_nonneg (by positivity) _)

theorem dyadic_scale_smallness (h_le_8075 : MeasureParameterBounds κ ω g L m h k Y ℓ S G wd) {e : ℝ} (he0 : 0 ≤ e)
    (he : e ≤ ((m : ℝ) ^ 30)⁻¹) :
    (2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S ≤ 1 ∧ ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 38)⁻¹ + 1 / S ≤ 1 ∧
      (2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S + ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S) +
        (((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 38)⁻¹ + 1 / S) + 3 / S ≤ 1 ∧
      (2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S + ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S) +
        (((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 38)⁻¹ + 1 / S) + 4 / S ≤ 1 ∧
      ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2 + 10 ^ 4 * (((2 : ℝ) ^ h) ^ 2) ^ 2 *
        ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S + ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S) +
          (((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 38)⁻¹ + 1 / S) + 4 / S + e) * (2 * m * ℓ) ≤
        (((m : ℝ) ^ 2)⁻¹) ^ 2 * ((2 : ℝ) ^ h) ^ 2 := by
  have hx : (10 : ℝ) ^ 6 ≤ m := h_le_8075.m_ge
  have hx0 : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) hx
  have hx1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hx
  have h_ne_zero_861 : (0 : ℝ) ≤ 2 ^ h := by positivity
  have hA := h_le_8075.generated_subring_le
  have h_loc_23704 : (m : ℝ) ^ 30 ≤ S := le_trans (pow_le_pow_right₀ hx1 (by linarith [h_le_8075.kappa_bound])) h_le_8075.bound_refl
  have hℓ : ℓ ≤ m := by
    have h1 : (1 : ℝ) ≤ 200 * ℓ := by linarith [h_le_8075.log_bound_3]
    have : 200 * ℓ ≤ (200 * ℓ) ^ κ := le_self_pow₀ h1 (by linarith [h_le_8075.kappa_bound] : κ ≠ 0)
    linarith [h_le_8075.log_sum_identity, h_le_8075.log_bound_3]
  have h_ne_zero_134 : 0 ≤ ℓ := by linarith [h_le_8075.log_bound_3]
  set U : ℝ := ((m : ℝ) ^ 24)⁻¹ with hU
  have h_loc_10578 : 0 ≤ U := by positivity
  have shifted_commutator_sandwich_eq_zero : (2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ ≤ 2 * U := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    calc (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6 := hA
      _ = 2 * U * (m : ℝ) ^ 30 := by rw [hU]; field_simp
  have hA2 : ((2 : ℝ) ^ h) ^ 2 ≤ 4 * (m : ℝ) ^ 12 := by
    calc ((2 : ℝ) ^ h) ^ 2 ≤ (2 * (m : ℝ) ^ 6) ^ 2 := pow_le_pow_left₀ h_ne_zero_861 hA 2
      _ = 4 * (m : ℝ) ^ 12 := by ring
  have mul_106 : ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 38)⁻¹ ≤ 4 * U := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    calc ((2 : ℝ) ^ h) ^ 2 ≤ 4 * (m : ℝ) ^ 12 := hA2
      _ ≤ 4 * (m : ℝ) ^ 14 := by
        have : (m : ℝ) ^ 12 ≤ (m : ℝ) ^ 14 := pow_le_pow_right₀ hx1 (by norm_num)
        linarith
      _ = 4 * U * (m : ℝ) ^ 38 := by rw [hU]; field_simp
  have h_loc_9661 : ((m : ℝ) ^ 30)⁻¹ ≤ U := by
    rw [hU]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hx1 (by norm_num))
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : 1 / S ≤ U := by
    rw [one_div]
    exact le_trans (inv_anti₀ (by positivity) h_loc_23704) h_loc_9661
  have hS0 : 0 ≤ 1 / S := by
    have : (0 : ℝ) < S := lt_of_lt_of_le (by positivity) h_loc_23704
    positivity
  have h_loc_11046 : U ≤ 1 / 100 := by
    rw [hU, inv_le_comm₀ (by positivity) (by norm_num)]
    calc ((1 : ℝ) / 100)⁻¹ = 100 := by norm_num
      _ ≤ (m : ℝ) := by linarith
      _ ≤ (m : ℝ) ^ 24 := le_self_pow₀ hx1 (by norm_num)
  have ha0 : 0 ≤ (2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ := by positivity
  have analytic_polynomial_condition_of_special_linear : 0 ≤ ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 38)⁻¹ := by positivity
  have h_loc_20295 : 3 / S = 3 * (1 / S) := by ring
  have h_le_2782 : 4 / S = 4 * (1 / S) := by ring
  refine ⟨by linarith, by linarith, by rw [h_loc_20295]; linarith, by rw [h_le_2782]; linarith, ?_⟩
  set E := (2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S + ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S) +
          (((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 38)⁻¹ + 1 / S) + 4 / S + e with hE
  have h_loc_24199 : E ≤ 16 * U := by
    have : 4 / S = 4 * (1 / S) := by ring
    rw [hE, this]; linarith
  have h_loc_1940 : 0 ≤ E := by
    have : 4 / S = 4 * (1 / S) := by ring
    rw [hE, this]; linarith
  have h_loc_8439 : 0 ≤ 2 * (m : ℝ) * ℓ := by positivity
  have hz : 2 * (m : ℝ) * ℓ ≤ 2 * (m : ℝ) * m := mul_le_mul_of_nonneg_left hℓ (by positivity)
  have hB0 : 0 ≤ ((2 : ℝ) ^ h) ^ 2 := by positivity
  have step : 10 ^ 4 * (((2 : ℝ) ^ h) ^ 2) ^ 2 * E * (2 * m * ℓ) ≤
      10 ^ 4 * (((2 : ℝ) ^ h) ^ 2 * (4 * (m : ℝ) ^ 12)) * (16 * U) * (2 * m * m) := by
    have h1 : (((2 : ℝ) ^ h) ^ 2) ^ 2 ≤ ((2 : ℝ) ^ h) ^ 2 * (4 * (m : ℝ) ^ 12) := by
      rw [sq]; exact mul_le_mul_of_nonneg_left hA2 hB0
    have h2 := mul_le_mul h1 h_loc_24199 h_loc_1940 (by positivity)
    have h3 := mul_le_mul h2 hz h_loc_8439 (by positivity)
    nlinarith
  have h_le_4222 : 10 ^ 4 * (((2 : ℝ) ^ h) ^ 2 * (4 * (m : ℝ) ^ 12)) * (16 * U) * (2 * m * m) =
      ((2 : ℝ) ^ h) ^ 2 * (1280000 * ((m : ℝ) ^ 10)⁻¹) := by
    rw [hU]; field_simp; norm_num
  have h_loc_20933 : 2560000 * ((m : ℝ) ^ 10)⁻¹ ≤ ((m : ℝ) ^ 4)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have : (2560000 : ℝ) ≤ (m : ℝ) ^ 6 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hx 6)
    calc (2560000 : ℝ) ≤ (m : ℝ) ^ 6 := this
      _ = ((m : ℝ) ^ 4)⁻¹ * (m : ℝ) ^ 10 := by field_simp
  have hsq : (((m : ℝ) ^ 2)⁻¹) ^ 2 = ((m : ℝ) ^ 4)⁻¹ := by rw [inv_pow, ← pow_mul]
  rw [hsq]
  have : ((2 : ℝ) ^ h) ^ 2 * (1280000 * ((m : ℝ) ^ 10)⁻¹) ≤ ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2 := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) hB0
  nlinarith

theorem dyadic_polynomial_error_bound (h_le_8075 : MeasureParameterBounds κ ω g L m h k Y ℓ S G wd) :
    (2 : ℝ) ^ h * ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) + S ^ 31 +
        ((2 : ℝ) ^ h * ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) + S ^ 31) +
        (((2 : ℝ) ^ h) ^ 2 * (m * wd) + S ^ 31) + 3 * S ^ 30 ≤ G ∧
      (2 : ℝ) ^ h * ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) + S ^ 31 +
        ((2 : ℝ) ^ h * ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) + S ^ 31) +
        (((2 : ℝ) ^ h) ^ 2 * (m * wd) + S ^ 31) + S ^ 31 ≤
        ((2 : ℝ) ^ h) ^ 2 * m * (m * wd) * (200 * ℓ) ^ (κ + 3) ∧
      (((2 : ℝ) ^ h) ^ 2 * m * (m * wd) * (200 * ℓ) ^ (κ + 3)) ^ 2 ≤ ω.Λ := by
  have hS : (100 : ℝ) ≤ S := h_le_8075.ultrafilter_scale_of_bounds.1
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) h_le_8075.m_ge
  have h_le_7570 : (1 : ℝ) ≤ 200 * ℓ := by linarith [h_le_8075.log_bound_3]
  have hκ := h_le_8075.kappa_bound
  have h_loc_306 : 1 ≤ g.finite_ball_bound L := by
    unfold FiniteSetWithZeroAndFinset.finite_ball_bound
    exact Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.inv_sq_pos.le)
  have hk : S ^ 10 ≤ (k : ℝ) := le_trans (pow_le_pow_right₀ (by linarith) hκ) h_le_8075.scale_pow_le_current_index_1
  have val_151 : (1 : ℝ) ≤ k := le_trans (one_le_pow₀ (by linarith)) hk
  have h_mem_802 : S ^ 11 ≤ (k : ℝ) * S := by
    calc S ^ 11 = S ^ 10 * S := by ring
      _ ≤ (k : ℝ) * S := mul_le_mul_of_nonneg_right hk (by linarith)
  have h_loc_23756 : (1 : ℝ) ≤ (k : ℝ) * S := le_trans (one_le_pow₀ (by linarith)) h_mem_802
  have hβ : S ^ 31 ≤ g.β := by
    have h1 : (S ^ 11) ^ 10 ≤ ((k : ℝ) * S) ^ 10 := pow_le_pow_left₀ (by positivity) h_mem_802 10
    have h2 : ((k : ℝ) * S) ^ 10 ≤ ((k : ℝ) * S) ^ κ := pow_le_pow_right₀ h_loc_23756 hκ
    have h3 : ((k : ℝ) * S) ^ κ ≤ (k : ℝ) * ((k : ℝ) * S) ^ κ :=
      le_mul_of_one_le_left (by positivity) val_151
    have h4 : S ^ 31 ≤ (S ^ 11) ^ 10 := by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith [h_le_8075.log_scale_condition_1]
  have h_le_1699 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ (by linarith)) hβ
  have hj : g.β ≤ g.ball_scale_bound L := by
    unfold FiniteSetWithZeroAndFinset.ball_scale_bound
    exact le_mul_of_one_le_right g.beta_condition.le h_loc_306
  have hj1 : (1 : ℝ) ≤ g.ball_scale_bound L := le_trans h_le_1699 hj
  have h_loc_11716 : g.ball_scale_bound L ≤ wd := le_trans
    (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hm1)) h_le_8075.half_le_step
  have h_le_3931 : S ^ 31 ≤ wd := by linarith
  have h_loc_16581 : (1 : ℝ) ≤ wd := by linarith
  have h_loc_1187 : (m : ℝ) ^ 12 ≤ wd := by
    have h1 : (m : ℝ) ^ 12 ≤ (m : ℝ) ^ (40 * κ + 2) := pow_le_pow_right₀ hm1 (by omega)
    have h2 : (m : ℝ) ^ (40 * κ + 2) ≤ g.ball_scale_bound L * (m : ℝ) ^ (40 * κ + 2) :=
      le_mul_of_one_le_left (by positivity) hj1
    linarith [h_le_8075.half_le_step]
  have hA1 : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  have hA2 : ((2 : ℝ) ^ h) ^ 2 ≤ 4 * (m : ℝ) ^ 12 := by
    have := pow_le_pow_left₀ (by positivity) h_le_8075.generated_subring_le 2
    calc ((2 : ℝ) ^ h) ^ 2 ≤ (2 * (m : ℝ) ^ 6) ^ 2 := this
      _ = 4 * (m : ℝ) ^ 12 := by ring
  have hP1 : (1 : ℝ) ≤ (200 * ℓ) ^ κ := one_le_pow₀ h_le_7570
  have h_loc_542 : (200 * ℓ) ^ κ ≤ (m : ℝ) := h_le_8075.log_sum_identity
  have hc3 : (11 : ℝ) ≤ (200 * ℓ) ^ 3 := by
    have h4 : (40000 : ℝ) ≤ 200 * ℓ := by linarith [h_le_8075.log_bound_3]
    have h5 := pow_le_pow_left₀ (by norm_num) h4 3
    norm_num at h5
    linarith
  set A : ℝ := (2 : ℝ) ^ h with h_arg_14139
  set M : ℝ := (m : ℝ) * wd with h_arg_5284
  set CoordinateComplexityBounds : ℝ := (200 * ℓ) ^ κ with h_arg_11810
  have hM1 : wd ≤ M := le_mul_of_one_le_left (by linarith) hm1
  have h_loc_24386 : 0 ≤ A ^ 2 * m * M * CoordinateComplexityBounds := by positivity
  have hX1 : A * (A * m * M * CoordinateComplexityBounds) = A ^ 2 * m * M * CoordinateComplexityBounds := by ring
  have h_le_7900 : A * (A * (5 * (m * M) * CoordinateComplexityBounds)) = 5 * (A ^ 2 * m * M * CoordinateComplexityBounds) := by ring
  have h_loc_19757 : (1 : ℝ) ≤ m * CoordinateComplexityBounds := one_le_mul_of_one_le_of_one_le hm1 hP1
  have h_loc_24485 : (1 : ℝ) ≤ A ^ 2 := one_le_pow₀ hA1
  have h_mem_1466 : A ^ 2 * M ≤ A ^ 2 * m * M * CoordinateComplexityBounds := by
    have : A ^ 2 * m * M * CoordinateComplexityBounds = A ^ 2 * M * (m * CoordinateComplexityBounds) := by ring
    rw [this]; exact le_mul_of_one_le_right (by positivity) h_loc_19757
  have analytic_differentiability_14 : M ≤ A ^ 2 * m * M * CoordinateComplexityBounds := le_trans (le_mul_of_one_le_left (by positivity) h_loc_24485) h_mem_1466
  have h_loc_17227 : S ^ 31 ≤ A ^ 2 * m * M * CoordinateComplexityBounds := by linarith
  have hXm : A ^ 2 * m * M * CoordinateComplexityBounds ≤ 4 * (m : ℝ) ^ 15 * wd := by
    have h1 : A ^ 2 * m * M * CoordinateComplexityBounds ≤ (4 * (m : ℝ) ^ 12) * m * M * m := by
      have hmM : (0 : ℝ) ≤ m * M := by positivity
      calc A ^ 2 * m * M * CoordinateComplexityBounds = A ^ 2 * (m * M) * CoordinateComplexityBounds := by ring
        _ ≤ (4 * (m : ℝ) ^ 12) * (m * M) * m := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hA2 hmM)       h_loc_542 (by positivity) (by positivity)
        _ = (4 * (m : ℝ) ^ 12) * m * M * m := by ring
    calc A ^ 2 * m * M * CoordinateComplexityBounds ≤ (4 * (m : ℝ) ^ 12) * m * M * m := h1
      _ = 4 * (m : ℝ) ^ 15 * wd := by rw [h_arg_5284]; ring
  have h_loc_15211 : (200 * ℓ) ^ (κ + 3) = CoordinateComplexityBounds * (200 * ℓ) ^ 3 := by rw [h_arg_11810, pow_add]
  refine ⟨?_, ?_, ?_⟩
  ·
    have continuous_matrix_eq : 256 * (m : ℝ) ^ 15 * wd ≤ G := by
      have h_le_4175 : (m : ℝ) ^ 7 ≤ wd ^ 3 := by
        have : wd ≤ wd ^ 3 := le_self_pow₀ h_loc_16581 (by norm_num)
        have : (m : ℝ) ^ 7 ≤ (m : ℝ) ^ 12 := pow_le_pow_right₀ hm1 (by norm_num)
        linarith
      have : 256 * (m : ℝ) ^ 15 * wd ≤ (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 := by
        have e : (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 = 256 * (m : ℝ) ^ 8 * wd * wd ^ 3 := by ring
        rw [e]
        have e2 : 256 * (m : ℝ) ^ 15 * wd = 256 * (m : ℝ) ^ 8 * wd * (m : ℝ) ^ 7 := by ring
        rw [e2]
        exact mul_le_mul_of_nonneg_left h_le_4175 (by positivity)
      linarith [h_le_8075.fourth_pow_le_power]
    have differential_eq : 12 * S ^ 31 ≤ G := by
      have h_loc_4145 : (12 : ℝ) ≤ S ^ 19 := le_trans (by norm_num) (le_trans hS (le_self_pow₀ (by linarith) (by norm_num)))
      have : 12 * S ^ 31 ≤ S ^ 50 := by
        calc 12 * S ^ 31 ≤ S ^ 19 * S ^ 31 := mul_le_mul_of_nonneg_right h_loc_4145 (by positivity)
          _ = S ^ 50 := by ring
      linarith [h_le_8075.ultrafilter_scale_of_bounds.2.1]
    have h_le_2541 : S ^ 30 ≤ S ^ 31 := pow_le_pow_right₀ (by linarith) (by norm_num)
    rw [hX1, h_le_7900]
    nlinarith
  ·
    rw [hX1, h_le_7900, h_loc_15211]
    have : 11 * (A ^ 2 * m * M * CoordinateComplexityBounds) ≤ A ^ 2 * m * M * (CoordinateComplexityBounds * (200 * ℓ) ^ 3) := by
      have e : A ^ 2 * m * M * (CoordinateComplexityBounds * (200 * ℓ) ^ 3) = (A ^ 2 * m * M * CoordinateComplexityBounds) * (200 * ℓ) ^ 3 := by ring
      rw [e, mul_comm 11]
      exact mul_le_mul_of_nonneg_left hc3 h_loc_24386
    linarith
  ·
    have h_le_4497 : (200 * ℓ) ^ (κ + 3) ≤ (m : ℝ) ^ 2 := by
      have h1 : (200 * ℓ) ^ (κ + 3) ≤ (200 * ℓ) ^ (κ + κ) := pow_le_pow_right₀ h_le_7570 (by omega)
      have h2 : (200 * ℓ) ^ (κ + κ) = CoordinateComplexityBounds * CoordinateComplexityBounds := by rw [h_arg_11810, pow_add]
      have h3 : CoordinateComplexityBounds * CoordinateComplexityBounds ≤ (m : ℝ) * m := mul_le_mul h_loc_542 h_loc_542 (by positivity) (by positivity)
      nlinarith
    have hpr : A ^ 2 * m * M * (200 * ℓ) ^ (κ + 3) ≤ 4 * (m : ℝ) ^ 16 * wd := by
      calc A ^ 2 * m * M * (200 * ℓ) ^ (κ + 3) ≤ (4 * (m : ℝ) ^ 12) * m * M * (m : ℝ) ^ 2 := by
            apply mul_le_mul _ h_le_4497 (by positivity) (by positivity)
            have hmM : (0 : ℝ) ≤ m * M := by positivity
            calc A ^ 2 * m * M = A ^ 2 * (m * M) := by ring
              _ ≤ (4 * (m : ℝ) ^ 12) * (m * M) := mul_le_mul_of_nonneg_right hA2 hmM
              _ = (4 * (m : ℝ) ^ 12) * m * M := by ring
        _ = 4 * (m : ℝ) ^ 16 * wd := by rw [h_arg_5284]; ring
    have hne_102 : 0 ≤ A ^ 2 * m * M * (200 * ℓ) ^ (κ + 3) := by positivity
    have hsq : (A ^ 2 * m * M * (200 * ℓ) ^ (κ + 3)) ^ 2 ≤ 16 * (m : ℝ) ^ 32 * wd ^ 2 := by
      calc (A ^ 2 * m * M * (200 * ℓ) ^ (κ + 3)) ^ 2 ≤ (4 * (m : ℝ) ^ 16 * wd) ^ 2 :=
            pow_le_pow_left₀ hne_102 hpr 2
        _ = 16 * (m : ℝ) ^ 32 * wd ^ 2 := by ring
    have map_zeta_ratio : (1 : ℝ) ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by
      have : (1 : ℝ) ≤ (m : ℝ) ^ 2 * wd := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1) h_loc_16581
      nlinarith
    have int_109 : 16 * (m : ℝ) ^ 32 * wd ^ 2 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ 10 := by
      have h_loc_14296 : (m : ℝ) ^ 12 ≤ wd ^ 8 := le_trans h_loc_1187 (le_self_pow₀ h_loc_16581 (by norm_num))
      have h_le_5725 : (1 : ℝ) ≤ S ^ 10 := one_le_pow₀ (by linarith)
      have e : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ 10 = 4 ^ 10 * ((m : ℝ) ^ 20 * wd ^ 2) * wd ^ 8 * S ^ 10 := by ring
      rw [e]
      have e2 : 16 * (m : ℝ) ^ 32 * wd ^ 2 = 16 * ((m : ℝ) ^ 20 * wd ^ 2) * (m : ℝ) ^ 12 * 1 := by ring
      rw [e2]
      have hb : (0 : ℝ) ≤ (m : ℝ) ^ 20 * wd ^ 2 := by positivity
      apply mul_le_mul _ h_le_5725 (by norm_num) (by positivity)
      apply mul_le_mul _ h_loc_14296 (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (by norm_num) hb
    have h_le_1571 : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ 10 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ :=
      pow_le_pow_right₀ map_zeta_ratio hκ
    linarith [h_le_8075.log_parameter_le]

end PrimeMatrixArithmetic

end ArithmeticAverages
end com_125
