module
public import P.FiniteBallScaleParameters_M17391
public import P.ScaleFactor_M09715
public import P.SumLogBlockBoundsLe_M38359
public import P.ValuationBoundNearUnity_M34558

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open com_125.ValuativeRankOneBounds

structure MeasureParameterBounds (κ : ℕ) (ω : indexed_polynomial_family_parameter_condition) (g : FiniteSetWithZeroAndFinset) (L m h k Y : ℕ) (ℓ S G wd : ℝ) : Prop where
  ultrafilter_scale_of_bounds : UltrafilterScale ω S G
  m_ge : (10 : ℝ) ^ 6 ≤ m
  log_bound_3 : 200 ≤ ℓ
  log_sum_identity : (200 * ℓ) ^ κ ≤ m
  kappa_bound : 10 ≤ κ
  bound_refl : (m : ℝ) ^ (40 * κ) ≤ S
  log_estimate_5 : Real.log S ≤ ℓ
  logarithmic_upper_bound : Real.log G ≤ ℓ
  log_prime_pow_le_sq : ∀ P ∈ ω.S, Real.log P ≤ ℓ
  thin : ω.complex_realization_condition Y (S ^ κ)⁻¹
  scale_le : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ ≤ Y
  log_parameter_le : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ ≤ ω.Λ
  fourth_pow_le_power : (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 ≤ G
  finite_sum_log_bound : (S * g.finite_ball_bound L) ^ κ ≤ g.β
  scale_pow_le_current_index_1 : S ^ κ ≤ k
  log_size_condition : 2 * (m * wd) ≤ k * g.ball_scale_bound L
  logarithmic_bound_2 : 8 * (k : ℝ) * (m : ℝ) ^ 2 ≤ g.finite_ball_bound L
  log_sum_identity_1 : 6 * ((m : ℝ) ^ 2 * wd) ≤ g.finite_ball_bound L * g.ball_scale_bound L
  log_scale_condition_1 : (k : ℝ) * ((k : ℝ) * S) ^ κ ≤ g.β
  half_le_step : g.ball_scale_bound L * (m : ℝ) ^ (40 * κ + 2) ≤ wd
  top_le : 4 * ((m : ℝ) ^ 2 * wd) ≤ g.β * Real.exp (g.K * g.η)
  scale_eq_4 : g.η ≤ ((m : ℝ) ^ 40)⁻¹
  le_auxiliary_bound : (m : ℝ) ^ 6 ≤ 2 ^ h
  generated_subring_le : (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6
  length_pos_1 : 1 ≤ L

theorem MeasureParameterBounds.mono {κ κ' : ℕ} {ω : indexed_polynomial_family_parameter_condition} {g : FiniteSetWithZeroAndFinset} {L m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : MeasureParameterBounds κ' ω g L m h k Y ℓ S G wd) (hκ : 10 ≤ κ) (hκκ' : κ ≤ κ') :
    MeasureParameterBounds κ ω g L m h k Y ℓ S G wd := by
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have hS1 : (1 : ℝ) ≤ S := le_trans (one_le_pow₀ hm1) hR.bound_refl
  have hpr : (1 : ℝ) ≤ g.finite_ball_bound L := by
    unfold FiniteSetWithZeroAndFinset.finite_ball_bound
    exact Real.one_le_exp (by have := g.inv_sq_pos; positivity)
  have val_151 : (1 : ℝ) ≤ k := le_trans (one_le_pow₀ hS1) hR.scale_pow_le_current_index_1
  have h_le_1699 : (1 : ℝ) ≤ g.β :=
    le_trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hS1 hpr)) hR.finite_sum_log_bound
  have hj1 : (1 : ℝ) ≤ g.ball_scale_bound L := by
    unfold FiniteSetWithZeroAndFinset.ball_scale_bound
    exact one_le_mul_of_one_le_of_one_le h_le_1699 hpr
  have h_loc_16581 : (1 : ℝ) ≤ wd :=
    le_trans (one_le_mul_of_one_le_of_one_le hj1 (one_le_pow₀ hm1)) hR.half_le_step
  have hb1 : (1 : ℝ) ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by
    have : (1 : ℝ) ≤ (m : ℝ) ^ 2 * wd := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1) h_loc_16581
    nlinarith
  have hℓ : (1 : ℝ) ≤ 200 * ℓ := by linarith [hR.log_bound_3]
  have hsk : S ^ κ ≤ S ^ κ' := pow_le_pow_right₀ hS1 hκκ'
  have h_lt_1189 : 0 < S ^ κ := by positivity
  have h_loc_5707 := hR.thin
  unfold indexed_polynomial_family_parameter_condition.complex_realization_condition at h_loc_5707
  refine
    { ultrafilter_scale_of_bounds := hR.ultrafilter_scale_of_bounds
      m_ge := hR.m_ge
      log_bound_3 := hR.log_bound_3
      log_sum_identity := (pow_le_pow_right₀ hℓ hκκ').trans hR.log_sum_identity
      kappa_bound := hκ
      bound_refl := (pow_le_pow_right₀ hm1 (by omega)).trans hR.bound_refl
      log_estimate_5 := hR.log_estimate_5
      logarithmic_upper_bound := hR.logarithmic_upper_bound
      log_prime_pow_le_sq := hR.log_prime_pow_le_sq
      thin := ?_
      scale_le := (pow_le_pow_right₀ hb1 hκκ').trans hR.scale_le
      log_parameter_le := (pow_le_pow_right₀ hb1 hκκ').trans hR.log_parameter_le
      fourth_pow_le_power := hR.fourth_pow_le_power
      finite_sum_log_bound := (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hS1 hpr) hκκ').trans hR.finite_sum_log_bound
      scale_pow_le_current_index_1 := hsk.trans hR.scale_pow_le_current_index_1
      log_size_condition := hR.log_size_condition
      logarithmic_bound_2 := hR.logarithmic_bound_2
      log_sum_identity_1 := hR.log_sum_identity_1
      log_scale_condition_1 := (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le val_151 hS1) hκκ') (by positivity)).trans
        hR.log_scale_condition_1
      half_le_step := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm1 (by omega))
        (by linarith)).trans hR.half_le_step
      top_le := hR.top_le
      scale_eq_4 := hR.scale_eq_4
      le_auxiliary_bound := hR.le_auxiliary_bound
      generated_subring_le := hR.generated_subring_le
      length_pos_1 := hR.length_pos_1 }
  unfold indexed_polynomial_family_parameter_condition.complex_realization_condition
  intro P hP
  obtain ⟨h1, h2⟩ := h_loc_5707 P hP
  refine ⟨h1, h2.trans ?_⟩
  gcongr

def polynomial_scale_bound (κ : ℕ) (ω : indexed_polynomial_family_parameter_condition) (m : ℕ) (ℓ S wd : ℝ) (n q : ℕ) : Prop :=
  (∀ P ∈ ω.S, (P : ℝ) ^ n * (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ ≤ q) ∧ Real.log q ≤ m * ℓ ^ 2

def weighted_radius_bound (m : ℕ) (wd r : ℝ) (B : ℕ) : ℝ :=
  add_five_div_add_one B * finite_measure_bound_3 (measure_index_bound m) * r * wd / (2 * B)

def indexed_weight (m k : ℕ) (wd r μ : ℝ) (i : ℕ) : ℝ :=
  ∑ B ∈ Finset.Icc 2 (measure_index_bound m), Real.log (1 + 1 / (B : ℝ)) * (8 * measure_bound B) * add_five_div_add_one B *
    RealMeasure_1.exists_uniform_auxiliary_parameters (scale_factor k (weighted_radius_bound m wd r B) μ) (1 / (2 * ((B : ℝ) + 5))) (valuation_bound_near_unity B) i

end com_125
