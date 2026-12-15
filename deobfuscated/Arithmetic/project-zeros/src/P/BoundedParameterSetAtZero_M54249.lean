module

public import P.NegMulErrorBound_M48366
public import P.BoxConeOfObservable_M48550
import P.EventFunctionalMono_M01722

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {w : com_125.FlatUltrafilterModel}

namespace FiniteMeasureSum_3

theorem bounded_parameter_of_observable_relation {Γ Δ : Type} {Y : characteristic_locus → Γ} {Z : characteristic_locus → Δ} (h : observable_relation Y Z) {y : w.A.M.F} (hy : bou_100 Y y) :
    bou_100 Z y := by
  intro r hr
  apply hy r
  funext ω
  exact h _ _ (congrFun hr ω)

theorem bounded_parameter_set_at_zero {Γ : Type} (Z : characteristic_locus → Γ) : bou_100 Z (0 : w.A.M.F) := fun r _ => pri_109 r

theorem uniformization_weighted_bound (u v : w.A.M.F) : isi_100 (u ⊞₂ v) ≤ isi_100 u + isi_100 v := by
  have h := dist_translate_scaled_sum u v 0 0
  rw [box_zero_eq_top] at h
  exact h

theorem small (T e : ℝ) (hT : (10 : ℝ) ^ 5000 ≤ T) (he : e ≤ T ^ (-20 : ℝ)) :
    100 * e * T ≤ 1 ∧ 100 * e * T + 3 * √T / T ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) := by
  have pol_110 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have adj_101 : (0 : ℝ) < T := lt_of_lt_of_le one_pos pol_110
  set u := T ^ (1 / 6 : ℝ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos adj_101 _
  have h_loc_23024 : u ^ 6 = T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]
    norm_num
  have h_loc_4982 : 1000 ≤ u := by
    by_contra hlt
    push_neg at hlt
    have h1 : u ^ 6 < 1000 ^ 6 := pow_lt_pow_left₀ hlt hu0.le (by norm_num)
    have h_le_5742 : (1000 : ℝ) ^ 6 ≤ 10 ^ 5000 :=
      calc (1000 : ℝ) ^ 6 = 10 ^ 18 := by norm_num
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have abv_100 : (10 : ℝ) ^ 5000 ≤ u ^ 6 := h_loc_23024 ▸ hT
    exact absurd (h1.trans_le (h_le_5742.trans abv_100)) (lt_irrefl _)
  have hsq : √T = u ^ 3 := by
    rw [← h_loc_23024, show u ^ 6 = (u ^ 3) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have hlo_101 : T ^ (-((1 / 3 : ℝ) ^ 1)) = (u ^ 2)⁻¹ := by
    rw [show ((1 / 3 : ℝ)) ^ 1 = 1 / 3 by norm_num, Real.rpow_neg adj_101.le]
    congr 1
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]
    norm_num
  have lie_bracket_eq_zero_of_ne : T ^ (-20 : ℝ) = (u ^ 120)⁻¹ := by
    rw [Real.rpow_neg adj_101.le]
    congr 1
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]
    norm_num
  rw [lie_bracket_eq_zero_of_ne] at he
  rw [hlo_101, hsq, ← h_loc_23024]
  have hu1 : (1 : ℝ) ≤ u := le_trans (by norm_num) h_loc_4982
  have hlo_156 : u ^ 10 ≤ u ^ 120 := pow_le_pow_right₀ hu1 (by norm_num)
  have h_loc_102 : u ^ 6 * (1000 * u ^ 3) ≤ u ^ 120 := by
    have : u ^ 6 * (1000 * u ^ 3) ≤ u ^ 6 * (u * u ^ 3) := by gcongr
    nlinarith [show u ^ 6 * (u * u ^ 3) = u ^ 10 by ring]
  have hA : e * u ^ 6 ≤ (1000 * u ^ 3)⁻¹ := by
    calc e * u ^ 6 ≤ (u ^ 120)⁻¹ * u ^ 6 := by gcongr
      _ ≤ (1000 * u ^ 3)⁻¹ := by
        rw [inv_mul_eq_div, div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
        linarith
  have hB : 3 * u ^ 3 / u ^ 6 = 3 * (u ^ 3)⁻¹ := by
    field_simp
  have hC : (u ^ 3)⁻¹ ≤ (u ^ 2)⁻¹ / 1000 := by
    rw [div_eq_mul_inv, ← mul_inv, inv_le_inv₀ (by positivity) (by positivity)]
    nlinarith [pow_pos hu0 2]
  have hD : (1000 * u ^ 3)⁻¹ = (u ^ 3)⁻¹ / 1000 := by
    field_simp
  rw [hD] at hA
  have h2 : 0 ≤ (u ^ 2)⁻¹ := by positivity
  constructor
  · have : (u ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hu1)
    nlinarith
  · rw [hB]
    nlinarith

theorem coordinate_estimate_bound {T : ℝ} (h_loc_22210 : (100 : ℝ) ≤ T) : T ^ (1 / 1000 : ℝ) ≤ T / 2 := by
  have pol_110 : (1 : ℝ) ≤ T := le_trans (by norm_num) h_loc_22210
  have adj_101 : (0 : ℝ) < T := lt_of_lt_of_le one_pos pol_110
  have h1 : T ^ (1 / 1000 : ℝ) ≤ T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  rw [← Real.sqrt_eq_rpow] at h1
  have hs := Real.sq_sqrt adj_101.le
  have hs0 := Real.sqrt_nonneg T
  have h2 : 2 ≤ √T := by
    by_contra nor_101
    push_neg at nor_101
    have h4 := mul_lt_mul'' nor_101 nor_101 hs0 hs0
    have h5 : √T ^ 2 < 4 := by rw [sq]; linarith
    rw [hs] at h5
    linarith
  nlinarith [mul_nonneg hs0 (sub_nonneg.2 h2)]

theorem joint_fiber_pairing {κ : Type} [Fintype κ] {Γ : κ → Type} {h_loc_24608 : ∀ k, characteristic_locus → Γ k} (hX : joint_observable_condition h_loc_24608)
    {x x' : κ → w.A.M.F} (hx : ∀ k, x k ∈ parameter_fiber_set w.A (h_loc_24608 k)) (hx' : ∀ k, x' k ∈ parameter_fiber_set w.A (h_loc_24608 k)) :
    matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum Finset.univ x) (prime_power_fiber_scaling_finset_sum Finset.univ x') = ∑ k, matrix_family_bilinear_form (x k) (x' k) := by
  obtain ⟨-, -, hip, -⟩ := independent_box_cone_estimate (W := w.A.toNormalizedMeasureAction) (Z' := fun _ : characteristic_locus => ()) hX
    (ResidueSums.indep_const_of_loc (Loc.wei_100 hX.1)) (fun k => box_cone_of_observable w.A (h_loc_24608 k))
    (fun k y hy => ⟨mem_polar_cone_of_action_eq_zero hy.2, hy.1⟩) hx hx' (y := 0) (y' := 0) (bounded_parameter_set_at_zero (w := w) _) (bounded_parameter_set_at_zero (w := w) _)
  simpa using hip

theorem sqrt_nat_cast_le (N : ℕ) : √(N : ℝ) ≤ N := by
  rcases Nat.eq_zero_or_pos N with h | h
  · simp [h]
  · have h1 : (1 : ℝ) ≤ N := by exact_mod_cast h
    have hs := Real.sq_sqrt (le_trans zero_le_one h1)
    have hs0 := Real.sqrt_nonneg (N : ℝ)
    nlinarith

end FiniteMeasureSum_3

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition

