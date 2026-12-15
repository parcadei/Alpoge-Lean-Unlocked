module

public import P.ExistsUniformWeightPowerBound_M38826

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace com_125
open Ari_102 MetricCone Ari_102.PrimeLocalAnalysis

theorem ultrafilter_coordinate_approximation (w : FlatUltrafilterModel) (sc : RationalUltrascale) {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.InvariantPairApproximation sc (q α) (a α)) (X : ∀ α, characteristic_locus → ZMod (q α))
    (hX : siegel_uniformization_1 fun ω α => X α ω) : isi_100 (w.invariant_approximation_element J X) ≤ 2 * √sc.T * Fintype.card σ := by
  have hz : ∀ l : List σ, (l.map fun _ => (0 : w.A.M.F)).foldr (· ⊞₂ ·) 0 = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.map_cons, List.foldr_cons, ih]; exact zero_box_add_1 _
  have h0 : prime_power_fiber_scaling_finset_sum Finset.univ (fun _ : σ => (0 : w.A.M.F)) = 0 := by
    unfold prime_power_fiber_scaling_finset_sum
    exact hz _
  have hU : ∀ α, siegel_uniformization_1 (X α) := fun α => ((joint_iff_marginals_and_independence.mp hX).1 α)
  have hlip := dist_finset_sum_le_sum_dist_1 Finset.univ (fun α => (J α).Y (X α)) (fun _ => (0 : w.A.M.F))
  rw [h0] at hlip
  have hle : ∀ α ∈ Finset.univ, dist ((J α).Y (X α)) 0 ≤ 2 * √sc.T := fun α _ => FlatUltrafilterModel.InvariantPairApproximation.exists_uniform_weight_power_bound w (J α) (hU α)
  calc isi_100 (w.invariant_approximation_element J X) = dist (prime_power_fiber_scaling_finset_sum Finset.univ fun α => (J α).Y (X α)) 0 := rfl
    _ ≤ ∑ α, dist ((J α).Y (X α)) 0 := hlip
    _ ≤ ∑ _α : σ, 2 * √sc.T := Finset.sum_le_sum hle
    _ = 2 * √sc.T * Fintype.card σ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem large_scale_perturbation_bound {T N k z ε β ζ valuation_weight_1 δ : ℝ} (hT : 100 ≤ T) (val_151 : 1 ≤ k) (hk : k ≤ T)
    (h_loc_8439 : 0 ≤ z) (hz : z ≤ T) (hε0 : 0 ≤ ε) (hε : ε ≤ 1) (hN : T ^ 9 ≤ N) (hβ : N ≤ β)
    (prime_measure_eq_1 : 0 ≤ ζ) (hζ : ζ ≤ 2 * √T * k) (hs0 : 0 ≤ valuation_weight_1) (hδ : δ = 1 / (N * T ^ 5)) :
    N * k * β / (2 * T) + N * (ε * √k) * (10 * min valuation_weight_1 (β * T) * √(k * z)) +
        (√N * (ζ + ε * √k) + 16 * N ^ 2 * δ) * (10 * min valuation_weight_1 (β * T) * √(k * z)) ≤
      N * k * (β / T + 100 * ε * valuation_weight_1 * √z) := by
  have adj_101 : 0 < T := by linarith
  have pol_110 : 1 ≤ T := by linarith
  have matrix_comparison_of_local_data : 0 ≤ k := by linarith
  have h_le_889 : 1 ≤ T ^ 9 := one_le_pow₀ pol_110
  have hN1 : 1 ≤ N := le_trans h_le_889 hN
  have lie_103 : 0 < N := by linarith
  have h_ne_zero_1056 : 0 < β := by linarith
  have h_mem_2083 : 0 ≤ β * T := by positivity
  set m := min valuation_weight_1 (β * T) with hm
  have hm0 : 0 ≤ m := le_min hs0 h_mem_2083
  have hm1 : m ≤ valuation_weight_1 := min_le_left _ _
  have par_101 : m ≤ β * T := min_le_right _ _
  have h_loc_16895 : √(k * z) = √k * √z := Real.sqrt_mul matrix_comparison_of_local_data z
  have h_loc_23083 : √k * √k = k := Real.mul_self_sqrt matrix_comparison_of_local_data
  have h_le_569 : √(k * z) ≤ T := by
    rw [show T = √(T ^ 2) from (Real.sqrt_sq adj_101.le).symm]
    apply Real.sqrt_le_sqrt
    calc k * z ≤ T * T := mul_le_mul hk hz h_loc_8439 adj_101.le
      _ = T ^ 2 := by ring
  have h_loc_9000 : √N * √N = N := Real.mul_self_sqrt lie_103.le
  have h_le_7155 : 0 ≤ √N := Real.sqrt_nonneg N
  have h_loc_13112 : 1 ≤ √N := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hN1
  have h_le_7592 : √N ≤ N := by
    calc √N = √N * 1 := by ring
      _ ≤ √N * √N := by gcongr
      _ = N := h_loc_9000
  have h_le_2031 : 0 ≤ √T := Real.sqrt_nonneg T
  have h_loc_20439 : 0 ≤ √z := Real.sqrt_nonneg z
  have h_le_8504 : 0 ≤ √k := Real.sqrt_nonneg k
  have h_le_5008 : 0 ≤ √(k * z) := Real.sqrt_nonneg _
  have hlo_156 : 10 * m * √(k * z) ≤ 10 * (β * T) * T := by
    calc 10 * m * √(k * z) = 10 * (m * √(k * z)) := by ring
      _ ≤ 10 * ((β * T) * T) := by gcongr
      _ = 10 * (β * T) * T := by ring
  have h_le_6662 : 0 ≤ 10 * m * √(k * z) := by positivity
  have h_loc_10516 : 10000 ≤ T ^ 2 := by nlinarith
  have h_loc_15676 : 80 * √T * T ^ 3 ≤ √N := by
    rw [Real.le_sqrt (by positivity) lie_103.le]
    have hsq : (√T) ^ 2 = T := Real.sq_sqrt adj_101.le
    have h7 : (80 * √T * T ^ 3) ^ 2 = 6400 * T ^ 7 := by
      calc (80 * √T * T ^ 3) ^ 2 = 6400 * (√T) ^ 2 * T ^ 6 := by ring
        _ = 6400 * T ^ 7 := by rw [hsq]; ring
    rw [h7]
    have abv_100 : 6400 * T ^ 7 ≤ T ^ 9 := by
      calc 6400 * T ^ 7 ≤ T ^ 2 * T ^ 7 := by gcongr; linarith
        _ = T ^ 9 := by ring
    linarith
  have hA : N * (ε * √k) * (10 * m * √(k * z)) ≤ 10 * N * k * ε * valuation_weight_1 * √z := by
    rw [h_loc_16895]
    have e : N * (ε * √k) * (10 * m * (√k * √z)) = 10 * N * (√k * √k) * ε * m * √z := by ring
    rw [e, h_loc_23083]
    gcongr
  have hB : √N * (ε * √k) * (10 * m * √(k * z)) ≤ 10 * N * k * ε * valuation_weight_1 * √z := by
    rw [h_loc_16895]
    have e : √N * (ε * √k) * (10 * m * (√k * √z)) = 10 * √N * (√k * √k) * ε * m * √z := by ring
    rw [e, h_loc_23083]
    gcongr
  have hC : √N * ζ * (10 * m * √(k * z)) ≤ N * k * β / (4 * T) := by
    have h1 : √N * ζ * (10 * m * √(k * z)) ≤ √N * (2 * √T * k) * (10 * (β * T) * T) := by
      calc √N * ζ * (10 * m * √(k * z)) ≤ √N * (2 * √T * k) * (10 * m * √(k * z)) := by gcongr
        _ ≤ √N * (2 * √T * k) * (10 * (β * T) * T) := by gcongr
    have h2 : √N * (2 * √T * k) * (10 * (β * T) * T) * (4 * T) ≤ N * k * β := by
      have e : √N * (2 * √T * k) * (10 * (β * T) * T) * (4 * T) = (80 * √T * T ^ 3) * √N * (k * β) := by ring
      rw [e]
      have residue_matrix_finset_property : 0 ≤ k * β := by positivity
      calc (80 * √T * T ^ 3) * √N * (k * β) ≤ √N * √N * (k * β) := by gcongr
        _ = N * k * β := by rw [h_loc_9000]; ring
    rw [le_div_iff₀ (by positivity)]
    calc √N * ζ * (10 * m * √(k * z)) * (4 * T)
        ≤ √N * (2 * √T * k) * (10 * (β * T) * T) * (4 * T) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ N * k * β := h2
  have hD : 16 * N ^ 2 * δ * (10 * m * √(k * z)) ≤ N * k * β / (4 * T) := by
    rw [hδ]
    have continuous_matrix_eq_2 : 0 < T ^ 5 := by positivity
    have e1 : 16 * N ^ 2 * (1 / (N * T ^ 5)) = 16 * N / T ^ 5 := by field_simp <;> ring
    rw [e1]
    have h3 : 16 * N / T ^ 5 * (10 * m * √(k * z)) ≤ 16 * N / T ^ 5 * (10 * (β * T) * T) :=
      mul_le_mul_of_nonneg_left hlo_156 (by positivity)
    have h4 : 16 * N / T ^ 5 * (10 * (β * T) * T) ≤ N * k * β / (4 * T) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ continuous_matrix_eq_2 (by positivity)]
      have h_mem_1543 : T ^ 2 ≤ k * T ^ 2 := le_mul_of_one_le_left (by positivity) val_151
      have polynomial_relation_iff : 640 ≤ k * T ^ 2 := by linarith
      have h_le_2509 : 0 ≤ N * β * T ^ 3 := by positivity
      calc 16 * N * (10 * (β * T) * T) * (4 * T) = 640 * (N * β * T ^ 3) := by ring
        _ ≤ (k * T ^ 2) * (N * β * T ^ 3) := mul_le_mul_of_nonneg_right polynomial_relation_iff h_le_2509
        _ = N * k * β * T ^ 5 := by ring
    linarith
  have hsplit : (√N * (ζ + ε * √k) + 16 * N ^ 2 * δ) * (10 * m * √(k * z)) =
      √N * (ε * √k) * (10 * m * √(k * z)) + √N * ζ * (10 * m * √(k * z)) +
        16 * N ^ 2 * δ * (10 * m * √(k * z)) := by ring
  rw [hsplit]
  have hfin : N * k * β / (2 * T) + N * k * β / (4 * T) + N * k * β / (4 * T) = N * k * β / T := by
    field_simp <;> ring
  have hrhs : N * k * (β / T + 100 * ε * valuation_weight_1 * √z) = N * k * β / T + 100 * N * k * ε * valuation_weight_1 * √z := by
    ring
  have h_le_6587 : 0 ≤ 10 * N * k * ε * valuation_weight_1 * √z := by positivity
  rw [hrhs]
  linarith

theorem extension_set_product_bound {N R T β G k ε δ : ℝ} (hN : 1 ≤ N) (hR : 1 ≤ R) (hT : 100 ≤ T)
    (h_mem_1191 : Real.exp 1 ≤ β * G) (hk : 1 ≤ k) (hε0 : 0 ≤ ε) (hδ : δ = 1 / (N * T ^ 5)) :
    2 * (N * (R + 2)) ≤ (N * R * T) ^ 12 ∧
      N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / δ) ≤ (N * R * T) ^ 12 ∧
      N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / δ) ≤ (N * R * T * Real.log (β * G)) ^ 12 ∧
      √N * (ε * √k) + 4 * N * δ ≤ 2 * (ε + 1 / T) * √(k * N) := by
  have adj_101 : 0 < T := by linarith
  have lie_103 : 0 < N := by linarith
  have hlo_118 : 0 < R := by linarith
  have hx1 : 1 ≤ N * R * T := by
    have : 1 * 1 * 1 ≤ N * R * T := by gcongr; linarith
    linarith
  have hx0 : 0 < N * R * T := by linarith
  have hS : N * (R + 2) ≤ 3 * (N * R) := by nlinarith
  have hS0 : 0 < N * (R + 2) := by positivity
  have prime_bound_le : 0 < δ := by rw [hδ]; positivity
  have h_lt_1113 : N * R * T ≤ (N * R * T) ^ 12 := le_self_pow₀ hx1 (by norm_num)
  have h_loc_12721 : 2 * (N * (R + 2)) / δ = 2 * (N * (R + 2)) * (N * T ^ 5) := by
    rw [hδ]; field_simp
  have exh_100 : Real.log (2 * (N * (R + 2)) / δ) ≤ 2 * (N * (R + 2)) * (N * T ^ 5) := by
    rw [h_loc_12721]
    have hpos : 0 < 2 * (N * (R + 2)) * (N * T ^ 5) := by positivity
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  have h_loc_1826 : N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / δ) ≤
      36000 * (N ^ 4 * R ^ 2 * T ^ 5) := by
    have hc : 0 ≤ N * 2000 * (N * (R + 2)) := by positivity
    calc N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / δ)
        ≤ N * 2000 * (N * (R + 2)) * (2 * (N * (R + 2)) * (N * T ^ 5)) :=
          mul_le_mul_of_nonneg_left exh_100 hc
      _ = 4000 * N ^ 2 * T ^ 5 * (N * (R + 2)) ^ 2 := by ring
      _ ≤ 4000 * N ^ 2 * T ^ 5 * (3 * (N * R)) ^ 2 := by gcongr
      _ = 36000 * (N ^ 4 * R ^ 2 * T ^ 5) := by ring
  have h_loc_15676 : 36000 * (N ^ 4 * R ^ 2 * T ^ 5) ≤ (N * R * T) ^ 12 := by
    have polynomial_relations : N ^ 4 ≤ N ^ 12 := pow_le_pow_right₀ hN (by norm_num)
    have h_le_389 : R ^ 2 ≤ R ^ 12 := pow_le_pow_right₀ hR (by norm_num)
    have h_le_1057 : 36000 ≤ T ^ 7 := by
      have : (100 : ℝ) ^ 7 ≤ T ^ 7 := by gcongr
      norm_num at this ⊢; linarith
    have h_loc_19003 : N ^ 4 * R ^ 2 * T ^ 5 ≤ N ^ 12 * R ^ 12 * T ^ 5 :=
      mul_le_mul_of_nonneg_right (mul_le_mul polynomial_relations h_le_389 (by positivity) (by positivity)) (by positivity)
    calc 36000 * (N ^ 4 * R ^ 2 * T ^ 5) ≤ T ^ 7 * (N ^ 4 * R ^ 2 * T ^ 5) :=
          mul_le_mul_of_nonneg_right h_le_1057 (by positivity)
      _ ≤ T ^ 7 * (N ^ 12 * R ^ 12 * T ^ 5) := mul_le_mul_of_nonneg_left h_loc_19003 (by positivity)
      _ = (N * R * T) ^ 12 := by ring
  have hL : 1 ≤ Real.log (β * G) := by
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) h_mem_1191)]
    exact h_mem_1191
  have hxL : (N * R * T) ^ 12 ≤ (N * R * T * Real.log (β * G)) ^ 12 :=
    pow_le_pow_left₀ hx0.le (le_mul_of_one_le_right hx0.le hL) 12
  refine ⟨?_, le_trans h_loc_1826 h_loc_15676, le_trans h_loc_1826 (le_trans h_loc_15676 hxL), ?_⟩
  · nlinarith
  ·
    have matrix_comparison_of_local_data : 0 ≤ k := by linarith
    have hsq : √N * √k = √(k * N) := by rw [mul_comm, ← Real.sqrt_mul matrix_comparison_of_local_data]
    have h_le_1749 : 1 ≤ √(k * N) := by
      rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
      apply Real.sqrt_le_sqrt
      nlinarith
    have h4 : 4 * N * δ = 4 / T ^ 5 := by rw [hδ]; field_simp
    have continuous_matrix_eq_2 : 4 / T ^ 5 ≤ 2 / T := by
      rw [div_le_div_iff₀ (by positivity) adj_101]
      have : (100 : ℝ) ^ 4 ≤ T ^ 4 := by gcongr
      nlinarith
    have h_loc_20011 : 2 / T ≤ 2 * (1 / T) * √(k * N) := by
      have : 0 ≤ 2 * (1 / T) := by positivity
      calc 2 / T = 2 * (1 / T) * 1 := by ring
        _ ≤ 2 * (1 / T) * √(k * N) := by gcongr
    have h_le_8451 : ε * √(k * N) ≤ 2 * ε * √(k * N) := by
      have : 0 ≤ ε * √(k * N) := by positivity
      linarith
    calc √N * (ε * √k) + 4 * N * δ = ε * (√N * √k) + 4 * N * δ := by ring
      _ = ε * √(k * N) + 4 / T ^ 5 := by rw [hsq, h4]
      _ ≤ 2 * ε * √(k * N) + 2 * (1 / T) * √(k * N) := by linarith
      _ = 2 * (ε + 1 / T) * √(k * N) := by ring

end com_125
