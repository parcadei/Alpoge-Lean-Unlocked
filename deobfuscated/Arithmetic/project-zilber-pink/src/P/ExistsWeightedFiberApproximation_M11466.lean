module
public import P.ExistsIterateCloseToConstant_M47972
public import P.DistResidueMapLe_M30227
public import P.ExistsThresholdForLogBound_M45441
public import P.EqZeroOfDerivationRelation_M91936

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone

variable (w : FlatUltrafilterModel)

theorem weighted_fiber_estimate_finset {σ : Type} (s : Finset σ) {N : ℕ} (hs : s.card ≤ N) (p : σ → w.A.M.F)
    (hp0 : ∀ i ∈ s, (p i).mul_volume_ball_le_lintegral_of_circle_average = 0) {R δ S E : ℝ} (B e : σ → ℝ) (hp : ∀ i ∈ s, w.WeightedFiberEstimate (p i) R (B i) (e i))
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 1 ≤ R) (hS : S = N * (R + 2)) (hE : E = ∑ i ∈ s, e i + 4 * N * δ) :
    ∃ v : w.A.M.F, IsRat w.d v (2 * S) (∑ i ∈ s, B i + N * 2000 * S * Real.log (2 * S / δ)) ∧
      dist v (prime_power_fiber_scaling_finset_sum s p) ≤ E ∧ ∀ ν : DenseRationalPlaceSystem.LocalDivisorSpaces w.A,
        w.d.local_divisor_weight ν v ≤ ∑ i ∈ s, (B i - polynomial_sum_bound ν (p i)) + N * 2000 * S * Real.log (2 * S / δ) + E * local_divisor_measure ν := by
  classical
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have h_loc_1940 : 0 ≤ E - ∑ i ∈ s, e i := by rw [hE]; simp only [add_sub_cancel_left]; positivity
  rcases s.eq_empty_or_nonempty with rfl | eva_108
  · have hK : 0 ≤ (N : ℝ) * 2000 * S * Real.log (2 * S / δ) := by
      rcases Nat.eq_zero_or_pos N with h0 | hpos
      · simp [h0]
      · have hN : (1 : ℝ) ≤ N := by exact_mod_cast hpos
        have root_relations : R + 2 ≤ S := by rw [hS]; nlinarith
        have hl : 0 ≤ Real.log (2 * S / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
        positivity
    simp only [Finset.sum_empty] at h_loc_1940 ⊢
    refine ⟨0, (IsRat.exists_bounded_local_ideal_expansion w.exists_bihomogeneous_coordinates).mono (by linarith) (by linarith), ?_, fun ν => ?_⟩
    · simp [prime_power_fiber_scaling_finset_sum]
      linarith
    · rw [local_divisor_weight_zero]
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ E) (local_divisor_weight_nonneg ν)
      linarith
  · have hN1 : 1 ≤ N := le_trans (Finset.card_pos.mpr eva_108) hs
    have log_size_le : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have root_relations : R + 2 ≤ S := by rw [hS]; nlinarith
    have hcard : (s.card : ℝ) ≤ N := by exact_mod_cast hs
    have hK : 0 ≤ 2000 * S * Real.log (2 * S / δ) :=
      mul_nonneg (by linarith) (Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith))
    have key : ∀ i ∈ s, ∃ q : w.A.M.F, w.A.type_a_weight_parity_condition q ∧ scale_radius_condition_1 q δ (R + 2) ∧ w.d.D q ≤ B i ∧
        dist q (p i) ≤ e i + 2 * δ ∧ |q.mul_volume_ball_le_lintegral_of_circle_average| ≤ 2 * δ := fun i hi => exists_nearby_small_projection w (hp i hi) hδ hδ1
    choose! q hq using key
    have h_loc_10758 := fold_add_parity_and_radius w hδ hδ1 hR hS (s.toList.map q) (by simpa using hs) (by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      rw [Finset.mem_toList] at hi
      exact ⟨(hq i hi).1, (hq i hi).2.1⟩)
    have hsum : ∀ f : w.A.M.F → ℝ, ((s.toList.map q).map f).sum = ∑ i ∈ s, f (q i) := fun f => by
      rw [List.map_map]
      exact Finset.sum_map_toList s _
    have hlen : (s.toList.map q).length = s.card := by simp
    have hne' : s.toList.map q ≠ [] := by simpa using eva_108.ne_empty
    have hy : (s.toList.map q).foldr (· ⊞₂ ·) 0 = prime_power_fiber_scaling_finset_sum s q := rfl
    rw [hy, hlen] at h_loc_10758
    obtain ⟨hfin, h_loc_2841, h_arg_4326⟩ := h_loc_10758
    have h_loc_21451 : |(prime_power_fiber_scaling_finset_sum s q).mul_volume_ball_le_lintegral_of_circle_average| ≤ 2 * N * δ := by
      rw [projection_weighted_sum_eq_zero]
      calc |∑ i ∈ s, (q i).mul_volume_ball_le_lintegral_of_circle_average| ≤ ∑ i ∈ s, |(q i).mul_volume_ball_le_lintegral_of_circle_average| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ s, 2 * δ := Finset.sum_le_sum fun i hi => (hq i hi).2.2.2.2
        _ = s.card * (2 * δ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * N * δ := by nlinarith
    have hdi_100 : dist (prime_power_fiber_scaling_finset_sum s q) (prime_power_fiber_scaling_finset_sum s p) ≤ ∑ i ∈ s, e i + 2 * s.card * δ := by
      calc dist (prime_power_fiber_scaling_finset_sum s q) (prime_power_fiber_scaling_finset_sum s p) ≤ ∑ i ∈ s, dist (q i) (p i) := dist_finset_sum_le_sum_dist_1 s q p
        _ ≤ ∑ i ∈ s, (e i + 2 * δ) := Finset.sum_le_sum fun i hi => (hq i hi).2.2.2.1
        _ = ∑ i ∈ s, e i + 2 * s.card * δ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          ring
    have h_loc_13121 : ∀ ν : DenseRationalPlaceSystem.LocalDivisorSpaces w.A, ∀ i ∈ s,
        w.d.local_divisor_weight ν (q i) ≤ B i - polynomial_sum_bound ν (p i) + (e i + 2 * δ) * local_divisor_measure ν := by
      intro ν i hi
      have h1 := (abs_le.mp (polynomial_sum_lipschitz ν (q i) (p i))).1
      have h2 := mul_le_mul_of_nonneg_right (hq i hi).2.2.2.1 (local_divisor_weight_nonneg ν)
      have h3 := (hq i hi).2.2.1
      rw [height_defect_eq_sub]
      linarith
    refine ⟨(prime_power_fiber_scaling_finset_sum s q).exists_maximal_ideal_of_valuation, ⟨?_, projection_coloring_eq_zero_3 _, ?_, ?_⟩, ?_, fun ν => ?_⟩
    · rw [Mri_100.exists_maximal_ideal_of_valuation]
      exact hfin.represents_ultralimit_scalar_action _
    · have hm := h_loc_2841 hne'
      have hr : filtration_level_condition (prime_power_fiber_scaling_finset_sum s q) S := filtration_level_condition.mono ⟨hm.2.1, hm.2.2⟩ (by nlinarith)
      have h := hr.represents_ultralimit_scalar_action (-(prime_power_fiber_scaling_finset_sum s q).mul_volume_ball_le_lintegral_of_circle_average)
      rw [abs_neg] at h
      rw [Mri_100.exists_maximal_ideal_of_valuation]
      exact filtration_level_condition.mono h (by nlinarith)
    · rw [height_transform_eq]
      have h := h_arg_4326 (DenseRationalPlaceSystem.LocalDivisorSpaces.triv w.A)
      rw [hsum] at h
      simp only [SubspaceDegree.log_triv_eq_degree] at h
      have h2 : ∑ i ∈ s, w.d.D (q i) ≤ ∑ i ∈ s, B i := Finset.sum_le_sum fun i hi => (hq i hi).2.2.1
      have h4 : (s.card : ℝ) * (2000 * S * Real.log (2 * S / δ)) ≤ N * (2000 * S * Real.log (2 * S / δ)) :=
        mul_le_mul_of_nonneg_right hcard hK
      linarith
    · calc dist (prime_power_fiber_scaling_finset_sum s q).exists_maximal_ideal_of_valuation (prime_power_fiber_scaling_finset_sum s p) ≤ dist (prime_power_fiber_scaling_finset_sum s q).exists_maximal_ideal_of_valuation (prime_power_fiber_scaling_finset_sum s q) + dist (prime_power_fiber_scaling_finset_sum s q) (prime_power_fiber_scaling_finset_sum s p) :=
            dist_triangle _ _ _
        _ ≤ E := by
          rw [dist_projection_eq_abs, hE]
          nlinarith
    · rw [local_divisor_weight_transform_eq]
      have h := h_arg_4326 ν
      rw [hsum] at h
      have h2 : ∑ i ∈ s, w.d.local_divisor_weight ν (q i) ≤
          ∑ i ∈ s, (B i - polynomial_sum_bound ν (p i) + (e i + 2 * δ) * local_divisor_measure ν) :=
        Finset.sum_le_sum fun i hi => h_loc_13121 ν i hi
      rw [Finset.sum_add_distrib, ← Finset.sum_mul] at h2
      have polynomial_criterion_of_level_bounds := local_divisor_weight_nonneg ν
      have h3 : (∑ i ∈ s, (e i + 2 * δ)) * local_divisor_measure ν ≤ E * local_divisor_measure ν := by
        refine mul_le_mul_of_nonneg_right ?_ polynomial_criterion_of_level_bounds
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hE]
        nlinarith
      have h4 : (s.card : ℝ) * (2000 * S * Real.log (2 * S / δ)) ≤ N * (2000 * S * Real.log (2 * S / δ)) :=
        mul_le_mul_of_nonneg_right hcard hK
      linarith

theorem exists_weighted_fiber_approximation_1 {w₁ p : w.A.M.F} {R₁ B₁ R B e δ S E : ℝ} (h₁ : IsRat w.d w₁ R₁ B₁) (hp0 : p.mul_volume_ball_le_lintegral_of_circle_average = 0)
    (hp : w.WeightedFiberEstimate p R B e) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR₁ : 1 ≤ R₁) (hR : 1 ≤ R) (hS : S = R₁ + R + 4)
    (hE : E = e + 8 * δ) :
    ∃ v : w.A.M.F, IsRat w.d v (2 * S) (B₁ + B + 2000 * S * Real.log (2 * S / δ)) ∧ dist v (w₁ ⊞₂ p) ≤ E ∧
      ∀ ν : DenseRationalPlaceSystem.LocalDivisorSpaces w.A,
        w.d.local_divisor_weight ν v ≤ w.d.local_divisor_weight ν w₁ + B - polynomial_sum_bound ν p + 2000 * S * Real.log (2 * S / δ) + E * local_divisor_measure ν := by
  have hw₁ : w.WeightedFiberEstimate w₁ R₁ (w.d.D w₁) 0 := ⟨w₁, ⟨h₁.fin, h₁.mean, h₁.range, le_rfl⟩, by simp⟩
  obtain ⟨a, ha, ham, h_le_1732, eventually_det_norm_controls_sum, h_arg_9898⟩ := exists_nearby_small_projection w hw₁ hδ hδ1
  obtain ⟨b, hb, dedekind_bound_of_eliminant, h_loc_15673, noe_100, h_arg_14326⟩ := exists_nearby_small_projection w hp hδ hδ1
  have h_lt_1192 : R₁ + 2 ≤ S := by linarith
  have h_le_6888 : R + 2 ≤ S := by linarith
  have hK : 0 ≤ 2000 * S * Real.log (2 * S / δ) :=
    mul_nonneg (by linarith) (Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith))
  have height_bound_scaled_monomial : ∀ ν : DenseRationalPlaceSystem.LocalDivisorSpaces w.A, w.d.local_divisor_weight ν (a ⊞₂ b) ≤
      w.d.local_divisor_weight ν a + w.d.local_divisor_weight ν b + 2000 * S * Real.log (2 * S / δ) := fun ν =>
    w.d.local_divisor_weight_add_le ν w.exists_bihomogeneous_coordinates.box hδ (by linarith) ha hb (scale_radius_condition_1.mono' ham h_lt_1192) (scale_radius_condition_1.mono' dedekind_bound_of_eliminant h_le_6888)
  have h_loc_21451 : |(a ⊞₂ b).mul_volume_ball_le_lintegral_of_circle_average| ≤ 4 * δ := by
    rw [Mri_100.filtration_sum_projection]
    calc |a.mul_volume_ball_le_lintegral_of_circle_average + b.mul_volume_ball_le_lintegral_of_circle_average| ≤ |a.mul_volume_ball_le_lintegral_of_circle_average| + |b.mul_volume_ball_le_lintegral_of_circle_average| := abs_add_le _ _
      _ ≤ 4 * δ := by linarith
  have h_le_6526 : w.d.D w₁ ≤ B₁ := h₁.ht
  refine ⟨(a ⊞₂ b).exists_maximal_ideal_of_valuation, ⟨?_, projection_coloring_eq_zero_3 _, ?_, ?_⟩, ?_, fun ν => ?_⟩
  · rw [Mri_100.exists_maximal_ideal_of_valuation]
    exact (ha.box hb).represents_ultralimit_scalar_action _
  · have hm := scale_radius_condition_1.box hδ ham dedekind_bound_of_eliminant
    have hr : filtration_level_condition (a ⊞₂ b) S := filtration_level_condition.mono ⟨hm.2.1, hm.2.2⟩ (by linarith)
    have h := hr.represents_ultralimit_scalar_action (-(a ⊞₂ b).mul_volume_ball_le_lintegral_of_circle_average)
    rw [abs_neg] at h
    rw [Mri_100.exists_maximal_ideal_of_valuation]
    exact filtration_level_condition.mono h (by linarith)
  · rw [height_transform_eq]
    have h := height_bound_scaled_monomial (DenseRationalPlaceSystem.LocalDivisorSpaces.triv w.A)
    simp only [SubspaceDegree.log_triv_eq_degree] at h
    linarith
  · calc dist (a ⊞₂ b).exists_maximal_ideal_of_valuation (w₁ ⊞₂ p) ≤ dist (a ⊞₂ b).exists_maximal_ideal_of_valuation (a ⊞₂ b) + dist (a ⊞₂ b) (w₁ ⊞₂ p) :=
          dist_triangle _ _ _
      _ ≤ 4 * δ + (dist a w₁ + dist b p) := by
          rw [dist_projection_eq_abs]
          exact add_le_add h_loc_21451 (dist_translate_scaled_sum a b w₁ p)
      _ ≤ E := by rw [hE]; linarith
  · rw [local_divisor_weight_transform_eq]
    have h := height_bound_scaled_monomial ν
    have polynomial_criterion_of_level_bounds := local_divisor_weight_nonneg ν
    have harnack_imaginary_part := (abs_le.mp (polynomial_sum_lipschitz ν a w₁)).1
    have hb1 := (abs_le.mp (polynomial_sum_lipschitz ν b p)).1
    have polynomial_differentiation := mul_le_mul_of_nonneg_right eventually_det_norm_controls_sum polynomial_criterion_of_level_bounds
    have hb2 := mul_le_mul_of_nonneg_right noe_100 polynomial_criterion_of_level_bounds
    have double_block_equiv_1 : (0 + 2 * δ + (e + 2 * δ)) * local_divisor_measure ν ≤ E * local_divisor_measure ν :=
      mul_le_mul_of_nonneg_right (by rw [hE]; linarith) polynomial_criterion_of_level_bounds
    simp only [height_defect_eq_sub] at h ⊢
    linarith

end com_125
