module
public import P.RationalUltrascale_M24752
public import P.DistResidueMapLe_M30227
public import P.ExistsIterateCloseToConstant_M47972
public import P.WeightedFiberEstimateOfEntropy_M61922
public import P.ExistsUniformWeightPowerBound_M38826
public import P.UltrascaleWeightedFiberEstimate_M30471
public import P.IndependentShiftEstimate_M23879
public import P.ModularEstimateOfDomination_M58996

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone

variable (w : FlatUltrafilterModel) {sc : RationalUltrascale}

theorem FlatUltrafilterModel.InvariantPairApproximation.independent_pair_approximation {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.InvariantPairApproximation sc q a) {X : characteristic_locus → ZMod q}
    (hX : siegel_uniformization_1 X) {Δ : Type} [Fintype Δ] {Z : characteristic_locus → Δ} (int_109 : Loc Z) (hXZ : Indep X Z) (hH : H Z ≤ sc.G)
    (infinite_place_bounds_1 : Δ → ℤ) (hκ : ∀ c, |(infinite_place_bounds_1 c : ℝ)| ≤ sc.τ * q / 4) :
    dist (J.Y (valuation_of_directional_difference X (infinite_place_bounds_1 ∘ Z)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) (J.Y X ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) ≤ 50 * sc.e := by
  have hX' : siegel_uniformization_1 (valuation_of_directional_difference X (infinite_place_bounds_1 ∘ Z)) :=
    (Indep.finite_polynomial_system_estimate hX hXZ fun c => Equiv.addRight ((infinite_place_bounds_1 c : ℤ) : ZMod q)).1
  have hτ : 0 < sc.τ := sc.tau_pos
  have tan_101 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_loc_22551 : sc.ω.hol_101 (1 / 2) fun P =>
      dist (w.A.map_105 P (J.Y (valuation_of_directional_difference X (infinite_place_bounds_1 ∘ Z))) ⊞₂ w.A.map_105 P (witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z))
        (w.A.map_105 P (J.Y X) ⊞₂ w.A.map_105 P (witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z)) ≤ 2 * sc.e := by
    have n₁ : sc.ω.hol_101 sc.e _ := J.names _ hX'
    have n₂ : sc.ω.hol_101 sc.e _ := J.names X hX
    refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω n₁ n₂)
      (by linarith [le_trans sc.linear_count_le_log_cube (one_div_le_one_div_of_le (by norm_num) sc.hundred_le_thirtieth_power)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have h_loc_19448 : (P : ℝ) ≤ sc.Y := (sc.exists_computable_growth_exponent P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.seven_le_mem P hP
    obtain ⟨E, h_loc_22855, h_subset_72, hE, hle_121⟩ := independent_shift_estimate hX hXZ infinite_place_bounds_1 hκ ((P : ℕ) ^ sc.n)
    have parabolic_lie_automorphism_iff_real : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ sc.τ / 10 := by
      rw [div_le_iff₀ tan_101]
      push_cast
      have h_mem_1963 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_loc_19448 _
      linarith only [h_mem_1963, J.hat]
    have h_loc_13119 : modular_event_bound sc.τ E (exists_uniform_adjoint_residual_bound X) := ⟨h_loc_22855, by linarith⟩
    have h_loc_1873 : modular_event_bound sc.τ (fun ω => E ω + ((infinite_place_bounds_1 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) (exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X (infinite_place_bounds_1 ∘ Z))) := by
      refine ⟨(Indep.finite_polynomial_system_estimate h_loc_22855 h_subset_72 fun c => Equiv.addRight ((infinite_place_bounds_1 c : ℤ) : ZMod ((P : ℕ) ^ sc.n))).1, ?_⟩
      have h4 : sc.τ * q / 4 / q = sc.τ / 4 := by field_simp
      linarith
    have d₁ := h₁ _ h_loc_1873
    have d₂ := h₂ _ h_loc_13119
    have hcone : w.con_100 P sc.n a (fun ω => E ω + ((infinite_place_bounds_1 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂
        witt_lift_matrix_condition (w.A.res P) Z = w.con_100 P sc.n a E ⊞₂ witt_lift_matrix_condition (w.A.res P) Z := by
      simp only [FlatUltrafilterModel.con_100, dif_pos h7]
      rw [← (w.core P).map_valuation_matrix_of_loc int_109, ← (w.core P).map_pair_add, ← (w.core P).map_pair_add]
      congr 1
      have := com_125.Cone.filtration_shift_eq (w.sys P h7) (fun c => ((infinite_place_bounds_1 c : ℤ) : ZMod ((P : ℕ) ^ sc.n))) J.concatenate_intervals
        (ϱ := 1) (fun μ _ => J.le_one 0 μ) h_loc_22855 h_subset_72
      simpa only [one_smul] using this
    rw [residue_map_valuation_matrix P int_109]
    calc dist (w.A.map_105 P (J.Y (valuation_of_directional_difference X (infinite_place_bounds_1 ∘ Z))) ⊞₂ witt_lift_matrix_condition (w.A.res P) Z) (w.A.map_105 P (J.Y X) ⊞₂ witt_lift_matrix_condition (w.A.res P) Z)
        ≤ dist (w.A.map_105 P (J.Y (valuation_of_directional_difference X (infinite_place_bounds_1 ∘ Z))) ⊞₂ witt_lift_matrix_condition (w.A.res P) Z)
            (w.con_100 P sc.n a (fun ω => E ω + ((infinite_place_bounds_1 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂ witt_lift_matrix_condition (w.A.res P) Z) +
          dist (w.con_100 P sc.n a (fun ω => E ω + ((infinite_place_bounds_1 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂ witt_lift_matrix_condition (w.A.res P) Z)
            (w.A.map_105 P (J.Y X) ⊞₂ witt_lift_matrix_condition (w.A.res P) Z) := dist_triangle _ _ _
      _ ≤ (sc.e + 0) + (sc.e + 0) := by
          refine add_le_add (le_trans (dist_translate_scaled_sum _ _ _ _) ?_) ?_
          · rw [dist_self]; exact add_le_add d₁ le_rfl
          · rw [hcone]
            refine le_trans (dist_translate_scaled_sum _ _ _ _) ?_
            rw [dist_self, dist_comm]; exact add_le_add d₂ le_rfl
      _ = 2 * sc.e := by ring
  have hG : 100 ≤ sc.G := le_trans sc.hundred_le_thirtieth_power sc.cubic_splitting_bound
  have he : 0 < sc.e := sc.ramification_index_pos
  have he1 : sc.e ≤ 1 := le_trans sc.linear_count_le_log_cube (by rw [div_le_one (by linarith [sc.hundred_le_thirtieth_power])]; linarith [sc.hundred_le_thirtieth_power])
  have hF0 : (witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z).mul_volume_ball_le_lintegral_of_circle_average = 0 := (w.A.toNormalizedMeasureAction.eventual_residue_invariants (eventual_residue_model_of_local int_109)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have h_loc_23294 : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have hFa := weighted_fiber_estimate_of_entropy w int_109 hsq he he1 (by rw [h_loc_23294]; exact hH)
  rw [h_loc_23294] at hFa
  have hsG : √sc.G ≤ sc.G :=
    calc √sc.G = √sc.G * 1 := by ring
      _ ≤ √sc.G * √sc.G := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
      _ = sc.G := Real.mul_self_sqrt (by linarith)
  have key := w.ultrascale_weighted_fiber_estimate sc (J.approx _ hX') (J.approx X hX) hF0 hFa
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _)) (by positivity)
    (by linarith only [hsG, hG]) h_loc_22551
  linarith

theorem FlatUltrafilterModel.InvariantPairApproximation.joint_uniformization_modulus_bound {q q' : ℕ} [NeZero q] [NeZero q'] {a a' : ℕ → ℝ → ℝ≥0} (J : w.InvariantPairApproximation sc q a)
    (J' : w.InvariantPairApproximation sc q' a') (ha : ∀ m μ, a m μ ≤ a' m μ) {X : characteristic_locus → ZMod q} {Y' : characteristic_locus → ZMod q'}
    (hXY : siegel_uniformization_1 (exi_114 X Y')) (hq : (q' : ℝ) ≤ sc.τ * q / 4) :
    dist (J.Y (valuation_of_directional_difference X (exists_uniform_adjoint_residual_bound Y')) ⊞₂ J'.Y Y') (J.Y X ⊞₂ J'.Y Y') ≤ 50 * sc.e := by
  obtain ⟨hX, hY, h_arg_29⟩ := uniform_pair_iff.1 hXY
  have hX' : siegel_uniformization_1 (valuation_of_directional_difference X (exists_uniform_adjoint_residual_bound Y')) :=
    (Indep.finite_polynomial_system_estimate hX h_arg_29 fun c => Equiv.addRight (((c.val : ℕ) : ℤ) : ZMod q)).1
  have hτ : 0 < sc.τ := sc.tau_pos
  have tan_101 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_ne_zero_449 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have h_loc_22551 : sc.ω.hol_101 (1 / 2) fun P =>
      dist (w.A.map_105 P (J.Y (valuation_of_directional_difference X (exists_uniform_adjoint_residual_bound Y'))) ⊞₂ w.A.map_105 P (J'.Y Y'))
        (w.A.map_105 P (J.Y X) ⊞₂ w.A.map_105 P (J'.Y Y')) ≤ 4 * sc.e := by
    have n₁ : sc.ω.hol_101 sc.e _ := J.names _ hX'
    have n₂ : sc.ω.hol_101 sc.e _ := J.names X hX
    have n₃ : sc.ω.hol_101 sc.e _ := J'.names Y' hY
    refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω n₁ n₂) n₃)
      (by linarith [le_trans sc.linear_count_le_log_cube (one_div_le_one_div_of_le (by norm_num) sc.hundred_le_thirtieth_power)]) ?_
    rintro P hP ⟨⟨h₁, h₂⟩, h₃⟩
    have h_loc_19448 : (P : ℝ) ≤ sc.Y := (sc.exists_computable_growth_exponent P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.seven_le_mem P hP
    have h_mem_1963 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_loc_19448 _
    obtain ⟨E, h_arg_9144, h_loc_108, hE, h_loc_17103, hsum⟩ := uniformization_nonzero_frame hXY ((P : ℕ) ^ sc.n)
    obtain ⟨h_loc_22855, h_arg_7935, h_loc_24041⟩ := uniform_pair_iff.1 h_loc_108
    have parabolic_lie_automorphism_iff_real : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ sc.τ / 10 := by
      rw [div_le_iff₀ tan_101]; push_cast; linarith only [h_mem_1963, J.hat]
    have h_loc_2278 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q' ≤ sc.τ / 10 := by
      rw [div_le_iff₀ h_ne_zero_449]; push_cast; linarith only [h_mem_1963, J'.hat]
    have hlo_172 : (q' : ℝ) / q ≤ sc.τ / 4 := by rw [div_le_iff₀ tan_101]; linarith
    have d₁ := h₁ (fun ω => E ω + h_arg_9144 ω)
      ⟨(Indep.finite_polynomial_system_estimate h_arg_7935 h_loc_24041.symm fun c => Equiv.addLeft c).1, by linarith⟩
    have d₂ := h₂ E ⟨h_loc_22855, by linarith⟩
    have d₃ := h₃ h_arg_9144 ⟨h_arg_7935, by linarith⟩
    have hcone : w.con_100 P sc.n a (fun ω => E ω + h_arg_9144 ω) ⊞₂ w.con_100 P sc.n a' h_arg_9144 =
        w.con_100 P sc.n a E ⊞₂ w.con_100 P sc.n a' h_arg_9144 := by
      simp only [FlatUltrafilterModel.con_100, dif_pos h7]
      rw [← (w.core P).map_pair_add, ← (w.core P).map_pair_add]
      congr 1
      have := com_125.Cone.filtration_sum_of_shift_le (w.sys P h7) J.concatenate_intervals J'.concatenate_intervals 0 (fun m μ _ => by simpa using ha m μ) 1 1 h_loc_108
      simpa using this
    calc dist (w.A.map_105 P (J.Y (valuation_of_directional_difference X (exists_uniform_adjoint_residual_bound Y'))) ⊞₂ w.A.map_105 P (J'.Y Y'))
          (w.A.map_105 P (J.Y X) ⊞₂ w.A.map_105 P (J'.Y Y'))
        ≤ dist (w.A.map_105 P (J.Y (valuation_of_directional_difference X (exists_uniform_adjoint_residual_bound Y'))) ⊞₂ w.A.map_105 P (J'.Y Y'))
            (w.con_100 P sc.n a (fun ω => E ω + h_arg_9144 ω) ⊞₂ w.con_100 P sc.n a' h_arg_9144) +
          dist (w.con_100 P sc.n a (fun ω => E ω + h_arg_9144 ω) ⊞₂ w.con_100 P sc.n a' h_arg_9144)
            (w.A.map_105 P (J.Y X) ⊞₂ w.A.map_105 P (J'.Y Y')) := dist_triangle _ _ _
      _ ≤ (sc.e + sc.e) + (sc.e + sc.e) := by
          refine add_le_add (le_trans (dist_translate_scaled_sum _ _ _ _) (add_le_add d₁ d₃)) ?_
          rw [hcone]
          refine le_trans (dist_translate_scaled_sum _ _ _ _) ?_
          rw [dist_comm (w.con_100 P sc.n a E), dist_comm (w.con_100 P sc.n a' h_arg_9144)]
          exact add_le_add d₂ d₃
      _ = 4 * sc.e := by ring
  have hG : 100 ≤ sc.G := le_trans sc.hundred_le_thirtieth_power sc.cubic_splitting_bound
  have he : 0 < sc.e := sc.ramification_index_pos
  have he1 : sc.e ≤ 1 := le_trans sc.linear_count_le_log_cube (by rw [div_le_one (by linarith [sc.hundred_le_thirtieth_power])]; linarith [sc.hundred_le_thirtieth_power])
  have h_loc_10555 : sc.G ≤ sc.G / sc.e := by
    rw [le_div_iff₀ he]; nlinarith only [he1, hG, he]
  have key := w.ultrascale_weighted_fiber_estimate sc (J.approx _ hX') (J.approx X hX) (J'.mean Y' hY) (J'.approx Y' hY)
    (by linarith) (by linarith) (by linarith) (by linarith) h_loc_22551
  linarith

theorem FlatUltrafilterModel.InvariantPairApproximation.independent_pair_approximation_1 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.InvariantPairApproximation sc q a)
    {X : characteristic_locus → ZMod q} (hX : siegel_uniformization_1 X) {Δ : Type} [Fintype Δ] {Z : characteristic_locus → Δ} (int_109 : Loc Z) (hXZ : Indep X Z)
    (hH : H Z ≤ sc.G) (infinite_place_bounds_1 : Δ → ℤ) {τ₀ : ℝ} (h_loc_6163 : τ₀ ≤ 1 / 4) (hκ : ∀ c, |(infinite_place_bounds_1 c : ℝ)| ≤ τ₀ * q) :
    dist (J.Y (valuation_of_directional_difference X (infinite_place_bounds_1 ∘ Z)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) (J.Y X ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) ≤
      50 * sc.e + 20 * exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T := by
  have hX' : siegel_uniformization_1 (valuation_of_directional_difference X (infinite_place_bounds_1 ∘ Z)) :=
    (Indep.finite_polynomial_system_estimate hX hXZ fun c => Equiv.addRight ((infinite_place_bounds_1 c : ℤ) : ZMod q)).1
  have hτ : 0 < sc.τ := sc.tau_pos
  have tan_101 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hT : 100 ≤ sc.T := sc.hundred_le_thirtieth_power
  have he : 0 < sc.e := sc.ramification_index_pos
  have he1 : sc.e ≤ 1 := le_trans sc.linear_count_le_log_cube (by rw [div_le_one (by linarith)]; linarith)
  have hτ1 : sc.τ ≤ 1 / 100 := by
    have h1 : sc.e / sc.T ≤ 1 / 100 := by
      rw [div_le_iff₀ (by linarith)]; linarith only [he1, hT]
    have h2 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T :=
      pow_le_of_le_one (by positivity) (by linarith) (by norm_num)
    linarith [sc.tau_eq_1]
  have h_le_114 : 0 ≤ exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
  by_cases hε : 2 * τ₀ + 2 * sc.τ ≤ 1 / 2
  swap
  ·
    push_neg at hε
    have hn₁ := FlatUltrafilterModel.InvariantPairApproximation.exists_uniform_weight_power_bound w J hX'
    have hn₂ := FlatUltrafilterModel.InvariantPairApproximation.exists_uniform_weight_power_bound w J hX
    have hd : dist (J.Y (valuation_of_directional_difference X (infinite_place_bounds_1 ∘ Z)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) (J.Y X ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) ≤
        4 * √sc.T := by
      refine le_trans (dist_translate_scaled_sum _ _ _ _) ?_
      rw [dist_self, add_zero]
      refine le_trans (dist_triangle _ 0 _) ?_
      rw [dist_comm 0]
      change isi_100 _ + isi_100 _ ≤ _
      linarith
    have congruent_one_pow : 2 * τ₀ + 2 * sc.τ ≤ 1 := by linarith
    have h_loc_10850 : 0 ≤ Real.binEntropy (2 * τ₀ + 2 * sc.τ) := Real.binEntropy_nonneg (by linarith) congruent_one_pow
    have hs : √(sc.T / 4) ≤ exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T :=
      Real.sqrt_le_sqrt (by nlinarith only [h_loc_10850, hε, hT])
    have h_le_1065 : √(sc.T / 4) = √sc.T / 2 := by
      rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have h_loc_23778 : 0 ≤ √sc.T := Real.sqrt_nonneg _
    linarith
  have h_loc_22551 : sc.ω.hol_101 (1 / 2) fun P =>
      dist (w.A.map_105 P (J.Y (valuation_of_directional_difference X (infinite_place_bounds_1 ∘ Z))) ⊞₂ w.A.map_105 P (witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z))
        (w.A.map_105 P (J.Y X) ⊞₂ w.A.map_105 P (witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z)) ≤
          2 * sc.e + 4 * exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T := by
    have n₁ : sc.ω.hol_101 sc.e _ := J.names _ hX'
    have n₂ : sc.ω.hol_101 sc.e _ := J.names X hX
    refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω n₁ n₂)
      (by linarith [le_trans sc.linear_count_le_log_cube (one_div_le_one_div_of_le (by norm_num) sc.hundred_le_thirtieth_power)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have h_loc_19448 : (P : ℝ) ≤ sc.Y := (sc.exists_computable_growth_exponent P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.seven_le_mem P hP
    obtain ⟨E, h_loc_22855, h_subset_72, hE, hle_121⟩ := independent_shift_estimate hX hXZ infinite_place_bounds_1 hκ ((P : ℕ) ^ sc.n)
    obtain ⟨E'', h_loc_129⟩ := exists_prime_power_coordinate_pair (m := ((P : ℕ) ^ sc.n)) hX'
    have parabolic_lie_automorphism_iff_real : ((((P : ℕ) ^ sc.n) : ℕ) : ℝ) / q ≤ sc.τ / 10 := by
      rw [div_le_iff₀ tan_101]; push_cast
      have h_mem_1963 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_loc_19448 _
      linarith only [h_mem_1963, J.hat]
    have h_ne_zero_910 : τ₀ * q / q = τ₀ := by field_simp
    rw [h_ne_zero_910] at hle_121
    have h_loc_19829 : siegel_uniformization_1 (fun ω => E ω + ((infinite_place_bounds_1 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) :=
      (Indep.finite_polynomial_system_estimate h_loc_22855 h_subset_72 fun c => Equiv.addRight ((infinite_place_bounds_1 c : ℤ) : ZMod ((P : ℕ) ^ sc.n))).1
    have d₁ := h₁ E'' ⟨h_loc_129.1, by linarith [h_loc_129.2]⟩
    have d₂ := h₂ E ⟨h_loc_22855, by linarith⟩
    have hcone : w.con_100 P sc.n a (fun ω => E ω + ((infinite_place_bounds_1 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂
        witt_lift_matrix_condition (w.A.res P) Z = w.con_100 P sc.n a E ⊞₂ witt_lift_matrix_condition (w.A.res P) Z := by
      simp only [FlatUltrafilterModel.con_100, dif_pos h7]
      rw [← (w.core P).map_valuation_matrix_of_loc int_109, ← (w.core P).map_pair_add, ← (w.core P).map_pair_add]
      congr 1
      have := com_125.Cone.filtration_shift_eq (w.sys P h7) (fun c => ((infinite_place_bounds_1 c : ℤ) : ZMod ((P : ℕ) ^ sc.n))) J.concatenate_intervals
        (ϱ := 1) (fun μ _ => J.le_one 0 μ) h_loc_22855 h_subset_72
      simpa only [one_smul] using this
    have hp : thi_100 (fun ω => E'' ω - (E ω + ((infinite_place_bounds_1 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0) ≤ 2 * τ₀ + 2 * sc.τ := by
      have h0 := ResidueSums.frame_weight_nonneg (fun ω => E ω + ((infinite_place_bounds_1 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)) ≠
        derivation_residue_set ((P : ℕ) ^ sc.n) (exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X (infinite_place_bounds_1 ∘ Z))) ω)
      have : thi_100 (fun ω => E'' ω - (E ω + ((infinite_place_bounds_1 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0) ≤
          thi_100 (fun ω => E'' ω ≠ derivation_residue_set ((P : ℕ) ^ sc.n) (exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X (infinite_place_bounds_1 ∘ Z))) ω) +
            thi_100 (fun ω => E ω + ((infinite_place_bounds_1 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)) ≠ derivation_residue_set ((P : ℕ) ^ sc.n) (exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X (infinite_place_bounds_1 ∘ Z))) ω) :=
        ResidueSums.measure_le_add_of_cover (fun ω h1 h2 h3 => h3 (by push_neg at h1 h2; rw [h1, h2, sub_self]))
      linarith [h_loc_129.2]
    have h_le_4430 : Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) ≤ sc.T := by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      have h_le_110 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by positivity) h_loc_19448
      have form_nonneg_of_mem : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
      linarith only [sc.log_bound_eq, mul_le_mul_of_nonneg_left h_le_110 form_nonneg_of_mem]
    have h_le_1153 : 0 ≤ Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hH : H (fun ω => E'' ω - (E ω + ((infinite_place_bounds_1 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)))) ≤
        Real.binEntropy (thi_100 fun ω => E'' ω - (E ω + ((infinite_place_bounds_1 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0) +
          (thi_100 fun ω => E'' ω - (E ω + ((infinite_place_bounds_1 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0) *
            Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) :=
      entropy_le_bin_entropy_add_mul_log (ResidueSums.loc_map_two h_loc_129.1.1 h_loc_19829.1 (fun a b => a - b)) 0
    have hp0 := ResidueSums.frame_weight_nonneg (fun ω => E'' ω - (E ω + ((infinite_place_bounds_1 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0)
    have h_loc_10850 : Real.binEntropy (thi_100 fun ω => E'' ω - (E ω + ((infinite_place_bounds_1 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0) ≤
        Real.binEntropy (2 * τ₀ + 2 * sc.τ) :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, by linarith⟩ ⟨by linarith, by linarith⟩ hp
    have hmul := mul_le_mul hp h_le_4430 h_le_1153 (by linarith)
    have orbit_height : dist (w.con_100 P sc.n a E'') (w.con_100 P sc.n a (fun ω => E ω + ((infinite_place_bounds_1 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)))) ≤
        4 * exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T := by
      simp only [FlatUltrafilterModel.con_100, dif_pos h7]
      rw [(w.core P).coordinate_map_isometry.dist_eq]
      refine le_trans (com_125.Cone.filtration_increment_dist_le (w.sys P h7) J.concatenate_intervals (ϱ := 1) (fun μ _ => J.le_one 0 μ) h_loc_129.1 h_loc_19829) ?_
      simp only [NNReal.coe_one, mul_one]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by norm_num)
    rw [residue_map_valuation_matrix P int_109]
    calc dist (w.A.map_105 P (J.Y (valuation_of_directional_difference X (infinite_place_bounds_1 ∘ Z))) ⊞₂ witt_lift_matrix_condition (w.A.res P) Z) (w.A.map_105 P (J.Y X) ⊞₂ witt_lift_matrix_condition (w.A.res P) Z)
        ≤ dist (w.A.map_105 P (J.Y (valuation_of_directional_difference X (infinite_place_bounds_1 ∘ Z))) ⊞₂ witt_lift_matrix_condition (w.A.res P) Z) (w.con_100 P sc.n a E'' ⊞₂ witt_lift_matrix_condition (w.A.res P) Z) +
          dist (w.con_100 P sc.n a E'' ⊞₂ witt_lift_matrix_condition (w.A.res P) Z)
            (w.con_100 P sc.n a (fun ω => E ω + ((infinite_place_bounds_1 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂ witt_lift_matrix_condition (w.A.res P) Z) +
          dist (w.con_100 P sc.n a (fun ω => E ω + ((infinite_place_bounds_1 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂ witt_lift_matrix_condition (w.A.res P) Z)
            (w.A.map_105 P (J.Y X) ⊞₂ witt_lift_matrix_condition (w.A.res P) Z) := dist_triangle4 _ _ _ _
      _ ≤ (sc.e + 0) + (4 * exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T + 0) + (sc.e + 0) := by
          refine add_le_add (add_le_add (le_trans (dist_translate_scaled_sum _ _ _ _) ?_) (le_trans (dist_translate_scaled_sum _ _ _ _) ?_)) ?_
          · rw [dist_self]; exact add_le_add d₁ le_rfl
          · rw [dist_self]; exact add_le_add orbit_height le_rfl
          · rw [hcone]
            refine le_trans (dist_translate_scaled_sum _ _ _ _) ?_
            rw [dist_self, dist_comm]; exact add_le_add d₂ le_rfl
      _ = 2 * sc.e + 4 * exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T := by ring
  have hG : 100 ≤ sc.G := le_trans sc.hundred_le_thirtieth_power sc.cubic_splitting_bound
  have hF0 : (witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z).mul_volume_ball_le_lintegral_of_circle_average = 0 := (w.A.toNormalizedMeasureAction.eventual_residue_invariants (eventual_residue_model_of_local int_109)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have h_loc_23294 : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have hFa := weighted_fiber_estimate_of_entropy w int_109 hsq he he1 (by rw [h_loc_23294]; exact hH)
  rw [h_loc_23294] at hFa
  have hsG : √sc.G ≤ sc.G :=
    calc √sc.G = √sc.G * 1 := by ring
      _ ≤ √sc.G * √sc.G := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
      _ = sc.G := Real.mul_self_sqrt (by linarith)
  have key := w.ultrascale_weighted_fiber_estimate sc (J.approx _ hX') (J.approx X hX) hF0 hFa
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _)) (by positivity)
    (by linarith only [hsG, hG]) h_loc_22551
  linarith

end com_125
