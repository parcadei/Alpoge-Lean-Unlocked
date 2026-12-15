module
public import P.ConfigurationMapNormalization_M98452
public import P.FiniteWeightedFiberBound_M12591
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.FiniteMeasureScaleBoundsTransfer_M84872
public import P.EventuallyAndOfFieldExtensions_M51302

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.GlobalMeasure_3
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : com_125.Field.Quantitative_1.FlatUltrafilterModel L}

theorem weighted_fiber_pair_estimate (sc : RationalUltrascale) (hω : w.GeneratedFunctionAlgebra sc.ω) (hc : w.extension_set_of_finset ≤ sc.T) {x y : w.W.M.F} (hx0 : x.mul_volume_ball_le_lintegral_of_circle_average = 0)
    (hy0 : y.mul_volume_ball_le_lintegral_of_circle_average = 0) (hx : w.WeightedFiberEstimate x sc.G sc.G (sc.e / sc.T ^ 2)) (hy : w.WeightedFiberEstimate y sc.G sc.G (sc.e / sc.T ^ 2)) :
    w.WeightedFiberEstimate (x ⊞₂ y) (5 * sc.G) (100 * sc.G ^ 5 / sc.e) (sc.e / sc.T) ∧
      sc.ω.hol_101 sc.e fun P => dist (w.dist_le_of_rare_residue_error P (x ⊞₂ y)) (w.dist_le_of_rare_residue_error P x ⊞₂ w.dist_le_of_rare_residue_error P y) ≤ 2 * sc.e := by
  have hT := sc.hundred_le_thirtieth_power
  have hle_120 := sc.cubic_splitting_bound
  have he := sc.ramification_index_pos
  have h_loc_18580 : 0 < sc.T := by linarith
  have he1 : sc.e ≤ 1 := sc.linear_count_le_log_cube.trans (by rw [div_le_one h_loc_18580]; linarith)
  have hG : 100 ≤ sc.G := hT.trans hle_120
  have hne_106 : 0 < sc.G := by linarith
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_domain
  have hdc : (Fintype.card w.D : ℝ) ≤ w.extension_set_of_finset := w.card_domain_le_bound
  have combine_polynomial_atlases : w.extension_set_of_finset ≤ sc.G := hc.trans hle_120
  have hc0 : 0 ≤ w.extension_set_of_finset := by linarith
  set e₀ := sc.e / sc.T ^ 2 with h_arg_11576
  set S : ℝ := 2 * (sc.G + 2) with h_loc_17124
  have he₀ : 0 < e₀ := by positivity
  have polynomial_relation_iff : 10000 ≤ sc.T ^ 2 := by nlinarith
  have h_le_2209 : e₀ ≤ 1 := by rw [h_arg_11576, div_le_one (by positivity)]; linarith
  have hS0 : 0 < S := by rw [h_loc_17124]; positivity
  have h_le_950 : 2 * S ≤ 5 * sc.G := by rw [h_loc_17124]; linarith
  have root_relations : S ≤ 3 * sc.G := by rw [h_loc_17124]; linarith
  have tangent_size_one_of_height_axioms : 1 ≤ 2 * S / e₀ := by rw [le_div_iff₀ he₀]; nlinarith
  have hle_124 : 0 ≤ Real.log (2 * S / e₀) := Real.log_nonneg tangent_size_one_of_height_axioms
  have exh_100 : Real.log (2 * S / e₀) ≤ 5 * sc.G ^ 3 / sc.e := by
    have h1 := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos tangent_size_one_of_height_axioms)
    have h2 : 2 * S / e₀ = 2 * S * sc.T ^ 2 / sc.e := by rw [h_arg_11576, div_div_eq_mul_div]
    have h_loc_10516 : sc.T ^ 2 ≤ sc.G ^ 2 := pow_le_pow_left₀ h_loc_18580.le hle_120 2
    have h3 : 2 * S * sc.T ^ 2 ≤ 5 * sc.G ^ 3 := by
      calc 2 * S * sc.T ^ 2 ≤ (5 * sc.G) * sc.G ^ 2 :=
            mul_le_mul h_le_950 h_loc_10516 (by positivity) (by positivity)
        _ = 5 * sc.G ^ 3 := by ring
    have h4 : 2 * S * sc.T ^ 2 / sc.e ≤ 5 * sc.G ^ 3 / sc.e := div_le_div_of_nonneg_right h3 he.le
    linarith
  set H : ℝ := 2 * sc.G + w.extension_set_of_finset * 2 * S * Real.log (2 * S / e₀) with h_arg_11003
  have h_ne_zero_173 : 0 ≤ H := by rw [h_arg_11003]; positivity
  have hH : H ≤ 27 * sc.G ^ 5 / sc.e := by
    have real_log_identity : sc.G ≤ sc.G ^ 5 / sc.e := by
      rw [le_div_iff₀ he]
      have : sc.G ≤ sc.G ^ 5 := by
        calc sc.G = sc.G ^ 1 := (pow_one _).symm
          _ ≤ sc.G ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
    have hm : w.extension_set_of_finset * 2 * S ≤ sc.G * (5 * sc.G) := by
      calc w.extension_set_of_finset * 2 * S = w.extension_set_of_finset * (2 * S) := by ring
        _ ≤ sc.G * (5 * sc.G) := mul_le_mul combine_polynomial_atlases       h_le_950 (by positivity) hne_106.le
    have hb : w.extension_set_of_finset * 2 * S * Real.log (2 * S / e₀) ≤ sc.G * (5 * sc.G) * (5 * sc.G ^ 3 / sc.e) :=
      mul_le_mul hm exh_100 hle_124 (by positivity)
    have hb' : sc.G * (5 * sc.G) * (5 * sc.G ^ 3 / sc.e) = 25 * (sc.G ^ 5 / sc.e) := by ring
    have : 27 * sc.G ^ 5 / sc.e = 27 * (sc.G ^ 5 / sc.e) := by ring
    rw [h_arg_11003]; linarith
  have hΛ : (Fintype.card w.D : ℝ) * (8 * S * (2 : ℝ) ^ 3 * H) / sc.e ^ 3 ≤ sc.ω.Λ := by
    refine le_trans ?_ sc.bound_trans_eq
    have hy : 100 ≤ sc.G / sc.e := hG.trans (le_div_self hne_106.le he he1)
    have hnum : (Fintype.card w.D : ℝ) * (8 * S * (2 : ℝ) ^ 3 * H) ≤
        sc.G * (8 * (3 * sc.G) * 8 * (27 * sc.G ^ 5 / sc.e)) := by
      have combine_arithmetic_bounds : 8 * S * (2 : ℝ) ^ 3 * H ≤ 8 * (3 * sc.G) * 8 * (27 * sc.G ^ 5 / sc.e) := by
        have : 8 * S * (2 : ℝ) ^ 3 * H = 8 * S * 8 * H := by norm_num
        rw [this]
        have h_loc_9582 : 8 * S * 8 ≤ 8 * (3 * sc.G) * 8 := by linarith
        exact mul_le_mul h_loc_9582 hH h_ne_zero_173 (by positivity)
      exact mul_le_mul (hdc.trans combine_polynomial_atlases) combine_arithmetic_bounds (by positivity) hne_106.le
    have heq : sc.G * (8 * (3 * sc.G) * 8 * (27 * sc.G ^ 5 / sc.e)) / sc.e ^ 3 =
        5184 * (sc.G ^ 7 / sc.e ^ 4) := by ring
    have h7 : sc.G ^ 7 / sc.e ^ 4 ≤ (sc.G / sc.e) ^ 7 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_of_le_one he.le he1 (by norm_num))
    have h_le_6587 : 5184 * (sc.G / sc.e) ^ 7 ≤ (sc.G / sc.e) ^ 20 := by
      have hy0 : 0 ≤ sc.G / sc.e := by linarith
      have h13 : (5184 : ℝ) ≤ (sc.G / sc.e) ^ 13 := by
        calc (5184 : ℝ) ≤ 100 ^ 13 := by norm_num
          _ ≤ (sc.G / sc.e) ^ 13 := pow_le_pow_left₀ (by norm_num) hy 13
      calc 5184 * (sc.G / sc.e) ^ 7 ≤ (sc.G / sc.e) ^ 13 * (sc.G / sc.e) ^ 7 :=
            mul_le_mul_of_nonneg_right h13 (pow_nonneg hy0 7)
        _ = (sc.G / sc.e) ^ 20 := by ring
    calc (Fintype.card w.D : ℝ) * (8 * S * (2 : ℝ) ^ 3 * H) / sc.e ^ 3
        ≤ sc.G * (8 * (3 * sc.G) * 8 * (27 * sc.G ^ 5 / sc.e)) / sc.e ^ 3 :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = 5184 * (sc.G ^ 7 / sc.e ^ 4) := heq
      _ ≤ 5184 * (sc.G / sc.e) ^ 7 := by linarith
      _ ≤ _ := h_le_6587
  have hsum := w.finite_weighted_fiber_bound (ι := Fin 2) Finset.univ (N := 2) (by simp) (by norm_num) ![x, y]
    (fun _ => 1) sc.ω hω (R₀ := sc.G) (B₀ := sc.G) (e₀ := e₀) (e₁ := sc.e) (S := S)
    (fun i _ => by fin_cases i <;> simpa) (fun i _ => by fin_cases i <;> simpa)
    (fun _ _ => le_rfl) (by linarith) hne_106.le he₀ h_le_2209 he (by rw [h_loc_17124]; push_cast; ring)
    (by push_cast; exact hΛ)
  have height_bound_scaled_monomial : (prime_power_fiber_scaling_finset_sum Finset.univ fun i : Fin 2 => (1 : ℝ≥0) • (![x, y] : Fin 2 → w.W.M.F) i) = x ⊞₂ y := by
    rw [com_125.sum_fin_two_1]; simp
  have h_loc_23707 : ∀ P, (prime_power_fiber_scaling_finset_sum Finset.univ fun i : Fin 2 => (1 : ℝ≥0) • w.dist_le_of_rare_residue_error P ((![x, y] : Fin 2 → w.W.M.F) i)) =
      w.dist_le_of_rare_residue_error P x ⊞₂ w.dist_le_of_rare_residue_error P y := fun P => by rw [com_125.sum_fin_two_1]; simp
  obtain ⟨h1, h2⟩ := hsum
  push_cast at h1 h2
  have h_le_5422 : 40 / sc.T ≤ 1 := by rw [div_le_one h_loc_18580]; linarith
  have hE : 40 * e₀ ≤ sc.e / sc.T := by
    rw [h_arg_11576, show 40 * (sc.e / sc.T ^ 2) = sc.e / sc.T * (40 / sc.T) by ring]
    exact mul_le_of_le_one_right (by positivity) h_le_5422
  have hle_121 : 40 * e₀ ≤ sc.e := hE.trans (div_le_self he.le (by linarith))
  have h_le_7456 := hH
  rw [h_arg_11003] at h_le_7456
  have hfin : 27 * sc.G ^ 5 / sc.e ≤ 100 * sc.G ^ 5 / sc.e :=
    div_le_div_of_nonneg_right (by nlinarith [pow_pos hne_106 5]) he.le
  refine ⟨?_, ?_⟩
  · rw [height_bound_scaled_monomial] at h1
    exact com_125.Field.Quantitative_1.FlatUltrafilterModel.WeightedFiberEstimate.mono w h1 (by linarith) (by linarith) (by linarith)
  · refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω h2 le_rfl fun P _ hP => ?_
    rw [height_bound_scaled_monomial, h_loc_23707] at hP
    linarith
end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.GlobalMeasure_3
