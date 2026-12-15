module

public import P.InvariantPairEstimate_M07945
import P.DistResidueMapLe_M30227
import P.EventuallyAndOfFieldExtensions_M51302
import P.SiegelUniformizationCoordinate_M48199

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.complex_period_condition.PrimeConfiguration

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.complex_period_condition

variable {w : com_125.FlatUltrafilterModel}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

private theorem scale_error_lt_one {G Λ h_arg_484 h_arg_7744 : ℝ} (hG : 100 ≤ G) (hΛ : G ^ 100 ≤ Λ) (hε : h_arg_484 + h_arg_7744 ≤ 1 / 2) :
    h_arg_484 + h_arg_7744 + 1 / 8 + (G ^ 30 + G ^ 30 + 2000 * (2 * G ^ 4) * (2 * (2 * G ^ 4) / (1 / G))) /
        (1 / (16 * G ^ 6) * Λ) < 1 := by
  have hne_106 : 0 < G := by linarith
  have h_le_3902 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have hden : 0 < 1 / (16 * G ^ 6) * Λ := by positivity
  have e1 : 2000 * (2 * G ^ 4) * (2 * (2 * G ^ 4) / (1 / G)) = 16000 * G ^ 9 := by field_simp; ring
  have h_loc_3809 : (16000 : ℝ) ≤ G ^ 21 := by
    have : (100 : ℝ) ^ 21 ≤ G ^ 21 := pow_le_pow_left₀ (by norm_num) hG 21
    norm_num at this ⊢; linarith
  have h_loc_908 : (192 : ℝ) ≤ G ^ 64 := by
    have : (100 : ℝ) ^ 64 ≤ G ^ 64 := pow_le_pow_left₀ (by norm_num) hG 64
    norm_num at this ⊢; linarith
  have hnum : G ^ 30 + G ^ 30 + 16000 * G ^ 9 ≤ 3 * G ^ 30 := by
    have : 16000 * G ^ 9 ≤ G ^ 21 * G ^ 9 := mul_le_mul_of_nonneg_right h_loc_3809 (by positivity)
    have e : G ^ 21 * G ^ 9 = G ^ 30 := by ring
    linarith
  have h_loc_19293 : (G ^ 30 + G ^ 30 + 2000 * (2 * G ^ 4) * (2 * (2 * G ^ 4) / (1 / G))) /
      (1 / (16 * G ^ 6) * Λ) ≤ 1 / 4 := by
    rw [div_le_iff₀ hden, e1]
    have h1 : 1 / 4 * (1 / (16 * G ^ 6) * Λ) = Λ / (64 * G ^ 6) := by field_simp; ring
    rw [h1, le_div_iff₀ (by positivity)]
    have h2 : 3 * G ^ 30 * (64 * G ^ 6) = 192 * G ^ 36 := by ring
    have h3 : 192 * G ^ 36 ≤ G ^ 64 * G ^ 36 := mul_le_mul_of_nonneg_right h_loc_908 (by positivity)
    have h4 : G ^ 64 * G ^ 36 = G ^ 100 := by ring
    nlinarith [mul_le_mul_of_nonneg_right hnum (show (0 : ℝ) ≤ 64 * G ^ 6 by positivity)]
  linarith

private theorem valuation_derivation_change_le {T G : ℝ} (hT : 1000 ≤ T) (hle_120 : T ≤ G) : 9 / G ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) := by
  have adj_101 : 0 < T := by linarith
  set t := T ^ (1 / 3 : ℝ) with ht
  have exc_101 : 0 < t := Real.rpow_pos_of_pos adj_101 _
  have combined_bound_eq : T = t ^ 3 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]; norm_num
  have hneg : T ^ (-((1 / 3 : ℝ) ^ 1)) = t⁻¹ := by
    rw [pow_one, Real.rpow_neg adj_101.le]
  have hlo_156 : (10 : ℝ) ≤ t := by
    have h := Real.rpow_le_rpow (by norm_num) hT (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    have e : (1000 : ℝ) ^ (1 / 3 : ℝ) = 10 := by
      rw [show (1000 : ℝ) = (10 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [e] at h
    exact h
  rw [hneg]
  have hne_106 : 0 < G := by linarith
  calc 9 / G ≤ 9 / T := div_le_div_of_nonneg_left (by norm_num) adj_101 hle_120
    _ = 9 / t ^ 3 := by rw [combined_bound_eq]
    _ ≤ t⁻¹ := by
      rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ exc_101]
      have h_loc_102 : (9 : ℝ) ≤ t ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h_loc_102 exc_101.le]

theorem prime_power_box_estimate {sc : RationalUltrascale} (aev_102 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) (hΛ : sc.G ^ 100 ≤ sc.ω.Λ) {τ' : ℝ} (hτ : 0 < τ')
    (h_mem_2368 : τ' ≤ sc.τ) (h_cont_80 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α) (hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {ξ y : Inv_100 w (∀ α, ZMod (q α))} {h_arg_14357 h_mem_2506 : ℝ} (h_loc_11378 : FiniteIndexData.cartier_image_condition ξ (sc.G ^ 4) (sc.G ^ 30) h_arg_14357)
    (hyR : FiniteIndexData.cartier_image_condition y (sc.G ^ 4) (sc.G ^ 30) h_mem_2506)
    {h_loc_14195 yp : ∀ P : Nat.Primes, (characteristic_locus → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F} {h_arg_484 h_arg_7744 δ₀ : ℝ}
    (hε : h_arg_484 + h_arg_7744 ≤ 1 / 2) (hξ : Full_1.siegel_scale_estimate sc τ' ξ h_loc_14195 h_arg_484) (hy : Full_1.siegel_scale_estimate sc τ' y yp h_arg_7744)
    (hD : sc.ω.hol_101 (1 / 8) fun P =>
      ∀ E : characteristic_locus → σ → ZMod ((P : ℕ) ^ sc.n), siegel_uniformization_1 E → dist (h_loc_14195 P E) (yp P E) ≤ δ₀) :
    SquareCornerBounds ξ y (δ₀ + h_arg_484 + h_arg_7744 + 2 * h_arg_14357 + 2 * h_mem_2506 + prime_power_residue_family_condition.neg_mul_error_bound sc 1) := by
  intro X hX
  have hG : 100 ≤ sc.G := sc.hundred_le_thirtieth_power.trans sc.cubic_splitting_bound
  have hne_106 : 0 < sc.G := by linarith
  have adj_101 : 0 < sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have hτ1 : τ' ≤ 1 := by
    refine h_mem_2368.trans (le_trans sc.tau_eq_1 (pow_le_one₀ (div_nonneg sc.ramification_index_pos.le adj_101.le) ?_))
    rw [div_le_one adj_101]
    exact sc.linear_count_le_log_cube.trans (by rw [div_le_iff₀ adj_101]; nlinarith [sc.hundred_le_thirtieth_power])
  have szp_100 := indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω (hξ X hX) (hy X hX)) hD
  have h_loc_10644 : sc.ω.hol_101 (h_arg_484 + h_arg_7744 + 1 / 8) fun P =>
      dist (w.A.map_105 P (ξ.Y X)) (w.A.map_105 P (y.Y X)) ≤ δ₀ + h_arg_484 + h_arg_7744 := by
    refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω szp_100 le_rfl fun P hP h => ?_
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have h_loc_19448 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (sc.exists_computable_growth_exponent P hP).2 _
    have h_loc_23855 : ∀ α, 10 * ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) ≤ τ' * q α := fun α => by
      push_cast; linarith [hq α]
    have hm : ∀ α, (P : ℕ) ^ sc.n ≤ q α := fun α => by
      have h0 : τ' * q α ≤ q α := mul_le_of_le_one_left (Nat.cast_nonneg _) hτ1
      have : ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) ≤ q α := by
        have := h_loc_23855 α
        have hc : (0 : ℝ) ≤ (((P : ℕ) ^ sc.n : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      exact_mod_cast this
    obtain ⟨E, h_loc_22855, h_arg_6789⟩ := uniform_coordinates_at_good_prime (X := fun α o => X o α) hX hm
    have hpr : ∀ α, thi_100 (fun o => (fun o α => E α o) o α ≠
        derivation_residue_set _ (fun o' => ((X o' α).val : ℤ)) o) ≤ τ' := fun α => by
      refine (h_arg_6789 α).trans ?_
      have tan_101 : (0 : ℝ) < q α := by
        have := (NeZero.ne (q α)); positivity
      rw [div_le_iff₀ tan_101]
      have := h_loc_23855 α
      have hc : (0 : ℝ) ≤ (((P : ℕ) ^ sc.n : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have d1 := h1 (fun o α => E α o) h_loc_22855 hpr
    have d2 := h2 (fun o α => E α o) h_loc_22855 hpr
    have d3 := h3 (fun o α => E α o) h_loc_22855
    have h_loc_12264 : dist ((w.core P).exi_102 (h_loc_14195 P fun o α => E α o)) ((w.core P).exi_102 (yp P fun o α => E α o)) ≤ δ₀ := by
      rw [(w.core P).coordinate_map_isometry.dist_eq]; exact d3
    have t := dist_triangle4 (w.A.map_105 P (ξ.Y X)) ((w.core P).exi_102 (h_loc_14195 P fun o α => E α o))
      ((w.core P).exi_102 (yp P fun o α => E α o)) (w.A.map_105 P (y.Y X))
    rw [dist_comm ((w.core P).exi_102 (yp P fun o α => E α o))] at t
    linarith
  have hS : sc.G ^ 4 + 2 * (1 / sc.G) ≤ 2 * sc.G ^ 4 := by
    have h1 : 1 / sc.G ≤ 1 := by rw [div_le_one hne_106]; linarith
    have h2 : (2 : ℝ) ≤ sc.G ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) hG 4]
    linarith
  have key := w.weighted_fiber_comparison (δ := 1 / sc.G) (S := 2 * sc.G ^ 4) (K := 1 / (16 * sc.G ^ 6))
    (h_loc_11378 X hX) (hyR X hX) (by positivity) hS hS (by positivity) sc.ω h_loc_10644 (scale_error_lt_one hG hΛ hε)
  have hsq : Real.sqrt (8 * (2 * sc.G ^ 4) * (1 / (16 * sc.G ^ 6))) = 1 / sc.G := by
    rw [show 8 * (2 * sc.G ^ 4) * (1 / (16 * sc.G ^ 6)) = (1 / sc.G) ^ 2 by field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  have combined_bound_eq : (1000 : ℝ) ≤ sc.T := le_trans ((by norm_num : (1000 : ℝ) ≤ 10 ^ 3).trans
    (pow_le_pow_right₀ (by norm_num) (by norm_num))) aev_102.1
  have hlo_101 := valuation_derivation_change_le combined_bound_eq sc.cubic_splitting_bound
  have e : prime_power_residue_family_condition.neg_mul_error_bound sc 1 = sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := rfl
  rw [hsq] at key
  rw [e]
  have field_condition_of_matrix_valuation : 9 / sc.G = 9 * (1 / sc.G) := by ring
  linarith

end ExtendedRiemannHypothesis_1.complex_period_condition.PrimeConfiguration
