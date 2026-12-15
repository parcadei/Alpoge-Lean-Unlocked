module
public import P.WeightedFiberEstimateOfEntropy_M61922
public import P.DistResidueMapLe_M30227
public import P.UltrascaleModulusTransfer_M85908
public import P.ProjectionActionEqZeroOfLoc_M30268

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
namespace com_125.FinitePrimeSets_1
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone

theorem quotient_entropy_le {κ : Type} [Fintype κ] [DecidableEq κ] {q : ℕ} [NeZero q] (L : κ → characteristic_locus → ZMod q)
    (hL : siegel_uniformization_1 fun ω k => L k ω) (Ω : κ → ℕ) :
    H (fun ω k => (L k ω).val / Ω k) ≤ Fintype.card κ * Real.log q := by
  have h1 : H (fun ω k => (L k ω).val / Ω k) ≤ H (fun ω k => L k ω) :=
    entropy_le_of_observable hL.1 (fun ω ω' h => by
      funext k
      have := congrFun h k
      simp only [this])
  refine h1.trans (le_of_eq ?_)
  rw [hL.H]
  simp [Fintype.card_fun, ZMod.card, Real.log_pow]

theorem product_quotient_entropy_le {σ : Type} [Fintype σ] [DecidableEq σ] {N q : ℕ} [NeZero q] (L : σ × Fin N → characteristic_locus → ZMod q)
    (hL : siegel_uniformization_1 fun ω k => L k ω) (Ω : σ → ℕ) {z : ℝ} (hq : Real.log q ≤ z) :
    H (fun ω (k : σ × Fin N) => (L k ω).val / Ω k.1) ≤ Fintype.card σ * N * z := by
  refine (quotient_entropy_le L hL (fun k => Ω k.1)).trans ?_
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left hq (by positivity)

theorem sum_smul_action_eq_zero {A : DenseRationalPlaceSystem} {κ : Type} [Fintype κ] (S : κ → A.M.F) (F : A.M.F) (t : ℝ≥0)
    (hS : ∀ k, (S k).mul_volume_ball_le_lintegral_of_circle_average = 0) (hF : F.mul_volume_ball_le_lintegral_of_circle_average = 0) : (prime_power_fiber_scaling_finset_sum Finset.univ S ⊞₂ t • F).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  rw [Mri_100.filtration_sum_projection, Mri_100.residue_weight_eq_succ, hF, mul_zero, add_zero]
  unfold prime_power_fiber_scaling_finset_sum
  generalize (Finset.univ : Finset κ).toList = l
  induction l with
  | nil => exact Mri_100.projection_eq_zero_of_galois
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [Mri_100.filtration_sum_projection, hS i, ih, add_zero]

theorem finite_observable_scale_bound (w : FlatUltrafilterModel) {Γ : Type} {Z : characteristic_locus → Γ} (int_109 : Loc Z) (r : ℝ≥0) {K z T T' N R δ : ℝ}
    {m : ℕ} (h_mem_1333 : H Z ≤ K * z) (hK1 : 1 ≤ K) (hK : K ≤ T * N) (h_loc_8439 : 0 ≤ z) (h_loc_16434 : z ≤ T) (hT : 100 ≤ T)
    (hN1 : 1 ≤ N) (hR1 : 1 ≤ R) (hT' : T' = T ^ 20) (hδ : δ = T'⁻¹) (hr1 : 1 ≤ (r : ℝ))
    (rea_104 : (r : ℝ) ≤ 2 * T ^ 3) (hm : 2 ≤ m) :
    w.WeightedFiberEstimate (r • witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) ((N * R * T') ^ m) (r * (2000 * (Real.sqrt (K * z) + 2))) δ := by
  have h_loc_21352 : 0 ≤ K * z := mul_nonneg (by linarith) h_loc_8439
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt (K * z) := ⟨_, rfl⟩
  rw [← hs]
  have hs0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg _
  have hsq : s ^ 2 = K * z := hs ▸ Real.sq_sqrt h_loc_21352
  have hM1 : 1 ≤ s + 1 := by linarith
  have h_loc_13571 : H Z ≤ (s + 1) ^ 2 := by nlinarith
  have pol_110 : 1 ≤ T := by linarith
  have h_le_6995 : 1 ≤ T' := by rw [hT']; exact one_le_pow₀ pol_110
  have h_lt_109 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 := by rw [hδ]; exact inv_le_one_of_one_le₀ h_le_6995
  have hr0 : (0 : ℝ) < r := by linarith
  have hδr : 0 < δ / r := div_pos h_lt_109 hr0
  have h_le_166 : δ / r ≤ 1 := (div_le_one hr0).mpr (hδ1.trans hr1)
  have hA := FlatUltrafilterModel.WeightedFiberEstimate.smul w (weighted_fiber_estimate_of_entropy w int_109 hM1 hδr h_le_166 h_loc_13571) r
  refine FlatUltrafilterModel.WeightedFiberEstimate.mono w hA ?_ ?_ ?_
  · have hz' : K * z ≤ T * N * T := by
      have := mul_le_mul hK h_loc_16434 h_loc_8439 (by positivity)
      linarith
    have hsle : s ≤ K * z + 1 := by nlinarith
    have hM2 : (s + 1) ^ 2 ≤ 4 * T ^ 2 * N := by nlinarith
    have e1 : (r : ℝ) * (10 * (s + 1) ^ 2 / (δ / r)) = 10 * (r : ℝ) ^ 2 * (s + 1) ^ 2 * T' := by
      rw [hδ]; field_simp
    have h_le_1936 : (160 : ℝ) ≤ T ^ 12 := le_trans (by nlinarith : (160 : ℝ) ≤ T ^ 2) (pow_le_pow_right₀ pol_110 (by norm_num))
    have h_le_8647 : 1 ≤ N * R * T' :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN1 hR1) h_le_6995
    rw [e1]
    calc 10 * (r : ℝ) ^ 2 * (s + 1) ^ 2 * T' ≤ 10 * (2 * T ^ 3) ^ 2 * (4 * T ^ 2 * N) * T' := by gcongr
      _ = (160 * T ^ 8) * (N * T') := by ring
      _ ≤ (N * T') * (N * T') := by
          have h : 160 * T ^ 8 ≤ N * T' := by
            rw [hT']
            calc 160 * T ^ 8 ≤ T ^ 12 * T ^ 8 := by gcongr
              _ = T ^ 20 := by ring
              _ ≤ N * T ^ 20 := le_mul_of_one_le_left (by positivity) hN1
          exact mul_le_mul_of_nonneg_right h (by positivity)
      _ ≤ (N * R * T') ^ 2 := by
          rw [sq]
          have : N * T' ≤ N * R * T' := by
            have h := mul_le_mul_of_nonneg_left hR1 (by linarith : (0 : ℝ) ≤ N)
            nlinarith
          exact mul_le_mul this this (by positivity) (by positivity)
      _ ≤ (N * R * T') ^ m := pow_le_pow_right₀ h_le_8647 hm
  · exact le_of_eq (by ring)
  · exact le_of_eq (by field_simp)

theorem cone_sum_le_add {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] (x y : X) :
    isi_100 (x ⊞₂ y) ≤ isi_100 x + isi_100 y := by
  have h := dist_translate_scaled_sum x y (0 : X) 0
  have h0 : (0 : X) ⊞₂ 0 = 0 := by simp
  rw [h0] at h
  exact h

theorem norm_finset_sum_le_1 {A : DenseRationalPlaceSystem} {κ : Type} (s : Finset κ) (S : κ → A.M.F) :
    isi_100 (prime_power_fiber_scaling_finset_sum s S) ≤ ∑ k ∈ s, isi_100 (S k) := by
  unfold prime_power_fiber_scaling_finset_sum
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (cone_sum_le_add _ _).trans (add_le_add le_rfl ih)

theorem family_energy_estimate {A : DenseRationalPlaceSystem} {κ : Type} [Fintype κ] (S : κ → A.M.F) (F : A.M.F) (r : ℝ≥0) {K z T : ℝ}
    (hS : ∀ k, isi_100 (S k) ≤ 2 * Real.sqrt (2 * T)) (hF : isi_100 F ^ 2 ≤ K * z) (hcard : (Fintype.card κ : ℝ) = K)
    (hK1 : 1 ≤ K) (h_loc_8439 : 0 ≤ z) (h_loc_16434 : z ≤ T) (hT : 100 ≤ T) (rea_104 : (r : ℝ) ≤ 2 * T ^ 3)
    (h_loc_21451 : (prime_power_fiber_scaling_finset_sum Finset.univ S ⊞₂ (2 * r) • F).mul_volume_ball_le_lintegral_of_circle_average = 0) :
    isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ S ⊞₂ (2 * r) • F).exists_maximal_ideal_of_valuation ≤ 10 * T ^ 4 * K := by
  rw [maximal_ideal_map_fixed h_loc_21451]
  have pol_110 : 1 ≤ T := by linarith
  have hsum : ∑ k, isi_100 (S k) ≤ K * (2 * Real.sqrt (2 * T)) := by
    calc ∑ k, isi_100 (S k) ≤ ∑ _k : κ, 2 * Real.sqrt (2 * T) := Finset.sum_le_sum fun k _ => hS k
      _ = K * (2 * Real.sqrt (2 * T)) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have h_loc_17881 : Real.sqrt (2 * T) ≤ 2 * T := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have h_le_363 : 1 ≤ K * T := one_le_mul_of_one_le_of_one_le hK1 pol_110
  have hFn : isi_100 F ≤ K * T := by
    have h1 : K * z ≤ (K * T) ^ 2 := by
      have : K * z ≤ K * T := mul_le_mul_of_nonneg_left h_loc_16434 (by linarith)
      nlinarith
    exact (pow_le_pow_iff_left₀ (matrix_norm_nonneg _) (by linarith) (by norm_num)).mp (hF.trans h1)
  have combined_bound_eq : (4 : ℝ) ≤ T ^ 3 := le_trans (by linarith) (le_self_pow₀ pol_110 (by norm_num))
  have integral_base_eq : 4 * T ≤ T ^ 4 := by
    calc 4 * T ≤ T ^ 3 * T := mul_le_mul_of_nonneg_right combined_bound_eq (by linarith)
      _ = T ^ 4 := by ring
  have hr0 : (0 : ℝ) ≤ r := r.2
  calc isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ S ⊞₂ (2 * r) • F) ≤ isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ S) + isi_100 ((2 * r) • F) := cone_sum_le_add _ _
    _ = isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ S) + 2 * r * isi_100 F := by rw [gauss_valuation_smul]; push_cast; ring
    _ ≤ K * (2 * (2 * T)) + 2 * (2 * T ^ 3) * (K * T) := by
        have h1 : isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ S) ≤ K * (2 * (2 * T)) :=
          (norm_finset_sum_le_1 _ _).trans (hsum.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)))
        have h2 : 2 * (r : ℝ) * isi_100 F ≤ 2 * (2 * T ^ 3) * (K * T) :=
          mul_le_mul (by linarith) hFn (matrix_norm_nonneg _) (by positivity)
        linarith
    _ = K * (4 * T) + 4 * T ^ 4 * K := by ring
    _ ≤ K * T ^ 4 + 4 * T ^ 4 * K := by gcongr
    _ ≤ 10 * T ^ 4 * K := by nlinarith [pow_nonneg (show (0 : ℝ) ≤ T by linarith) 4]

end com_125.FinitePrimeSets_1
