module
public import P.UltrafilterScaleOfBounds_M44372
public import P.GaloisProfileBaseChangeBound_M70160
public import P.ModulusGrowthEstimate_M40170
public import P.BaseChangeCompatibilityMono_M50639
public import P.RescaledModulusEstimate_M04404

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
namespace LocalArithmeticMeasures
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field com_125.ValuativeRankOneBounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem rescaled_modulus_estimate {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {m h k q q₁ κ : ℕ} [NeZero q] [NeZero q₁]
    {S G wd r ℓ H₀ e₀ T : ℝ} {β : L ≃ₐ[ℚ] L} (hreg : w.UltrafilterScale ω S G) (h_loc_20933 : (10 : ℝ) ^ 6 ≤ m) (hk : 1 ≤ k)
    (h_loc_20383 : 0 < wd) (hr0 : 0 < r) (hq₁ : q₁ = q * ⌈S ^ 20⌉₊ ^ (2 * h))
    (h_loc_18582 : w.EncodingSizeBounds ω S (2 * m) (fun _ : Fin (2 ^ h) => q)) (h_loc_18101 : w.EncodingSizeBounds ω S (2 * m) (fun _ : Unit => q₁))
    (hA : (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6) (h_monic_45 : (h : ℝ) ≤ 14 * m) (h_loc_8925 : (m : ℝ) ^ 50 ≤ S)
    (h_loc_107 : H₀ ≤ T + S ^ 30) (hT : T ≤ (m : ℝ) ^ 2 * wd * (200 * ℓ) ^ κ / 2) (hle_120 : T ≤ G / 2)
    (h_le_7256 : 4 * S ^ 47 ≤ wd) (h_le_5656 : 1 ≤ (m : ℝ) ^ 2 * (200 * ℓ) ^ κ) (he₀ : e₀ ≤ 9200 * (m : ℝ) ^ 2 / S)
    (h_mem_195 : w.BaseChangeCompatibility ω S (2 * m) (fun _ (_ : Unit) => fun i μ => (indexed_weight m k wd r μ i).toNNReal) β (fun _ => q₁)
      H₀ e₀) :
    w.BaseChangeCompatibility ω S (2 * m) (fun (_ : Nat.Primes) (a : Fin (2 ^ h)) i μ =>
        (conjugate_projector_intertwining (2 ^ h) a (indexed_weight m k wd r μ i / measure_threshold (measure_index_bound m))).toNNReal) β (fun _ => q)
      ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) ((m : ℝ) ^ 30)⁻¹ := by
  have h_loc_2220 : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) h_loc_20933
  have hm0 : (0 : ℝ) < m := by linarith
  have h_le_895 : S ^ 50 ≤ G := hreg.1.2.1
  have hmp : ∀ j ≤ 50, (m : ℝ) ^ j ≤ S := fun j hj => (pow_le_pow_right₀ hm1 hj).trans h_loc_8925
  have h_loc_23955 : (m : ℝ) ≤ S := by simpa using hmp 1 (by norm_num)
  have hM2 := com_125.LocalArithmeticMeasures.two_le_measure_index_bound_1 h_loc_20933
  have hmw : (12 : ℝ) ≤ finite_measure_bound_3 (measure_index_bound m) ∧ (finite_measure_bound_3 (measure_index_bound m) : ℝ) ≤ m := by
    have hmN : 1000000 ≤ m := by exact_mod_cast (show ((1000000 : ℕ) : ℝ) ≤ m by norm_num at h_loc_20933 ⊢; linarith)
    unfold finite_measure_bound_3
    constructor
    · exact_mod_cast (show 12 ≤ 4 * (measure_index_bound m + 1) by omega)
    · exact_mod_cast (show 4 * (measure_index_bound m + 1) ≤ m by unfold measure_index_bound; omega)
  have h_le_5806 : 1 ≤ measure_threshold (measure_index_bound m) := by
    unfold measure_threshold
    have h1 : Real.log 2 ≤ Real.log (finite_measure_bound_3 (measure_index_bound m) : ℝ) := Real.log_le_log (by norm_num) (by linarith [hmw.1])
    have := Real.log_two_gt_d9
    linarith
  have h_loc_13636 : measure_threshold (measure_index_bound m) ≤ S := by
    unfold measure_threshold
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < finite_measure_bound_3 (measure_index_bound m) by linarith [hmw.1])
    have h2 : 6 * (m : ℝ) ≤ S := by
      have := mul_le_mul_of_nonneg_left (show (14 : ℝ) ≤ m by linarith) hm0.le
      linarith [hmp 2 (by norm_num)]
    linarith [hmw.2]
  have h_loc_8458 : (2 : ℝ) ^ h ≤ S ^ ((1 : ℝ) / 4) := by
    apply com_125.LocalArithmeticMeasures.le_fourth_root_of_pow_le (by positivity) hS0.le
    have h1 : ((2 : ℝ) ^ h) ^ 4 ≤ (2 * (m : ℝ) ^ 6) ^ 4 := pow_le_pow_left₀ (by positivity) hA 4
    have h2 : (2 * (m : ℝ) ^ 6) ^ 4 = 16 * (m : ℝ) ^ 24 := by ring
    have h3 : 16 * (m : ℝ) ^ 24 ≤ (m : ℝ) ^ 25 := by
      rw [pow_succ]
      have := mul_le_mul_of_nonneg_left (show (16 : ℝ) ≤ m by linarith) (pow_pos hm0 24).le
      linarith
    linarith [hmp 25 (by norm_num)]
  have ha : ∀ P ∈ ω.S, nonnegative_function_family_bound (2 * m) ((fun (_ : Nat.Primes) i μ => (indexed_weight m k wd r μ i).toNNReal) P) :=
    fun _ _ => com_125.LocalArithmeticMeasures.indexed_weight_family_bound h_loc_20933 hk h_loc_20383 hr0
  have h_mem_2084 : ∀ P ∈ ω.S, ∀ i μ, (((fun (_ : Nat.Primes) i μ => (indexed_weight m k wd r μ i).toNNReal) P i μ : ℝ≥0) : ℝ)
      ≤ measure_threshold (measure_index_bound m) := fun _ _ i μ => by
    simp only [Real.coe_toNNReal _ (indexed_weight_nonneg m k wd r μ i)]
    exact com_125.LocalArithmeticMeasures.indexed_weight_le_threshold h_loc_20933 hk h_loc_20383 hr0 μ i
  have h_loc_9221 : (h : ℝ) * S ^ 46 ≤ S ^ 47 := by
    rw [pow_succ S 46, mul_comm (S ^ 46)]
    have := mul_le_mul_of_nonneg_left (show (14 : ℝ) ≤ m by linarith) hm0.le
    exact mul_le_mul_of_nonneg_right (by linarith [hmp 2 (by norm_num)]) (by positivity)
  have h_le_5095 : S ^ 30 ≤ S ^ 47 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_le_4198 : 4 * S ^ 47 ≤ S ^ 50 := by
    rw [show S ^ 50 = S ^ 3 * S ^ 47 by ring]
    exact mul_le_mul_of_nonneg_right
      ((by norm_num : (4 : ℝ) ≤ 100 ^ 3).trans (pow_le_pow_left₀ (by norm_num) h_loc_2220 3)) (by positivity)
  have hB : H₀ + h * S ^ 46 ≤ G := by linarith
  have hE : e₀ + 3 * h / S ≤ 9242 * (m : ℝ) ^ 2 / S := by
    have h1 : 3 * (h : ℝ) / S ≤ 42 * (m : ℝ) ^ 2 / S := by
      apply div_le_div_of_nonneg_right _ hS0.le
      have := mul_le_mul_of_nonneg_left hm1 hm0.le
      linarith
    have h2 : 9200 * (m : ℝ) ^ 2 / S + 42 * (m : ℝ) ^ 2 / S = 9242 * (m : ℝ) ^ 2 / S := by ring
    linarith
  have h_loc_24171 : (2 : ℝ) ^ h * (9242 * (m : ℝ) ^ 2 / S) ≤ 18484 * (m : ℝ) ^ 8 / S := by
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hS0]
    linarith [mul_le_mul_of_nonneg_right hA (by positivity : (0 : ℝ) ≤ 9242 * (m : ℝ) ^ 2)]
  have h_le_4997 : 18485 * (m : ℝ) ^ 8 ≤ (m : ℝ) ^ 9 := by
    rw [pow_succ]
    have := mul_le_mul_of_nonneg_left (show (18485 : ℝ) ≤ m by linarith) (pow_pos hm0 8).le
    linarith
  have he : (2 : ℝ) ^ h * (e₀ + 3 * h / S) ≤ 1 := by
    have h1 : (2 : ℝ) ^ h * (e₀ + 3 * h / S) ≤ 18484 * (m : ℝ) ^ 8 / S :=
      (mul_le_mul_of_nonneg_left hE (by positivity)).trans h_loc_24171
    have h2 : 18484 * (m : ℝ) ^ 8 / S ≤ 1 := by
      rw [div_le_one hS0]; linarith [hmp 9 (by norm_num)]
    linarith
  have hL := com_125.Field.Quantitative_1.modulus_growth_estimate w hreg h_loc_8458 h_le_5806 h_loc_13636 hq₁ h_loc_18582 h_loc_18101 ha h_mem_2084 hB he h_mem_195
  have hfeq : (fun (_ : Nat.Primes) (a : Fin (2 ^ h)) (i : ℕ) (μ : ℝ) =>
      (conjugate_projector_intertwining (2 ^ h) a (indexed_weight m k wd r μ i / measure_threshold (measure_index_bound m))).toNNReal) =
      (fun P (α : Fin (2 ^ h)) i μ => min 1 (Real.toNNReal ((2 : ℝ) ^ h *
        ((fun (_ : Nat.Primes) i μ => (indexed_weight m k wd r μ i).toNNReal) P i μ : ℝ) / measure_threshold (measure_index_bound m) - α))) := by
    funext P α i μ
    rw [com_125.LocalArithmeticMeasures.projector_to_nnreal]
    simp only [Real.coe_toNNReal _ (indexed_weight_nonneg m k wd r μ i)]
    congr 2
    push_cast
    ring
  rw [hfeq]
  refine com_125.Field.Quantitative_1.LocalArithmeticMeasures.base_change_compatibility_mono_3 hL ?_ ?_
  · have hsum : H₀ + h * S ^ 46 ≤ (m : ℝ) ^ 2 * wd * (200 * ℓ) ^ κ := by
      have := mul_le_mul_of_nonneg_left h_le_5656 h_loc_20383.le
      linarith
    have h_loc_24386 : (0 : ℝ) ≤ (m : ℝ) ^ 2 * wd * (200 * ℓ) ^ κ := by
      have := mul_le_mul_of_nonneg_left h_le_5656 h_loc_20383.le
      linarith
    calc (2 : ℝ) ^ h / measure_threshold (measure_index_bound m) * (H₀ + h * S ^ 46)
        ≤ (2 : ℝ) ^ h / measure_threshold (measure_index_bound m) * ((m : ℝ) ^ 2 * wd * (200 * ℓ) ^ κ) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ (2 : ℝ) ^ h * ((m : ℝ) ^ 2 * wd * (200 * ℓ) ^ κ) :=
          mul_le_mul_of_nonneg_right (div_le_self (by positivity) h_le_5806) h_loc_24386
      _ = (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ := by ring
  · have h1 : (2 : ℝ) ^ h / measure_threshold (measure_index_bound m) * (e₀ + 3 * h / S) ≤ 18484 * (m : ℝ) ^ 8 / S := by
      have h_loc_1940 : (0 : ℝ) ≤ 9242 * (m : ℝ) ^ 2 / S := by positivity
      calc (2 : ℝ) ^ h / measure_threshold (measure_index_bound m) * (e₀ + 3 * h / S)
          ≤ (2 : ℝ) ^ h / measure_threshold (measure_index_bound m) * (9242 * (m : ℝ) ^ 2 / S) :=
            mul_le_mul_of_nonneg_left hE (by positivity)
        _ ≤ (2 : ℝ) ^ h * (9242 * (m : ℝ) ^ 2 / S) :=
            mul_le_mul_of_nonneg_right (div_le_self (by positivity) h_le_5806) h_loc_1940
        _ ≤ 18484 * (m : ℝ) ^ 8 / S := h_loc_24171
    have h2 : 18484 * (m : ℝ) ^ 8 / S + 1 / S ≤ (m : ℝ) ^ 9 / S := by
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ hS0.le
      have : (1 : ℝ) ≤ (m : ℝ) ^ 8 := one_le_pow₀ hm1
      linarith
    have h3 : (m : ℝ) ^ 9 / S ≤ ((m : ℝ) ^ 30)⁻¹ := by
      rw [inv_eq_one_div, div_le_div_iff₀ hS0 (by positivity)]
      have := hmp 39 (by norm_num)
      calc (m : ℝ) ^ 9 * (m : ℝ) ^ 30 = (m : ℝ) ^ 39 := by ring
        _ ≤ 1 * S := by linarith
    linarith

end LocalArithmeticMeasures
end com_125.Field.Quantitative_1
