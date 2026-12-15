module
public import P.MeasureParameterBounds_M06398
public import P.ConjugateProjectorIntertwining_M38376
public import P.ErrorBoundTransform_M77087
public import P.ScaleFactorLeOne_M74296
public import P.IndexedWeightNonneg_M08063
public import P.ModulusGrowthEstimate_M00877
public import P.SumLogBlockBoundsLe_M38359
public import P.ValuationBoundNearUnity_M34558
public import P.AuxiliaryParametersSucc_M57924
public import P.LogMeasureErrorBounds_M23714

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
namespace LocalArithmeticMeasures
open com_125.ValuativeRankOneBounds


theorem rescaled_modulus_estimate {w : FlatUltrafilterModel} {ω : indexed_polynomial_family_parameter_condition} {m h k q q₁ κ : ℕ} [NeZero q] [NeZero q₁]
    {S G wd r ℓ H₀ e₀ T : ℝ} (hreg : UltrafilterScale ω S G) (h_loc_20933 : (10 : ℝ) ^ 6 ≤ m) (hk : 1 ≤ k) (h_loc_20383 : 0 < wd)
    (hr0 : 0 < r) (hq₁ : q₁ = q * ⌈S ^ 20⌉₊ ^ (2 * h))
    (h_loc_18582 : EncodingSizeBounds ω S (2 * m) (fun _ : Fin (2 ^ h) => q)) (h_loc_18101 : EncodingSizeBounds ω S (2 * m) (fun _ : Unit => q₁))
    (hA : (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6) (h_monic_45 : (h : ℝ) ≤ 14 * m) (h_loc_8925 : (m : ℝ) ^ 50 ≤ S)
    (h_loc_107 : H₀ ≤ T + S ^ 30) (hT : T ≤ (m : ℝ) ^ 2 * wd * (200 * ℓ) ^ κ / 2) (hle_120 : T ≤ G / 2)
    (h_le_7256 : 4 * S ^ 47 ≤ wd) (h_le_5656 : 1 ≤ (m : ℝ) ^ 2 * (200 * ℓ) ^ κ) (he₀ : e₀ ≤ 9200 * (m : ℝ) ^ 2 / S)
    (h_mem_195 : w.BaseChangeCompatibility ω S (2 * m) (fun _ (_ : Unit) => fun i μ => (indexed_weight m k wd r μ i).toNNReal) (fun _ => q₁) H₀ e₀) :
    w.BaseChangeCompatibility ω S (2 * m) (fun (_ : Nat.Primes) (a : Fin (2 ^ h)) i μ =>
        (conjugate_projector_intertwining (2 ^ h) a (indexed_weight m k wd r μ i / measure_threshold (measure_index_bound m))).toNNReal) (fun _ => q)
      ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) ((m : ℝ) ^ 30)⁻¹ := by
  have h_loc_2220 : (100 : ℝ) ≤ S := hreg.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) h_loc_20933
  have hm0 : (0 : ℝ) < m := by linarith
  have h_le_895 : S ^ 50 ≤ G := hreg.2.1
  have hmp : ∀ j ≤ 50, (m : ℝ) ^ j ≤ S := fun j hj => (pow_le_pow_right₀ hm1 hj).trans h_loc_8925
  have h_loc_23955 : (m : ℝ) ≤ S := by simpa using hmp 1 (by norm_num)
  have hM2 := two_le_measure_index_bound_1 h_loc_20933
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
    apply le_fourth_root_of_pow_le (by positivity) hS0.le
    have h1 : ((2 : ℝ) ^ h) ^ 4 ≤ (2 * (m : ℝ) ^ 6) ^ 4 := pow_le_pow_left₀ (by positivity) hA 4
    have h2 : (2 * (m : ℝ) ^ 6) ^ 4 = 16 * (m : ℝ) ^ 24 := by ring
    have h3 : 16 * (m : ℝ) ^ 24 ≤ (m : ℝ) ^ 25 := by
      rw [pow_succ]
      have := mul_le_mul_of_nonneg_left (show (16 : ℝ) ≤ m by linarith) (pow_pos hm0 24).le
      linarith
    linarith [hmp 25 (by norm_num)]
  have ha : ∀ P ∈ ω.S, nonnegative_function_family_bound (2 * m) ((fun (_ : Nat.Primes) i μ => (indexed_weight m k wd r μ i).toNNReal) P) :=
    fun _ _ => indexed_weight_family_bound h_loc_20933 hk h_loc_20383 hr0
  have h_mem_2084 : ∀ P ∈ ω.S, ∀ i μ, (((fun (_ : Nat.Primes) i μ => (indexed_weight m k wd r μ i).toNNReal) P i μ : ℝ≥0) : ℝ)
      ≤ measure_threshold (measure_index_bound m) := fun _ _ i μ => by
    simp only [Real.coe_toNNReal _ (indexed_weight_nonneg m k wd r μ i)]
    exact indexed_weight_le_threshold h_loc_20933 hk h_loc_20383 hr0 μ i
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
  have hL := modulus_growth_estimate w hreg h_loc_8458 h_le_5806 h_loc_13636 hq₁ h_loc_18582 h_loc_18101 ha h_mem_2084 hB he h_mem_195
  have hfeq : (fun (_ : Nat.Primes) (a : Fin (2 ^ h)) (i : ℕ) (μ : ℝ) =>
      (conjugate_projector_intertwining (2 ^ h) a (indexed_weight m k wd r μ i / measure_threshold (measure_index_bound m))).toNNReal) =
      (fun P (α : Fin (2 ^ h)) i μ => min 1 (Real.toNNReal ((2 : ℝ) ^ h *
        ((fun (_ : Nat.Primes) i μ => (indexed_weight m k wd r μ i).toNNReal) P i μ : ℝ) / measure_threshold (measure_index_bound m) - α))) := by
    funext P α i μ
    rw [projector_to_nnreal]
    simp only [Real.coe_toNNReal _ (indexed_weight_nonneg m k wd r μ i)]
    congr 2
    push_cast
    ring
  rw [hfeq]
  refine base_change_compatibility_mono_3 hL ?_ ?_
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

theorem logarithmic_scale_interval_bound {m k B c Y : ℕ} {S G wd r ℓ : ℝ} (h_loc_20933 : (10 : ℝ) ^ 6 ≤ m)
    (hr : r ∈ Set.Icc (1 / 2 : ℝ) 2) (h_loc_16581 : 1 ≤ wd) (hℓ : 200 ≤ ℓ) (h_le_4430 : Real.log m ≤ ℓ) (h_le_3233 : ℓ ≤ m)
    (h_le_2361 : ℓ ^ (c + 3) ≤ m) (hB : B ∈ Finset.Icc 2 (measure_index_bound m)) (hsq : (m : ℝ) ^ 4 ≤ Real.sqrt S)
    (h_loc_5545 : (m : ℝ) ^ 4 ≤ S) (hS1 : 1 ≤ S) (matrix_comparison_of_local_data : (0 : ℝ) < k) (h_loc_11131 : (k : ℝ) * ((k : ℝ) * S) ^ c ≤ wd)
    (hXY : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ c ≤ Y) (hG : (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 ≤ G) :
    2 ≤ B + 5 ∧ 2 * (B + 5) + 5 ≤ 2 * m ∧ ((valuation_bound_near_unity B : ℕ) : ℝ) ≤ Real.sqrt S ∧
      ((k : ℝ) * S) ^ c ≤ weighted_radius_bound m wd r B / k ∧ weighted_radius_bound m wd r B ^ c ≤ Y ∧ weighted_radius_bound m wd r B ^ 3 ≤ G ∧
      (((Real.log (1 + 1 / (B : ℝ)) * (8 * measure_bound B) * add_five_div_add_one B).toNNReal : ℝ≥0) : ℝ) ≤ S ∧
      (((Real.log (1 + 1 / (B : ℝ)) * (8 * measure_bound B) * add_five_div_add_one B).toNNReal : ℝ≥0) : ℝ) *
        (10 * (valuation_bound_near_unity B : ℝ) / S) ≤ 1 / 2 ∧
      (valuation_bound_near_unity B : ℝ) * weighted_radius_bound m wd r B * (2 * m * ℓ ^ 2) * ℓ ^ c ≤ G := by
  obtain ⟨submodule_independence, h_le_2943⟩ := Finset.mem_Icc.mp hB
  have hmN : 1000000 ≤ m := by exact_mod_cast (show ((1000000 : ℕ) : ℝ) ≤ m by norm_num at h_loc_20933 ⊢; linarith)
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) h_loc_20933
  have hm0 : (0 : ℝ) < m := by linarith
  have h_ne_zero_134 : (0 : ℝ) ≤ ℓ := by linarith
  have h_loc_20383 : (0 : ℝ) < wd := by linarith
  have weight_le : B ≤ m := by unfold measure_index_bound at h_le_2943; omega
  have h_loc_5119 : (B : ℝ) ≤ m := by exact_mod_cast weight_le
  have h_loc_9973 : (2 : ℝ) ≤ B := by exact_mod_cast submodule_independence
  have h_le_7457 : Real.log B ≤ ℓ := (Real.log_le_log (by linarith) h_loc_5119).trans h_le_4430
  have hN := valuation_bound_le_sq_mul_log submodule_independence hℓ h_le_7457
  obtain ⟨h_ne_zero_699, hW⟩ := log_measure_error_bounds submodule_independence
  obtain ⟨h_arg_12802, h_arg_4039⟩ := weighted_radius_bounds h_loc_20933 submodule_independence h_le_2943 hr h_loc_20383
  rw [Real.coe_toNNReal _ h_ne_zero_699]
  have h_le_1274 : 0 ≤ weighted_radius_bound m wd r B := by linarith
  have h_le_6699 : weighted_radius_bound m wd r B ≤ 2 * m * wd := by
    have h1 : 3 * m * wd / B ≤ 3 * m * wd / 2 := div_le_div_of_nonneg_left (by positivity) (by norm_num) h_loc_9973
    have h2 : (0 : ℝ) ≤ m * wd := by positivity
    linarith
  have h_loc_9943 : (B : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) h_loc_5119 2
  have h_loc_4948 : (valuation_bound_near_unity B : ℝ) ≤ 91 * (m : ℝ) ^ 2 * ℓ := by
    have := mul_le_mul_of_nonneg_right h_loc_9943 h_ne_zero_134
    linarith
  have lie_103 : (0 : ℝ) ≤ valuation_bound_near_unity B := Nat.cast_nonneg _
  have h_loc_14161 : Real.log (1 + 1 / (B : ℝ)) * (8 * measure_bound B) * add_five_div_add_one B * valuation_bound_near_unity B ≤ 910 * ℓ := by
    have h1 := mul_le_mul hW hN lie_103 (by positivity)
    have h2 : 10 / (B : ℝ) ^ 2 * (91 * (B : ℝ) ^ 2 * ℓ) = 910 * ℓ := by
      field_simp; ring
    linarith
  have thr_100 : 91 * (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 4 := by
    rw [pow_succ _ 3, mul_comm ((m : ℝ) ^ 3)]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have par_101 : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hm1 hm0.le
    linarith
  have h_le_6046 : 91 * (m : ℝ) ^ 2 * ℓ ≤ 91 * (m : ℝ) ^ 3 := by
    have := mul_le_mul_of_nonneg_left h_le_3233 (by positivity : (0 : ℝ) ≤ 91 * (m : ℝ) ^ 2)
    linarith
  have hX1 : (1 : ℝ) ≤ 4 * ((m : ℝ) ^ 2 * wd) := by
    have := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1 : (1 : ℝ) ≤ (m : ℝ) ^ 2) h_loc_16581
    linarith
  have h_loc_18542 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 := by
    have := mul_le_mul_of_nonneg_left hm1 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 2)
    rw [pow_succ _ 2]; linarith
  have hmm : 200 * (m : ℝ) ≤ (m : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_right (show (200 : ℝ) ≤ m by linarith) hm0.le
    rw [sq]; linarith
  have h_le_5742 : 18200 * (m : ℝ) ≤ S := by linarith
  have h_le_1687 : weighted_radius_bound m wd r B ≤ 4 * ((m : ℝ) ^ 2 * wd) := by
    have := mul_le_mul_of_nonneg_right par_101 h_loc_20383.le
    linarith
  refine ⟨by omega, by unfold measure_index_bound at h_le_2943; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · rw [le_div_iff₀ matrix_comparison_of_local_data]
    linarith
  · refine (pow_le_pow_left₀ h_le_1274 ?_ c).trans hXY
    have := mul_le_mul_of_nonneg_left hS1 (by positivity : (0 : ℝ) ≤ 4 * ((m : ℝ) ^ 2 * wd))
    linarith
  · calc weighted_radius_bound m wd r B ^ 3 ≤ (4 * ((m : ℝ) ^ 2 * wd)) ^ 3 := pow_le_pow_left₀ h_le_1274 h_le_1687 3
      _ ≤ (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 := pow_le_pow_right₀ hX1 (by norm_num)
      _ ≤ G := hG
  · have finsupp_identity : (4 : ℝ) ≤ (B : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h_loc_9973 2
      norm_num at this ⊢; linarith
    have h1 : 10 / (B : ℝ) ^ 2 ≤ 10 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) finsupp_identity
    linarith
  · have h1 : Real.log (1 + 1 / (B : ℝ)) * (8 * measure_bound B) * add_five_div_add_one B * (10 * (valuation_bound_near_unity B : ℝ) / S) =
        10 * (Real.log (1 + 1 / (B : ℝ)) * (8 * measure_bound B) * add_five_div_add_one B * valuation_bound_near_unity B) / S := by ring
    rw [h1, div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left h_le_3233 (by norm_num : (0 : ℝ) ≤ 18200)
    linarith
  · have h_loc_8439 : (0 : ℝ) ≤ 2 * m * ℓ ^ 2 := by positivity
    have h_loc_25018 : (0 : ℝ) ≤ ℓ ^ c := pow_nonneg  h_ne_zero_134 c
    have s1 : (valuation_bound_near_unity B : ℝ) * weighted_radius_bound m wd r    B ≤ (91 * (m : ℝ) ^ 2 * ℓ) * (2 * m * wd) :=
      mul_le_mul h_loc_4948 h_le_6699 h_le_1274 (by positivity)
    have s2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right s1 h_loc_8439) h_loc_25018
    have e1 : (91 * (m : ℝ) ^ 2 * ℓ) * (2 * m     * wd) * (2 * m * ℓ ^ 2) * ℓ ^ c =
        364 * (m : ℝ) ^ 4 * wd * ℓ ^ (c + 3) :=   by ring
    have mul_vec_eq_zero_of_det_ne_zero := mul_le_mul_of_nonneg_left h_le_2361 (by positivity : (0 : ℝ) ≤ 364 * (m : ℝ) ^ 4 * wd)
    have hA : (2 : ℝ) ≤ (m : ℝ) ^ 3 * wd ^ 3 :=   by
      have h1 : (2 : ℝ) ≤ (m : ℝ) ^ 3 := by linarith
      have h2 : (1 : ℝ) ≤ wd ^ 3 := one_le_pow₀   h_loc_16581
      have := mul_le_mul h1 h2 (by norm_num) (by  positivity)
      linarith
    have determinant_product_equations_of_pos := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 5 * wd)
    have e2 : (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 = 256  * ((m : ℝ) ^ 5 * wd * ((m : ℝ) ^ 3 * wd ^ 3)) := by ring
    have spe_100 : 364 * (m : ℝ) ^ 4 * wd * m = 364 * ((m : ℝ) ^ 5 * wd) := by ring
    have h_loc_24386 : (0 : ℝ) ≤ (m : ℝ) ^ 5 * wd := by positivity
    calc (valuation_bound_near_unity B : ℝ) * weighted_radius_bound m wd r B *     (2 * m * ℓ ^ 2) * ℓ ^ c
        ≤ (91 * (m : ℝ) ^ 2 * ℓ) * (2 * m * wd)   * (2 * m * ℓ ^ 2) * ℓ ^ c := s2
      _ = 364 * (m : ℝ) ^ 4 * wd * ℓ ^ (c + 3)    := e1
      _ ≤ 364 * (m : ℝ) ^ 4 * wd * m := mul_vec_eq_zero_of_det_ne_zero
      _ = 364 * ((m : ℝ) ^ 5 * wd) := spe_100
      _ ≤ 256 * ((m : ℝ) ^ 5 * wd * ((m : ℝ) ^    3 * wd ^ 3)) := by linarith
      _ = (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 := e2.symm
      _ ≤ G := hG

end LocalArithmeticMeasures
end com_125
