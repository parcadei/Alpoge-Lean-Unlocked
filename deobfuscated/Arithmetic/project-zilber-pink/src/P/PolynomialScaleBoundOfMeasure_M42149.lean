module
public import P.UltrafilterScaleOfBounds_M44372
public import P.GaloisMeasureCondition_M50202
public import P.ScaleFactorLeOne_M48522
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.BaseChangeCompatibilityMono_M50639
public import P.RescaledModulusEstimate_M42363
public import P.PolynomialScaleBoundOfMeasure_M07717

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field com_125.ValuativeRankOneBounds

set_option maxHeartbeats 800000 in
open com_125.LocalArithmeticMeasures in
theorem polynomial_scale_bound_of_measure (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hR : galois_measure_condition L) :
    ∃ κ : ℕ, 10 ≤ κ ∧
    ∀ (w : FlatUltrafilterModel L) (ω : indexed_polynomial_family_parameter_condition) (β : L ≃ₐ[ℚ] L) (g : FiniteSetWithZeroAndFinset) (Lp m h k Y q : ℕ) [NeZero q] (ℓ S G wd r : ℝ),
      w.local_ball_estimate κ ω g Lp m h k Y ℓ S G wd → r ∈ Set.Icc (1 / 2 : ℝ) 2 → polynomial_scale_bound κ ω m ℓ S wd (2 * m) q →
      w.BaseChangeCompatibility ω S (2 * m) (fun (_ : Nat.Primes) (a : Fin (2 ^ h)) i μ =>
          (conjugate_projector_intertwining (2 ^ h) a (indexed_weight m k wd r μ i / measure_threshold (measure_index_bound m))).toNNReal) β (fun _ => q)
        ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) ((m : ℝ) ^ 30)⁻¹ := by
  obtain ⟨c, hc⟩ := exists_weighted_measure_parameters L hR
  refine ⟨c + 50, by omega, ?_⟩
  intro w ω β g Lp m h k Y q _ ℓ S G wd r h_arg_9479 hr contains_special_linear_2
  have h_le_8075 := h_arg_9479.1
  have hreg := h_arg_9479.ultrafilter_scale_of_bounds
  have h_loc_5190 := h_le_8075.ultrafilter_scale_of_bounds
  have h_loc_2220 : (100 : ℝ) ≤ S := h_loc_5190.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have h_loc_20933 : (10 : ℝ) ^ 6 ≤ m := h_le_8075.m_ge
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) h_loc_20933
  have hm0 : (0 : ℝ) < m := by linarith
  have h_loc_8925 : ∀ j ≤ 40 * (c + 50), (m : ℝ) ^ j ≤ S := fun j hj => (pow_le_pow_right₀ hm1 hj).trans h_le_8075.bound_refl
  have h_loc_23955 : (m : ℝ) ≤ S := by simpa using h_loc_8925 1 (by omega)
  have hℓ : (200 : ℝ) ≤ ℓ := h_le_8075.log_bound_3
  have h_le_4430 : Real.log m ≤ ℓ := (Real.log_le_log hm0 h_loc_23955).trans h_le_8075.log_estimate_5
  have h_loc_8110 : (1 : ℝ) ≤ 200 * ℓ := by linarith
  have h_le_6753 : (200 * ℓ) ^ (c + 50) ≤ m := h_le_8075.log_sum_identity
  have h_le_3233 : ℓ ≤ m := by
    have : 200 * ℓ ≤ (200 * ℓ) ^ (c + 50) := by
      simpa using pow_le_pow_right₀ h_loc_8110 (show 1 ≤ c + 50 by omega)
    linarith
  have h_le_2361 : ℓ ^ (c + 3) ≤ m := by
    have h1 : ℓ ^ (c + 3) ≤ (200 * ℓ) ^ (c + 3) := pow_le_pow_left₀ (by linarith) (by linarith) _
    exact h1.trans ((pow_le_pow_right₀ h_loc_8110 (by omega)).trans h_le_6753)
  have h_le_8200 : 24000 * ℓ ^ (c + 4) ≤ (200 * ℓ) ^ (c + 50) := by
    have h1 : (200 * ℓ) ^ (c + 4) ≤ (200 * ℓ) ^ (c + 50) := pow_le_pow_right₀ h_loc_8110 (by omega)
    have h2 : (200 : ℝ) ^ 4 ≤ 200 ^ (c + 4) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : 0 ≤ ℓ ^ (c + 4) := by positivity
    rw [mul_pow] at h1
    nlinarith
  have h_le_8521 : ℓ ^ (c + 4) ≤ (m : ℝ) ^ 2 := by
    rw [pow_succ, sq]
    exact mul_le_mul h_le_2361 h_le_3233 (by linarith) (by linarith)
  have h_loc_17689 : (1 : ℝ) ≤ S ^ (c + 50) := one_le_pow₀ hS1
  have val_151 : (1 : ℝ) ≤ k := h_loc_17689.trans h_le_8075.scale_pow_le_current_index_1
  have h_le_7373 : 1 ≤ k := by exact_mod_cast val_151
  have matrix_comparison_of_local_data : (0 : ℝ) < k := by linarith
  have h_loc_23756 : (1 : ℝ) ≤ k * S := by nlinarith
  have degree_budget : g.β ≤ g.ball_scale_bound Lp := by
    unfold FiniteSetWithZeroAndFinset.ball_scale_bound FiniteSetWithZeroAndFinset.finite_ball_bound
    have h1 : 1 ≤ Real.exp (Lp * g.η) :=
      Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.inv_sq_pos.le)
    have := g.beta_condition
    nlinarith
  have h_lt_344 : 0 < g.ball_scale_bound Lp := lt_of_lt_of_le g.beta_condition degree_budget
  have h_le_8680 : g.β ≤ wd := by
    have h1 : (1 : ℝ) ≤ (m : ℝ) ^ (40 * (c + 50) + 2) := one_le_pow₀ hm1
    have h2 := h_le_8075.half_le_step
    nlinarith
  have h_loc_6788 : (k : ℝ) * ((k : ℝ) * S) ^ (c + 50) ≤ wd := h_le_8075.log_scale_condition_1.trans h_le_8680
  have h_loc_19597 : (1 : ℝ) ≤ ((k : ℝ) * S) ^ (c + 50) := one_le_pow₀ h_loc_23756
  have h_loc_11131 : ((k : ℝ) * S) ^ (c + 50) ≤ wd := by nlinarith
  have h_le_7622 : S ^ (c + 50) ≤ wd :=
    (pow_le_pow_left₀ hS0.le (by nlinarith) _).trans h_loc_11131
  have h_loc_16581 : (1 : ℝ) ≤ wd := h_loc_17689.trans h_le_7622
  have h_loc_20383 : (0 : ℝ) < wd := by linarith
  have h_le_7256 : 4 * S ^ 47 ≤ wd := by
    have h1 : S ^ 50 ≤ S ^ (c + 50) := pow_le_pow_right₀ hS1 (by omega)
    have h2 : S ^ 50 = S ^ 3 * S ^ 47 := by ring
    have h3 : (4 : ℝ) ≤ S ^ 3 := (by norm_num : (4 : ℝ) ≤ 100 ^ 3).trans (pow_le_pow_left₀ (by norm_num) h_loc_2220 3)
    have h4 : (0 : ℝ) ≤ S ^ 47 := by positivity
    nlinarith
  have hr0 : (0 : ℝ) < r := by linarith [hr.1]
  have hsq : (m : ℝ) ^ 4 ≤ Real.sqrt S := by
    have h1 : ((m : ℝ) ^ 4) ^ 2 ≤ S := by rw [← pow_mul]; exact h_loc_8925 8 (by omega)
    have := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by positivity)] at this
  have thr_100 : (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 4 := pow_le_pow_right₀ hm1 (by omega)
  have par_101 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 := pow_le_pow_right₀ hm1 (by omega)
  have h_loc_20069 : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have h_loc_2349 : (m : ℝ) ^ 2 ≤ S := h_loc_8925 2 (by omega)
  have h_loc_5545 : (m : ℝ) ^ 4 ≤ S := h_loc_8925 4 (by omega)

  have h_loc_241 : (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6 := h_le_8075.generated_subring_le
  have hh := exponent_le_of_pow_le_sixth_pow hm1 h_loc_241 h_le_4430
  have h_monic_45 : (h : ℝ) ≤ 14 * m := by linarith
  have h_ne_zero_861 : (0 : ℝ) < 2 ^ h := by positivity
  have tan_101 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hceil : 1 ≤ ⌈S ^ 20⌉₊ := Nat.one_le_iff_ne_zero.mpr (by positivity)
  set q₁ : ℕ := q * ⌈S ^ 20⌉₊ ^ (2 * h) with hq₁
  haveI : NeZero q₁ := ⟨Nat.mul_ne_zero (NeZero.ne q) (pow_ne_zero _ (by omega))⟩
  have h_loc_11259 : (1 : ℝ) ≤ (⌈S ^ 20⌉₊ : ℝ) := by exact_mod_cast hceil
  have h_loc_16914 : (q₁ : ℝ) = q * (⌈S ^ 20⌉₊ : ℝ) ^ (2 * h) := by rw [hq₁]; push_cast; ring
  have h_loc_3045 : (q : ℝ) ≤ q₁ := by
    rw [h_loc_16914]; exact le_mul_of_one_le_right tan_101.le (one_le_pow₀ h_loc_11259)
  have h_loc_3603 : Real.log q ≤ m * ℓ ^ 2 := contains_special_linear_2.2
  have h_loc_21374 : Real.log (⌈S ^ 20⌉₊ : ℝ) ≤ 1 + 20 * ℓ := by
    have h1 : (⌈S ^ 20⌉₊ : ℝ) ≤ 2 * S ^ 20 := by
      have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ S ^ 20 by positivity)
      have : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
      linarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h2
    have := Real.log_two_lt_d9
    have := h_le_8075.log_estimate_5
    push_cast at h2
    linarith
  have h_le_8756 : 0 ≤ Real.log (⌈S ^ 20⌉₊ : ℝ) := Real.log_nonneg h_loc_11259
  have h_le_3206 : Real.log q₁ ≤ 2 * m * ℓ ^ 2 := by
    rw [h_loc_16914, Real.log_mul tan_101.ne' (by positivity), Real.log_pow]
    have h1 : ((2 * h : ℕ) : ℝ) * Real.log (⌈S ^ 20⌉₊ : ℝ) ≤ 2 * (2 + 12 * ℓ) * (1 + 20 * ℓ) := by
      push_cast
      linarith [mul_le_mul hh h_loc_21374 h_le_8756 (by linarith : (0 : ℝ) ≤ 2 + 12 * ℓ)]
    have h2 : 2 * (2 + 12 * ℓ) * (1 + 20 * ℓ) ≤ m * ℓ ^ 2 := by
      have : (10 : ℝ) ^ 6 * ℓ ^ 2 ≤ m * ℓ ^ 2 := mul_le_mul_of_nonneg_right h_loc_20933 (sq_nonneg _)
      nlinarith
    linarith
  have h_le_7047 : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) h_le_3233 2
  have h_loc_9845 : 2 * (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 4 := by
    rw [pow_succ _ 3, mul_comm ((m : ℝ) ^ 3)]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hz3 : 2 * m * ℓ ^ 2 ≤ 2 * (m : ℝ) ^ 3 := by
    calc 2 * m * ℓ ^ 2 ≤ 2 * m * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h_le_7047 (by positivity)
      _ = 2 * (m : ℝ) ^ 3 := by ring
  have h_mem_158 : 2 * m * ℓ ^ 2 ≤ Real.sqrt S := hz3.trans (h_loc_9845.trans hsq)
  have h_le_5162 : 2 * m * ℓ ^ 2 ≤ S := hz3.trans (h_loc_9845.trans h_loc_5545)
  have h_loc_10442 : (1 : ℝ) ≤ ℓ ^ 2 := one_le_pow₀ (by linarith)
  have h_loc_11170 : (1 : ℝ) ≤ m * ℓ ^ 2 := by simpa using mul_le_mul hm1 h_loc_10442 zero_le_one (by linarith)
  have coordinate_height_bound_one : (1 : ℝ) ≤ 2 * m * ℓ ^ 2 := by linarith
  have h_le_8595 : m * ℓ ^ 2 ≤ S := by linarith
  have h_loc_4202 : (1 : ℝ) ≤ (m : ℝ) ^ 2 * wd := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1) h_loc_16581
  have h_loc_7209 : 4 * S ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by
    calc 4 * S = 4 * 1 * S := by ring
      _ ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by gcongr
  have h_loc_866 : (1 : ℝ) ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by linarith
  have hX1 : 4 * S ^ 20 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ (c + 50) := by
    have h2 : (4 * S) ^ 20 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ 20 := pow_le_pow_left₀ (by positivity) h_loc_7209 _
    have h3 : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ 20 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ (c + 50) :=
      pow_le_pow_right₀ h_loc_866 (by omega)
    have h4 : 4 * S ^ 20 ≤ (4 * S) ^ 20 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    linarith
  have h_lt_565 : (1 : ℝ) ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ (c + 50) := one_le_pow₀ h_loc_866
  have h_loc_3991 : ∀ P ∈ ω.S, 4 * (P : ℝ) ^ (2 * m) * S ^ 20 ≤ q := fun P hP => by
    have h1 := contains_special_linear_2.1 P hP
    have h2 : (0 : ℝ) ≤ (P : ℝ) ^ (2 * m) := by positivity
    calc 4 * (P : ℝ) ^ (2 * m) * S ^ 20 = (P : ℝ) ^ (2 * m) * (4 * S ^ 20) := by ring
      _ ≤ (P : ℝ) ^ (2 * m) * (4 * ((m : ℝ) ^ 2 * wd) * S) ^ (c + 50) := mul_le_mul_of_nonneg_left hX1 h2
      _ ≤ q := h1
  have h_loc_416 : (Fintype.card w.D : ℝ) ≤ ℓ := w.card_domain_le_bound.trans h_arg_9479.2.2
  have h_lt_1202 : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
  have h_le_6482 : 0 ≤ Real.log (q₁ : ℝ) := Real.log_natCast_nonneg q₁
  have h_le_1235 : ℓ * (m * ℓ ^ 2) ≤ (m : ℝ) ^ 4 := by
    have h1 := mul_le_mul h_le_3233 (mul_le_mul_of_nonneg_left h_le_7047 hm0.le) (by positivity) hm0.le
    nlinarith
  have h_loc_6429 : 2 * (m : ℝ) ^ 4 ≤ (m : ℝ) ^ 5 := by
    calc 2 * (m : ℝ) ^ 4 ≤ m * (m : ℝ) ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (m : ℝ) ^ 5 := by ring
  have h_loc_20362 : (m : ℝ) ^ 5 ≤ S := h_loc_8925 5 (by omega)
  have hdi_100 : (Fintype.card w.D : ℝ) * Real.log q ≤ S :=
    (mul_le_mul h_loc_416 h_loc_3603 h_lt_1202 (by linarith)).trans (h_le_1235.trans h_loc_5545)
  have h_loc_23858 : (Fintype.card w.D : ℝ) * Real.log q₁ ≤ S := by
    have h1 := mul_le_mul h_loc_416 h_le_3206 h_le_6482 (by linarith)
    linarith
  have h_loc_18582 : w.EncodingSizeBounds ω S (2 * m) (fun _ : Fin (2 ^ h) => q) := fun _ => ⟨hdi_100, h_loc_3991⟩
  have h_loc_18101 : w.EncodingSizeBounds ω S (2 * m) (fun _ : Unit => q₁) :=
    fun _ => ⟨h_loc_23858, fun P hP => (h_loc_3991 P hP).trans h_loc_3045⟩
  have h_le_6454 : (1 : ℝ) ≤ Y := h_lt_565.trans h_le_8075.scale_le
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := Finset.nonempty_of_sum_ne_zero (by rw [ω.sum_fiber_eq_sum_sigma]; norm_num)
  have h_loc_3706 : Real.log Y ≤ ℓ := by
    have h1 := (h_le_8075.thin P₀ hP₀).1
    have h2 : (Y : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast h1.le
    exact (Real.log_le_log (by linarith) h2).trans (h_le_8075.log_prime_pow_le_sq P₀ hP₀)
  have h_loc_5707 : w.parameter_size_condition ω Y (S ^ c)⁻¹ :=
    FlatUltrafilterModel.parameter_size_condition.mono w (inv_anti₀ (by positivity) (pow_le_pow_right₀ hS1 (by omega))) h_arg_9479.2.1
  have h_loc_15668 : (k : ℝ) * ((k : ℝ) * S) ^ c ≤ wd :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_loc_23756 (by omega : c ≤ c + 50)) matrix_comparison_of_local_data.le).trans h_loc_6788
  have h_loc_6193 : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ c ≤ Y := (pow_le_pow_right₀ h_loc_866 (by omega)).trans h_le_8075.scale_le
  have hper := fun B hB => logarithmic_scale_interval_bound (Y := Y) (c := c) (k := k) (G := G) (r := r) (B := B) h_loc_20933 hr h_loc_16581 hℓ h_le_4430
    h_le_3233 h_le_2361 hB hsq h_loc_5545 hS1 matrix_comparison_of_local_data h_loc_15668 h_loc_6193 h_le_8075.fourth_pow_le_power
  have h_cont_42 : ∀ B : ℕ, (((Real.log (1 + 1 / (B : ℝ)) * (8 * measure_bound B) * add_five_div_add_one B).toNNReal : ℝ≥0) : ℝ) =
      Real.log (1 + 1 / (B : ℝ)) * (8 * measure_bound B) * add_five_div_add_one B := fun B =>
    Real.coe_toNNReal _ (log_measure_product_nonneg B)
  obtain ⟨hs1, det_eq_weight_two_minor⟩ := log_weighted_measure_sum_bound h_loc_20933 hr h_loc_20383 hℓ h_le_4430
  have hcard : ((Finset.Icc 2 (measure_index_bound m)).card : ℝ) ≤ m := by
    have : (Finset.Icc 2 (measure_index_bound m)).card ≤ m := by rw [Nat.card_Icc]; unfold measure_index_bound; omega
    exact_mod_cast this
  have h_le_5132 : 910 * ℓ * m ≤ S := by
    have h1 := mul_le_mul_of_nonneg_right h_le_3233 hm0.le
    have h2 := mul_le_mul_of_nonneg_right (show (910 : ℝ) ≤ m by linarith) (sq_nonneg (m : ℝ))
    linarith
  have h_loc_10212 : ∑ B ∈ Finset.Icc 2 (measure_index_bound m),
      (((Real.log (1 + 1 / (B : ℝ)) * (8 * measure_bound B) * add_five_div_add_one B).toNNReal : ℝ≥0) : ℝ) * (valuation_bound_near_unity B : ℝ) ≤ S := by
    simp only [h_cont_42]; linarith
  have h_loc_25018 : (0 : ℝ) ≤ ℓ ^ c := pow_nonneg (by linarith) c
  have h_loc_24518 : ∑ B ∈ Finset.Icc 2 (measure_index_bound m),
      (((Real.log (1 + 1 / (B : ℝ)) * (8 * measure_bound B) * add_five_div_add_one B).toNNReal : ℝ≥0) : ℝ) *
        ((valuation_bound_near_unity B : ℝ) * weighted_radius_bound m wd r B * (2 * m * ℓ ^ 2) * ℓ ^ c) =
      (∑ B ∈ Finset.Icc 2 (measure_index_bound m), Real.log (1 + 1 / (B : ℝ)) * (8 * measure_bound B) * add_five_div_add_one B *
        (valuation_bound_near_unity B : ℝ) * weighted_radius_bound m wd r B) * (2 * m * ℓ ^ 2 * ℓ ^ c) := by
    simp only [h_cont_42]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun _ _ => by ring)
  have h_le_1936 : (∑ B ∈ Finset.Icc 2 (measure_index_bound m), Real.log (1 + 1 / (B : ℝ)) * (8 * measure_bound B) * add_five_div_add_one B *
        (valuation_bound_near_unity B : ℝ) * weighted_radius_bound m wd r B) * (2 * m * ℓ ^ 2 * ℓ ^ c) ≤ 12000 * (m : ℝ) ^ 2 * wd * ℓ ^ (c + 4) := by
    have bounded_integral_weighted_coeff : (0 : ℝ) ≤ 2 * m * ℓ ^ 2 * ℓ ^ c := mul_nonneg (by positivity) h_loc_25018
    calc _ ≤ (6000 * ℓ ^ 2 * m * wd) * (2 * m * ℓ ^ 2 * ℓ ^ c) := mul_le_mul_of_nonneg_right hs1 bounded_integral_weighted_coeff
      _ = 12000 * (m : ℝ) ^ 2 * wd * ℓ ^ (c + 4) := by ring
  have hle_120 : 12000 * (m : ℝ) ^ 2 * wd * ℓ ^ (c + 4) ≤ G / 2 := by
    have s1 := mul_le_mul_of_nonneg_left h_le_8521 (by positivity : (0 : ℝ) ≤ 12000 * (m : ℝ) ^ 2 * wd)
    have hB : (100 : ℝ) ≤ (m : ℝ) ^ 4 * wd ^ 3 := by
      have := mul_le_mul (show (100 : ℝ) ≤ (m : ℝ) ^ 4 by linarith) (one_le_pow₀ h_loc_16581 : (1 : ℝ) ≤ wd ^ 3)
        (by norm_num) (by positivity)
      linarith
    have s2 := mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 4 * wd)
    have e1 : (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 = 256 * ((m : ℝ) ^ 4 * wd * ((m : ℝ) ^ 4 * wd ^ 3)) := by ring
    have e2 : 12000 * (m : ℝ) ^ 2 * wd * (m : ℝ) ^ 2 = 12000 * ((m : ℝ) ^ 4 * wd) := by ring
    have hG := h_le_8075.fourth_pow_le_power
    have h_loc_24386 : (0 : ℝ) ≤ (m : ℝ) ^ 4 * wd := by positivity
    linarith
  have hle_123 : 12000 * (m : ℝ) ^ 2 * wd * ℓ ^ (c + 4) ≤ (m : ℝ) ^ 2 * wd * (200 * ℓ) ^ (c + 50) / 2 := by
    have := mul_le_mul_of_nonneg_left h_le_8200 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 2 * wd)
    linarith
  have he₀ : ∑ B ∈ Finset.Icc 2 (measure_index_bound m),
      ((((Real.log (1 + 1 / (B : ℝ)) * (8 * measure_bound B) * add_five_div_add_one B).toNNReal : ℝ≥0) : ℝ) *
        (10 * (valuation_bound_near_unity B : ℝ) / S) + 1 / S) + 1 / S ≤ 9200 * (m : ℝ) ^ 2 / S := by
    simp only [h_cont_42]
    have hsplit : ∑ B ∈ Finset.Icc 2 (measure_index_bound m), (Real.log (1 + 1 / (B : ℝ)) * (8 * measure_bound B) *
        add_five_div_add_one B * (10 * (valuation_bound_near_unity B : ℝ) / S) + 1 / S) = (10 / S) * ∑ B ∈ Finset.Icc 2 (measure_index_bound m),
        Real.log (1 + 1 / (B : ℝ)) * (8 * measure_bound B) * add_five_div_add_one B * (valuation_bound_near_unity B : ℝ) +
        ((Finset.Icc 2 (measure_index_bound m)).card : ℝ) * (1 / S) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      congr 1
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hsplit]
    have e1 : 10 / S * (∑ B ∈ Finset.Icc 2 (measure_index_bound m), Real.log (1 + 1 / (B : ℝ)) * (8 * measure_bound B) *
        add_five_div_add_one B * (valuation_bound_near_unity B : ℝ)) + ((Finset.Icc 2 (measure_index_bound m)).card : ℝ) * (1 / S) + 1 / S =
        (10 * (∑ B ∈ Finset.Icc 2 (measure_index_bound m), Real.log (1 + 1 / (B : ℝ)) * (8 * measure_bound B) *
        add_five_div_add_one B * (valuation_bound_near_unity B : ℝ)) + ((Finset.Icc 2 (measure_index_bound m)).card : ℝ) + 1) / S := by ring
    rw [e1]
    apply div_le_div_of_nonneg_right _ hS0.le
    have h1 := mul_le_mul_of_nonneg_right h_le_3233 hm0.le
    linarith
  have h_loc_17186 : ((2 * m : ℕ) : ℝ) ≤ Real.sqrt S := by push_cast; linarith
  have h_loc_8846 : w.BaseChangeCompatibility ω S (2 * m) (fun (_ : Nat.Primes) (_ : Unit) => ∑ B ∈ Finset.Icc 2 (measure_index_bound m),
        (Real.log (1 + 1 / (B : ℝ)) * (8 * measure_bound B) * add_five_div_add_one B).toNNReal •
          com_125.exists_uniform_auxiliary_parameters (com_125.scale_factor k (weighted_radius_bound m wd r B)) (1 / (2 * ((B + 5 : ℕ) : ℝ))) (valuation_bound_near_unity B)) β (fun _ => q₁)
      (∑ B ∈ Finset.Icc 2 (measure_index_bound m),
        (((Real.log (1 + 1 / (B : ℝ)) * (8 * measure_bound B) * add_five_div_add_one B).toNNReal : ℝ≥0) : ℝ) *
          ((valuation_bound_near_unity B : ℝ) * weighted_radius_bound m wd r B * (2 * m * ℓ ^ 2) * ℓ ^ c) + S ^ 30)
      (∑ B ∈ Finset.Icc 2 (measure_index_bound m),
        ((((Real.log (1 + 1 / (B : ℝ)) * (8 * measure_bound B) * add_five_div_add_one B).toNNReal : ℝ≥0) : ℝ) *
          (10 * (valuation_bound_near_unity B : ℝ) / S) + 1 / S) + 1 / S) :=
    hc w ω β S G ℓ (2 * m * ℓ ^ 2) Y (2 * m) k q₁ (Finset.Icc 2 (measure_index_bound m)) (fun B => weighted_radius_bound m wd r B)
      (fun B => B + 5) valuation_bound_near_unity (fun B => (Real.log (1 + 1 / (B : ℝ)) * (8 * measure_bound B) * add_five_div_add_one B).toNNReal)
      hreg h_arg_9479.2.2 h_loc_5707 (by linarith) h_le_8075.log_estimate_5 h_le_8075.logarithmic_upper_bound h_loc_3706 h_loc_17186
      ((pow_le_pow_right₀ hS1 (by omega)).trans h_le_8075.scale_pow_le_current_index_1) h_loc_18101 coordinate_height_bound_one h_le_3206 h_mem_158 (hcard.trans h_loc_23955) hper h_loc_10212
      (by rw [h_loc_24518]; have : (0 : ℝ) < S ^ 50 := by positivity
          linarith [h_loc_5190.2.1])
  have h_loc_24996 : (fun (_ : Nat.Primes) (_ : Unit) => ∑ B ∈ Finset.Icc 2 (measure_index_bound m),
        (Real.log (1 + 1 / (B : ℝ)) * (8 * measure_bound B) * add_five_div_add_one B).toNNReal •
          com_125.exists_uniform_auxiliary_parameters (com_125.scale_factor k (weighted_radius_bound m wd r B)) (1 / (2 * ((B + 5 : ℕ) : ℝ))) (valuation_bound_near_unity B)) =
      fun (_ : Nat.Primes) (_ : Unit) => fun i μ => (indexed_weight m k wd r μ i).toNNReal := by
    funext P u i μ
    apply NNReal.coe_injective
    rw [weighted_radius_valuation_bound (m := m) (k := k) (wd := wd) (r := r) i μ,
      Real.coe_toNNReal _ (indexed_weight_nonneg m k wd r μ i)]
  rw [h_loc_24996] at h_loc_8846
  have h_le_5656 : (1 : ℝ) ≤ (m : ℝ) ^ 2 * (200 * ℓ) ^ (c + 50) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1) (one_le_pow₀ h_loc_8110)
  exact com_125.Field.Quantitative_1.LocalArithmeticMeasures.rescaled_modulus_estimate hreg h_loc_20933 h_le_7373 h_loc_20383 hr0 hq₁ h_loc_18582 h_loc_18101 h_loc_241 h_monic_45 (h_loc_8925 50 (by omega))
    (by rw [h_loc_24518]) (h_le_1936.trans hle_123) (h_le_1936.trans hle_120) h_le_7256 h_le_5656 he₀ h_loc_8846

end com_125.Field.Quantitative_1
