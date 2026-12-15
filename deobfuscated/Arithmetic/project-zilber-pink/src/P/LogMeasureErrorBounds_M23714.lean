module
public import P.MeasureParameterBounds_M06398
public import P.ConjugateProjectorIntertwining_M38376
public import P.ErrorBoundTransform_M77087
public import P.IndexedWeightNonneg_M08063
public import P.SumLogBlockBoundsLe_M38359
public import P.ValuationBoundNearUnity_M34558
public import P.AuxiliaryParametersSucc_M57924
public import P.ThresholdNonneg_M81228
public import P.EvalWeightedHomogeneousScale_M70872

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

theorem log_measure_error_bounds {B : ℕ} (hB : 2 ≤ B) : 0 ≤ Real.log (1 + 1 / (B : ℝ)) * (8 * measure_bound B) * add_five_div_add_one B ∧
    Real.log (1 + 1 / (B : ℝ)) * (8 * measure_bound B) * add_five_div_add_one B ≤ 10 / (B : ℝ) ^ 2 := by
  have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hinv : 0 ≤ 1 / (B : ℝ) := by positivity
  have hlo_200 : 0 ≤ Real.log (1 + 1 / (B : ℝ)) := Real.log_nonneg (by linarith)
  have level_ne_one : Real.log (1 + 1 / (B : ℝ)) ≤ 1 / B := by
    have := Real.log_le_sub_one_of_pos (x := 1 + 1 / (B : ℝ)) (by linarith)
    linarith
  unfold measure_bound add_five_div_add_one
  have hL : 0 ≤ 8 * (1 / (2 * (B : ℝ) + 2)) := by positivity
  have hG : 0 ≤ ((B : ℝ) + 5) / ((B : ℝ) + 1) := by positivity
  refine ⟨by positivity, ?_⟩
  calc Real.log (1 + 1 / (B : ℝ)) * (8 * (1 / (2 * (B : ℝ) + 2))) * (((B : ℝ) + 5) / ((B : ℝ) + 1))
      ≤ 1 / B * (8 * (1 / (2 * (B : ℝ) + 2))) * (((B : ℝ) + 5) / ((B : ℝ) + 1)) := by gcongr
    _ = 4 * ((B : ℝ) + 5) / ((B : ℝ) * ((B : ℝ) + 1) ^ 2) := by field_simp; ring
    _ ≤ 10 / (B : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (B : ℝ)]

theorem valuation_bound_le_sq_mul_log {B : ℕ} {ℓ : ℝ} (hB : 2 ≤ B) (hℓ : 200 ≤ ℓ) (exh_100 : Real.log B ≤ ℓ) :
    (valuation_bound_near_unity B : ℝ) ≤ 91 * (B : ℝ) ^ 2 * ℓ := by
  have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have h4 : (1 : ℝ) ≤ ((B : ℝ) + 4) ^ 4 := one_le_pow₀ (by linarith)
  have h_loc_9650 : (1 : ℝ) ≤ 24 * ((B : ℝ) + 4) ^ 4 := by linarith
  have hlo_200 : 0 ≤ Real.log (24 * ((B : ℝ) + 4) ^ 4) := Real.log_nonneg h_loc_9650
  have hx0 : 0 ≤ 2 * ((B : ℝ) + 4) ^ 2 * Real.log (24 * ((B : ℝ) + 4) ^ 4) := by positivity
  have hc := Nat.ceil_lt_add_one hx0
  have hlg : Real.log (24 * ((B : ℝ) + 4) ^ 4) ≤ 31 + 4 * ℓ := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have h1 : Real.log 24 ≤ 23 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 24 by norm_num); linarith
    have h3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
    have h2 : Real.log ((B : ℝ) + 4) ≤ Real.log 3 + Real.log B := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_le_log (by positivity) (by linarith)
    push_cast
    linarith
  have hsq : ((B : ℝ) + 4) ^ 2 ≤ 9 * (B : ℝ) ^ 2 := by nlinarith
  have hR : (valuation_bound_near_unity B : ℝ) ≤ 2 * ((B : ℝ) + 4) ^ 2 * Real.log (24 * ((B : ℝ) + 4) ^ 4) + 1 := by
    unfold valuation_bound_near_unity; linarith
  have hA : 2 * ((B : ℝ) + 4) ^ 2 * Real.log (24 * ((B : ℝ) + 4) ^ 4) ≤ 2 * (9 * (B : ℝ) ^ 2) * (31 + 4 * ℓ) := by
    gcongr
  have submodule_independence : (4 : ℝ) ≤ (B : ℝ) ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hℓ (show (0 : ℝ) ≤ (B : ℝ) ^ 2 by positivity)]

theorem weighted_radius_bounds {m B : ℕ} {wd r : ℝ} (hm : (10 : ℝ) ^ 6 ≤ m) (hB : 2 ≤ B) (weight_le : B ≤ measure_index_bound m)
    (hr : r ∈ Set.Icc (1 / 2 : ℝ) 2) (h_loc_18223 : 0 < wd) :
    wd ≤ weighted_radius_bound m wd r B ∧ weighted_radius_bound m wd r B ≤ 3 * m * wd / B := by
  have h_le_1907 : 4 ≤ m := by exact_mod_cast (show (4 : ℝ) ≤ m by linarith)
  have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have h_le_995 : 4 * (B + 1) ≤ finite_measure_bound_3 (measure_index_bound m) := by
    unfold finite_measure_bound_3; unfold measure_index_bound at weight_le ⊢; omega
  have h_le_4603 : finite_measure_bound_3 (measure_index_bound m) ≤ m := by
    unfold finite_measure_bound_3 measure_index_bound; omega
  have h_loc_22996 : 4 * ((B : ℝ) + 1) ≤ (finite_measure_bound_3 (measure_index_bound m) : ℝ) := by exact_mod_cast h_le_995
  have h_loc_2185 : (finite_measure_bound_3 (measure_index_bound m) : ℝ) ≤ m := by exact_mod_cast h_le_4603
  have hg1 : 1 ≤ add_five_div_add_one B := by
    unfold add_five_div_add_one; rw [le_div_iff₀ (by positivity)]; linarith
  have hg2 : add_five_div_add_one B ≤ 7 / 3 := by
    unfold add_five_div_add_one; rw [div_le_iff₀ (by positivity)]; linarith
  obtain ⟨hr1, rea_104⟩ := hr
  have first_period_eq : (0 : ℝ) ≤ (finite_measure_bound_3 (measure_index_bound m) : ℝ) := by positivity
  unfold weighted_radius_bound
  constructor
  · have h_loc_3871 : 2 * (B : ℝ) ≤ add_five_div_add_one B * (finite_measure_bound_3 (measure_index_bound m) : ℝ) * r := by
      calc 2 * (B : ℝ) ≤ 1 * (4 * ((B : ℝ) + 1)) * (1 / 2) := by linarith
        _ ≤ add_five_div_add_one B * (finite_measure_bound_3 (measure_index_bound m) : ℝ) * r := by       gcongr
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h_loc_3871 h_loc_18223.le]
  · have h_loc_3871 : add_five_div_add_one B * (finite_measure_bound_3 (measure_index_bound m) : ℝ) * r ≤ 6 * m := by
      calc add_five_div_add_one B * (finite_measure_bound_3 (measure_index_bound m) : ℝ) * r ≤ 7 / 3 * (m : ℝ) * 2 := by
            gcongr
        _ ≤ 6 * m := by linarith [show (0 : ℝ) ≤ m by positivity]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hwB : 0 ≤ wd * (B : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h_loc_3871 hwB]

theorem sum_div_le_one_add_log (M : ℕ) : ∑ B ∈ Finset.Icc 2 M, (1 : ℝ) / B ≤ 1 + Real.log M := by
  have h := harmonic_le_one_add_log M
  simp_rw [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
  refine le_trans ?_ h
  simp_rw [one_div]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (by norm_num))
    (fun _ _ _ => by positivity)

theorem log_weighted_measure_sum_bound {m : ℕ} {wd r ℓ : ℝ} (hm : (10 : ℝ) ^ 6 ≤ m) (hr : r ∈ Set.Icc (1 / 2 : ℝ) 2) (h_loc_18223 : 0 < wd)
    (hℓ : 200 ≤ ℓ) (exh_100 : Real.log m ≤ ℓ) :
    (∑ B ∈ Finset.Icc 2 (measure_index_bound m), Real.log (1 + 1 / (B : ℝ)) * (8 * measure_bound B) * add_five_div_add_one B *
        (valuation_bound_near_unity B : ℝ) * weighted_radius_bound m wd r B ≤ 6000 * ℓ ^ 2 * m * wd) ∧
      (∑ B ∈ Finset.Icc 2 (measure_index_bound m), Real.log (1 + 1 / (B : ℝ)) * (8 * measure_bound B) * add_five_div_add_one B *
        (valuation_bound_near_unity B : ℝ) ≤ 910 * ℓ * m) := by
  have hm0 : (0 : ℝ) < m := by linarith
  have hcg : measure_index_bound m ≤ m := by unfold measure_index_bound; omega
  have h_le_7457 : ∀ B ∈ Finset.Icc 2 (measure_index_bound m), Real.log B ≤ ℓ := by
    intro B hB
    have submodule_independence : 2 ≤ B := (Finset.mem_Icc.mp hB).1
    have weight_le : (B : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hB).2.trans hcg
    have : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
    exact (Real.log_le_log this weight_le).trans exh_100
  have hwn : ∀ B ∈ Finset.Icc 2 (measure_index_bound m), Real.log (1 + 1 / (B : ℝ)) * (8 * measure_bound B) * add_five_div_add_one B *
      (valuation_bound_near_unity B : ℝ) ≤ 910 * ℓ := by
    intro B hB
    have submodule_independence : 2 ≤ B := (Finset.mem_Icc.mp hB).1
    have hB' : (2 : ℝ) ≤ B := by exact_mod_cast submodule_independence
    obtain ⟨h0, h1⟩ := log_measure_error_bounds submodule_independence
    have hN := valuation_bound_le_sq_mul_log submodule_independence hℓ (h_le_7457 B hB)
    calc _ ≤ 10 / (B : ℝ) ^ 2 * (91 * (B : ℝ) ^ 2 * ℓ) := by gcongr
      _ = 910 * ℓ := by field_simp; ring
  constructor
  · have h_loc_5629 : ∀ B ∈ Finset.Icc 2 (measure_index_bound m), Real.log (1 + 1 / (B : ℝ)) * (8 * measure_bound B) * add_five_div_add_one B *
        (valuation_bound_near_unity B : ℝ) * weighted_radius_bound m wd r B ≤ 2730 * ℓ * m * wd * (1 / (B : ℝ)) := by
      intro B hB
      have submodule_independence : 2 ≤ B := (Finset.mem_Icc.mp hB).1
      obtain ⟨hlo, hhi⟩ := weighted_radius_bounds hm submodule_independence (Finset.mem_Icc.mp hB).2 hr h_loc_18223
      have h0 := (log_measure_error_bounds submodule_independence).1
      calc _ ≤ 910 * ℓ * (3 * m * wd / B) :=
            mul_le_mul (hwn B hB) hhi (le_trans h_loc_18223.le hlo) (by positivity)
        _ = 2730 * ℓ * m * wd * (1 / (B : ℝ)) := by ring
    calc _ ≤ ∑ B ∈ Finset.Icc 2 (measure_index_bound m), 2730 * ℓ * m * wd * (1 / (B : ℝ)) := Finset.sum_le_sum h_loc_5629
      _ = 2730 * ℓ * m * wd * ∑ B ∈ Finset.Icc 2 (measure_index_bound m), (1 / (B : ℝ)) := by rw [Finset.mul_sum]
      _ ≤ 2730 * ℓ * m * wd * (1 + ℓ) := by
          gcongr
          refine (sum_div_le_one_add_log _).trans ?_
          have hc : Real.log (measure_index_bound m) ≤ Real.log m := by
            rcases Nat.eq_zero_or_pos (measure_index_bound m) with h | h
            · rw [h]; simp; exact Real.log_nonneg (by linarith)
            · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hcg)
          linarith
      _ ≤ 6000 * ℓ ^ 2 * m * wd := by
          have : 0 ≤ ℓ * m * wd := by positivity
          nlinarith
  · calc _ ≤ ∑ B ∈ Finset.Icc 2 (measure_index_bound m), 910 * ℓ := Finset.sum_le_sum hwn
      _ = (Finset.Icc 2 (measure_index_bound m)).card * (910 * ℓ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ m * (910 * ℓ) := by
          gcongr
          rw [Nat.card_Icc]
          exact_mod_cast (show measure_index_bound m + 1 - 2 ≤ m by omega)
      _ = 910 * ℓ * m := by ring


theorem two_le_measure_index_bound_1 {m : ℕ} (hm : (10 : ℝ) ^ 6 ≤ m) : 2 ≤ measure_index_bound m := by
  have hm' : 10 ^ 6 ≤ m := by exact_mod_cast hm
  unfold measure_index_bound
  omega

theorem measure_threshold_nonneg_2 (B₁ : ℕ) : 0 ≤ measure_threshold B₁ := by
  unfold measure_threshold finite_measure_bound_3
  have : (1 : ℝ) ≤ ((4 * (B₁ + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 4 * (B₁ + 1))
  have := Real.log_nonneg this
  linarith

theorem indexed_weight_le_threshold {m k : ℕ} {wd r : ℝ} (hm : (10 : ℝ) ^ 6 ≤ m) (hk : 1 ≤ k) (h_loc_18223 : 0 < wd) (hr : 0 < r)
    (μ : ℝ) (i : ℕ) : indexed_weight m k wd r μ i ≤ measure_threshold (measure_index_bound m) := by
  by_cases hμ : μ ≤ r * wd / (2 * k)
  · rw [indexed_weight_eq_zero_of_small h_loc_18223 hr hk hμ i]
    exact measure_threshold_nonneg_2 _
  · replace hμ := not_le.mp hμ
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have h0 : 0 ≤ μ / (r * wd) := by
      have : 0 < r * wd / (2 * k) := by positivity
      exact div_nonneg (by linarith) (by positivity)
    exact (indexed_weight_le_mass_bound m k h_loc_18223 hr μ i).trans (indexed_mass_le_threshold (two_le_measure_index_bound_1 hm) h0 i)

theorem scale_factor_le_one {k : ℕ} {lam : ℝ} (hk : 1 ≤ k) (hl : 0 < lam) (μ : ℝ) : scale_factor k lam μ ≤ 1 := by
  unfold scale_factor
  rcases le_or_gt 0 μ with h | h
  · have h1 := min_le_left 1 (μ * k / lam)
    have : 0 ≤ 2 * μ / lam := by positivity
    linarith
  · have h1 := min_le_right 1 (μ * k / lam)
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h2 : μ * k / lam ≤ μ / lam := (div_le_div_iff_of_pos_right hl).2 (by nlinarith)
    have h3 : 2 * μ / lam = 2 * (μ / lam) := by ring
    linarith

theorem weighted_radius_pos {m B : ℕ} {wd r : ℝ} (hB : 1 ≤ B) (h_loc_18223 : 0 < wd) (hr : 0 < r) : 0 < weighted_radius_bound m wd r B := by
  unfold weighted_radius_bound add_five_div_add_one finite_measure_bound_3
  have : (0 : ℝ) < B := by exact_mod_cast hB
  positivity

theorem indexed_weight_family_bound {m k : ℕ} {wd r : ℝ} (hm : (10 : ℝ) ^ 6 ≤ m) (hk : 1 ≤ k) (h_loc_18223 : 0 < wd) (hr : 0 < r) :
    nonnegative_function_family_bound (2 * m) (fun i μ => (indexed_weight m k wd r μ i).toNNReal) := by
  refine ⟨fun i => (measurable_indexed_weight m k wd r i).real_toNNReal,
    ⟨(measure_threshold (measure_index_bound m)).toNNReal, fun i μ => Real.toNNReal_le_toNNReal (indexed_weight_le_threshold hm hk h_loc_18223 hr μ i)⟩,
    fun i μ => Real.toNNReal_le_toNNReal (indexed_weight_antitone m k wd r μ (Nat.le_succ i)), fun i hi => ?_⟩
  funext μ
  show (indexed_weight m k wd r μ i).toNNReal = 0
  suffices h : indexed_weight m k wd r μ i = 0 by rw [h]; simp
  unfold indexed_weight
  refine Finset.sum_eq_zero fun B hB => ?_
  rw [Finset.mem_Icc] at hB
  have hB' : B ≤ m / 4 - 1 := hB.2
  have hz := RealMeasure_1.auxiliary_parameter_eq_zero (scale_factor_le_one hk (weighted_radius_pos (m := m) (B := B) (by omega) h_loc_18223 hr) μ)
    (B := B + 5) (by omega) (valuation_bound_near_unity B) (i := i) (by omega)
  push_cast at hz
  rw [hz, mul_zero]

theorem log_measure_product_nonneg (B : ℕ) : 0 ≤ Real.log (1 + 1 / (B : ℝ)) * (8 * measure_bound B) * add_five_div_add_one B := by
  have h1 : 0 ≤ Real.log (1 + 1 / (B : ℝ)) := Real.log_nonneg (by linarith [show (0 : ℝ) ≤ 1 / (B : ℝ) by positivity])
  unfold measure_bound add_five_div_add_one
  positivity

theorem weighted_radius_valuation_bound {m k : ℕ} {wd r : ℝ} (i : ℕ) (μ : ℝ) :
    ((∑ B ∈ Finset.Icc 2 (measure_index_bound m), (Real.log (1 + 1 / (B : ℝ)) * (8 * measure_bound B) * add_five_div_add_one B).toNNReal •
      exists_uniform_auxiliary_parameters (scale_factor k (weighted_radius_bound m wd r B)) (1 / (2 * ((B + 5 : ℕ) : ℝ))) (valuation_bound_near_unity B)) i μ : ℝ) =
      indexed_weight m k wd r μ i := by
  simp only [Finset.sum_apply, NNReal.coe_sum, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, coe_auxiliary_weight]
  unfold indexed_weight
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [Real.coe_toNNReal _ (log_measure_product_nonneg B)]
  push_cast
  ring


theorem base_change_compatibility_mono_3 {w : FlatUltrafilterModel} {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.BaseChangeCompatibility ω S n a q B e) (hB : B ≤ B') (he : e ≤ e') : w.BaseChangeCompatibility ω S n a q B' e' :=
  fun X hX => (h X hX).mono hB he

theorem projector_to_nnreal (A α : ℕ) (x : ℝ) :
    (conjugate_projector_intertwining A α x).toNNReal = min 1 (Real.toNNReal (A * x - α)) := by
  apply NNReal.coe_injective
  simp only [conjugate_projector_intertwining, Real.coe_toNNReal', NNReal.coe_min, NNReal.coe_one]
  exact max_eq_left (le_min zero_le_one (le_max_right _ _))

theorem le_fourth_root_of_pow_le {x S : ℝ} (hx : 0 ≤ x) (hS : 0 ≤ S) (h : x ^ 4 ≤ S) :
    x ≤ S ^ ((1 : ℝ) / 4) := by
  have h4 : (S ^ ((1 : ℝ) / 4)) ^ 4 = S := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hS]; norm_num
  have h0 : 0 ≤ S ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hS _
  exact (pow_le_pow_iff_left₀ (n := 4) hx h0 (by norm_num)).mp (by rw [h4]; exact h)

theorem exponent_le_of_pow_le_sixth_pow {h m : ℕ} {ℓ : ℝ} (hm : (1 : ℝ) ≤ m) (hA : (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6)
    (exh_100 : Real.log m ≤ ℓ) : (h : ℝ) ≤ 2 + 12 * ℓ := by
  have h1 : (h : ℝ) * Real.log 2 ≤ Real.log 2 + 6 * Real.log m := by
    have := Real.log_le_log (by positivity) hA
    rwa [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow] at this
  have h2 := Real.log_two_gt_d9
  have h3 := Real.log_two_lt_d9
  have h4 : 0 ≤ Real.log m := Real.log_nonneg hm
  nlinarith

end LocalArithmeticMeasures
end com_125
