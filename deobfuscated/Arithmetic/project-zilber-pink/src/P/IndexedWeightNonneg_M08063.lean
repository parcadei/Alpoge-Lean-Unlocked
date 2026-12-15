module
public import P.MeasureParameterBounds_M06398

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
namespace com_125

open com_125.ValuativeRankOneBounds

theorem finite_measure_bound_pos_2 (B : ℕ) : 0 < add_five_div_add_one B := by
  unfold add_five_div_add_one
  positivity

theorem one_le_measure_factor (B : ℕ) : 1 ≤ add_five_div_add_one B := by
  unfold add_five_div_add_one
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem measure_factor_le {B : ℕ} (hB : 2 ≤ B) : add_five_div_add_one B ≤ 7 / 3 := by
  unfold add_five_div_add_one
  have h2 : (2 : ℝ) ≤ B := by exact_mod_cast hB
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem measure_bound_pos (B : ℕ) : 0 < measure_bound B := by
  unfold measure_bound
  positivity

theorem measure_factor_mul_scale (B : ℕ) : add_five_div_add_one B * (1 / (2 * ((B : ℝ) + 5))) = measure_bound B := by
  unfold add_five_div_add_one measure_bound
  rw [div_mul_div_comm, mul_one, div_eq_div_iff (by positivity) (by positivity)]
  ring

theorem finite_measure_bound_pos_1 (B₁ : ℕ) : (0 : ℝ) < finite_measure_bound_3 B₁ := by
  unfold finite_measure_bound_3
  positivity

theorem weighted_radius_bound_pos (m : ℕ) {wd r : ℝ} (h_loc_18223 : 0 < wd) (hr : 0 < r) {B : ℕ} (hB : 1 ≤ B) :
    0 < weighted_radius_bound m wd r B := by
  unfold weighted_radius_bound
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  exact div_pos (mul_pos (mul_pos (mul_pos (finite_measure_bound_pos_2 B) (finite_measure_bound_pos_1 _)) hr) h_loc_18223) (by positivity)

theorem weighted_radius_ratio_eq (m : ℕ) {wd r : ℝ} (h_loc_18223 : 0 < wd) (hr : 0 < r) {B : ℕ} (hB : 1 ≤ B)
    (μ : ℝ) :
    add_five_div_add_one B * (2 * μ / weighted_radius_bound m wd r B) = 4 * B * (μ / (r * wd)) / finite_measure_bound_3 (measure_index_bound m) := by
  unfold weighted_radius_bound
  have hg := (finite_measure_bound_pos_2 B).ne'
  have hW := (finite_measure_bound_pos_1 (measure_index_bound m)).ne'
  have hB' : (B : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem auxiliary_max_zero (γ e : ℝ) (N : ℕ) : RealMeasure_1.exists_uniform_auxiliary_parameters (max γ 0) e N = RealMeasure_1.exists_uniform_auxiliary_parameters γ e N := by
  unfold RealMeasure_1.exists_uniform_auxiliary_parameters
  rw [show RealMeasure_1.exists_aeval_compatible_specialization (max γ 0) e = RealMeasure_1.exists_aeval_compatible_specialization γ e from funext (scale_map_max_zero γ e)]

theorem finite_measure_auxiliary_parameter (γ : ℝ) (B N i : ℕ) :
    add_five_div_add_one B * RealMeasure_1.exists_uniform_auxiliary_parameters γ (1 / (2 * ((B : ℝ) + 5))) N i = RealMeasure_1.exists_uniform_auxiliary_parameters (add_five_div_add_one B * γ) (measure_bound B) N i := by
  rw [← measure_factor_mul_scale B, auxiliary_parameters_smul (finite_measure_bound_pos_2 B)]
  simp only [Pi.smul_apply, smul_eq_mul]

theorem log_mul_measure_bound_nonneg (B : ℕ) : 0 ≤ Real.log (1 + 1 / (B : ℝ)) * (8 * measure_bound B) :=
  mul_nonneg (Real.log_nonneg (by have : (0 : ℝ) ≤ 1 / (B : ℝ) := by positivity
                                  linarith))
    (by linarith [measure_bound_pos B])

theorem scale_factor_le (k : ℕ) (lam μ : ℝ) : scale_factor k lam μ ≤ 1 - 2 * μ / lam := by
  unfold scale_factor
  have := min_le_left 1 (μ * k / lam)
  linarith

theorem indexed_weight_le_mass_bound (m k : ℕ) {wd r : ℝ} (h_loc_18223 : 0 < wd) (hr : 0 < r) (μ : ℝ) (i : ℕ) :
    indexed_weight m k wd r μ i ≤ indexed_mass_bound (measure_index_bound m) (μ / (r * wd)) i := by
  unfold indexed_weight indexed_mass_bound
  apply Finset.sum_le_sum
  intro B hB
  have hB1 : 1 ≤ B := le_trans (by norm_num) (Finset.mem_Icc.1 hB).1
  rw [mul_assoc, finite_measure_auxiliary_parameter]
  apply mul_le_mul_of_nonneg_left _ (log_mul_measure_bound_nonneg B)
  apply monotone_auxiliary_parameter _ _ _ i
  unfold window_weight
  apply le_max_of_le_left
  have h1 := mul_le_mul_of_nonneg_left (scale_factor_le k (weighted_radius_bound m wd r B) μ) (finite_measure_bound_pos_2 B).le
  rw [mul_sub, mul_one, weighted_radius_ratio_eq m h_loc_18223 hr hB1] at h1
  exact h1

theorem indexed_mass_rescale {m k : ℕ} {wd r j₀ μ : ℝ} (h_loc_18223 : 0 < wd) (hr : 0 < r) (rea_104 : r ≤ 2)
    (hk : 2 * ((m : ℝ) * wd) ≤ k * j₀) (hμ : j₀ ≤ μ) (i : ℕ) :
    indexed_weight m k wd r μ i = indexed_mass_bound (measure_index_bound m) (μ / (r * wd)) i := by
  unfold indexed_weight indexed_mass_bound
  apply Finset.sum_congr rfl
  intro B hB
  have submodule_independence : 2 ≤ B := (Finset.mem_Icc.1 hB).1
  have hB1 : 1 ≤ B := le_trans (by norm_num) submodule_independence
  have weight_le : B ≤ measure_index_bound m := (Finset.mem_Icc.1 hB).2
  have homogeneous_pred := weighted_radius_bound_pos m h_loc_18223 hr hB1
  have hW : (finite_measure_bound_3 (measure_index_bound m) : ℝ) ≤ m := by
    have h3 : 1 ≤ m / 4 := by unfold measure_index_bound at weight_le; omega
    have : finite_measure_bound_3 (measure_index_bound m) ≤ m := by
      unfold finite_measure_bound_3 measure_index_bound
      have := Nat.mul_div_le m 4
      omega
    exact_mod_cast this
  have h_loc_9611 : weighted_radius_bound m wd r B ≤ μ * k := by
    have hB' : (2 : ℝ) ≤ B := by exact_mod_cast submodule_independence
    have hg := measure_factor_le submodule_independence
    have hg0 := (finite_measure_bound_pos_2 B).le
    have h1 : weighted_radius_bound m wd r B ≤ 2 * ((m : ℝ) * wd) := by
      unfold weighted_radius_bound
      rw [div_le_iff₀ (by positivity)]
      have h_ne_zero_699 : (0 : ℝ) ≤ finite_measure_bound_3 (measure_index_bound m) := (finite_measure_bound_pos_1 _).le
      have e1 : add_five_div_add_one B * finite_measure_bound_3 (measure_index_bound m) ≤ 7 / 3 * m :=
        mul_le_mul hg hW h_ne_zero_699 (by norm_num)
      have e2 : add_five_div_add_one B * finite_measure_bound_3 (measure_index_bound m) * r ≤ 7 / 3 * m * 2 :=
        mul_le_mul e1 rea_104 hr.le (by positivity)
      have spe_100 := mul_le_mul_of_nonneg_right e2 h_loc_18223.le
      have hmw : 0 ≤ (m : ℝ) * wd := by positivity
      have finite_prime_condition_of_max_valuation_diff := mul_le_mul_of_nonneg_left hB' hmw
      linarith
    have h2 : (k : ℝ) * j₀ ≤ k * μ := mul_le_mul_of_nonneg_left hμ (by positivity)
    linarith
  have stable_subspace_of_commuting_span : min 1 (μ * k / weighted_radius_bound m wd r B) = 1 :=
    min_eq_left ((one_le_div homogeneous_pred).2 h_loc_9611)
  have h_loc_1352 : max (add_five_div_add_one B * scale_factor k (weighted_radius_bound m wd r B) μ) 0 =
      window_weight (measure_index_bound m) B (μ / (r * wd)) := by
    unfold window_weight scale_factor
    rw [stable_subspace_of_commuting_span]
    congr 1
    rw [show 2 * (1 : ℝ) - 1 - 2 * μ / weighted_radius_bound m wd r B = 1 - 2 * μ / weighted_radius_bound m wd r B by ring, mul_sub,
      mul_one, weighted_radius_ratio_eq m h_loc_18223 hr hB1]
  rw [mul_assoc, finite_measure_auxiliary_parameter, ← auxiliary_max_zero, h_loc_1352]

theorem indexed_weight_eq_zero_of_small {m k : ℕ} {wd r μ : ℝ} (h_loc_18223 : 0 < wd) (hr : 0 < r) (hk : 1 ≤ k)
    (hμ : μ ≤ r * wd / (2 * k)) (i : ℕ) : indexed_weight m k wd r μ i = 0 := by
  unfold indexed_weight
  apply Finset.sum_eq_zero
  intro B hB
  have submodule_independence : 2 ≤ B := (Finset.mem_Icc.1 hB).1
  have hB1 : 1 ≤ B := le_trans (by norm_num) submodule_independence
  have weight_le : B ≤ measure_index_bound m := (Finset.mem_Icc.1 hB).2
  have homogeneous_pred := weighted_radius_bound_pos m h_loc_18223 hr hB1
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_loc_9611 : 2 * (r * wd) ≤ weighted_radius_bound m wd r B := by
    unfold weighted_radius_bound
    have hB' : (0 : ℝ) < B := by positivity
    rw [le_div_iff₀ (by positivity)]
    have hW : 4 * ((B : ℝ) + 1) ≤ finite_measure_bound_3 (measure_index_bound m) := by
      unfold finite_measure_bound_3
      have : (B : ℝ) ≤ measure_index_bound m := by exact_mod_cast weight_le
      push_cast
      linarith
    have hg := one_le_measure_factor B
    have hrw : 0 < r * wd := mul_pos hr h_loc_18223
    have e1 : 4 * ((B : ℝ) + 1) ≤ add_five_div_add_one B * finite_measure_bound_3 (measure_index_bound m) := by
      nlinarith [(finite_measure_bound_pos_1 (measure_index_bound m)).le]
    nlinarith
  have hneg : scale_factor k (weighted_radius_bound m wd r B) μ ≤ 0 := by
    unfold scale_factor
    have hm1 := min_le_right 1 (μ * k / weighted_radius_bound m wd r B)
    rcases le_or_gt μ 0 with h0 | h0
    · have e1 : μ * k / weighted_radius_bound m wd r B ≤ μ / weighted_radius_bound m wd r B := by
        apply div_le_div_of_nonneg_right _ homogeneous_pred.le
        nlinarith
      have e2 : μ / weighted_radius_bound m wd r B ≤ 0 := div_nonpos_of_nonpos_of_nonneg h0 homogeneous_pred.le
      have spe_100 : 2 * μ / weighted_radius_bound m wd r B = 2 * (μ / weighted_radius_bound m wd r B) := by ring
      linarith
    · have e1 : μ * k ≤ r * wd / 2 := by
        have h_lt_380 : (0 : ℝ) < k := by linarith
        rw [le_div_iff₀ (by positivity), mul_comm] at hμ
        nlinarith
      have e2 : μ * k / weighted_radius_bound m wd r B ≤ 1 / 4 := by
        rw [div_le_iff₀ homogeneous_pred]
        linarith
      have spe_100 : 0 ≤ 2 * μ / weighted_radius_bound m wd r B := div_nonneg (by linarith) homogeneous_pred.le
      linarith
  have hle : add_five_div_add_one B * scale_factor k (weighted_radius_bound m wd r B) μ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (finite_measure_bound_pos_2 B).le hneg
  rw [mul_assoc, finite_measure_auxiliary_parameter, auxiliary_parameters_eq_zero hle (measure_bound_pos B).le]
  simp

theorem indexed_weight_nonneg (m k : ℕ) (wd r μ : ℝ) (i : ℕ) : 0 ≤ indexed_weight m k wd r μ i := by
  unfold indexed_weight
  apply Finset.sum_nonneg
  intro B _
  exact mul_nonneg (mul_nonneg (log_mul_measure_bound_nonneg B) (finite_measure_bound_pos_2 B).le) (uniform_auxiliary_parameter_nonneg _ _ _ i)

theorem indexed_weight_antitone (m k : ℕ) (wd r μ : ℝ) : Antitone (indexed_weight m k wd r μ) := by
  intro i j hij
  unfold indexed_weight
  apply Finset.sum_le_sum
  intro B _
  exact mul_le_mul_of_nonneg_left (antitone_auxiliary_index _ _ _ hij) (mul_nonneg (log_mul_measure_bound_nonneg B) (finite_measure_bound_pos_2 B).le)

theorem measurable_indexed_weight (m k : ℕ) (wd r : ℝ) (i : ℕ) : Measurable fun μ : ℝ => indexed_weight m k wd r μ i := by
  unfold indexed_weight
  apply Continuous.measurable
  apply continuous_finsetSum
  intro B _
  apply continuous_const.mul
  apply (auxiliary_parameters_continuous _ _ _).comp
  unfold scale_factor
  fun_prop

end com_125
