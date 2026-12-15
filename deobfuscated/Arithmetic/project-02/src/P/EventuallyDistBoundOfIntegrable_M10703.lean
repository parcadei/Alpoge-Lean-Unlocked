module
public import P.EvalAppendRenameRight_M62159
public import P.IntegralZeroSetBounds_M47483
public import P.AdjointRelationOfTraceSqEq_M88747
import P.InfStepLeSumStep_M77897
import P.DistNormalizeLeOfZero_M88122
import P.ExistsUniformWeightPowerBound_M00188
import P.GaussianEvenMoment_M11322
public import P.EvalAppendRenameRight_M50171
public import P.FiltrationLevelConditionBoundedFiltrat_M52114

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
variable [w_arith.Pri_100.Ari_100]
open MetricCone
section Exact
variable {L : Type*} [CompleteValuedLattice L]
private theorem filtration_level_iff_bounded {z : Mri_100 L} {R : ℝ} : filtration_level_condition z R ↔ z.BoundedFiltration R :=
  ⟨fun h => ⟨fun _ ha => top_le_iff.1 (h.1.ge.trans (z.anti ha)), h.2⟩, fun h => ⟨h.low _ le_rfl, h.high⟩⟩
private theorem sq_pos_part_le_even_pow {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    max (|t| - a) 0 ^ 2 ≤ a ^ 2 / a ^ (2 * k) * t ^ (2 * k) := by
  rw [← (even_two_mul k).pow_abs t]
  rcases le_or_gt |t| a with h | h
  · rw [max_eq_right (sub_nonpos.2 h), zero_pow two_ne_zero]
    positivity
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  calc max (|t| - a) 0 ^ 2 ≤ |t| ^ 2 := by
        gcongr
        exact max_le (by linarith) (abs_nonneg t)
    _ = a ^ 2 / a ^ (2 * (1 + m)) * (|t| ^ 2 * a ^ (2 * m)) := by field
    _ ≤ a ^ 2 / a ^ (2 * (1 + m)) * (|t| ^ 2 * |t| ^ (2 * m)) := by gcongr
    _ = _ := by ring
private theorem moment_bound_le_exp_neg {t σ a : ℝ} (ht : 2 ≤ t) (ha : 0 < a) (hσ : 0 ≤ σ) (h : 10 * √t * σ ≤ a) :
    (2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2) ^ ⌈t⌉₊ ≤ Real.exp (-t) := by
  have hk : (⌈t⌉₊ : ℝ) ≤ 2 * t := by linarith [Nat.ceil_lt_add_one (show 0 ≤ t by linarith)]
  have sq : 100 * t * σ ^ 2 ≤ a ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h 2
    rwa [mul_pow, mul_pow, Real.sq_sqrt (by linarith), show (10 : ℝ) ^ 2 = 100 by norm_num] at this
  have ratio : 2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2 ≤ Real.exp (-1) := by
    refine le_trans ?_ (Real.exp_neg_one_gt_d9.le.trans' (show (1 : ℝ) / 25 ≤ _ by norm_num))
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg σ)]
  calc (2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2) ^ ⌈t⌉₊ ≤ Real.exp (-1) ^ ⌈t⌉₊ := by gcongr
    _ = Real.exp (-⌈t⌉₊) := by rw [← Real.exp_nat_mul, mul_neg_one]
    _ ≤ Real.exp (-t) := Real.exp_le_exp.2 (neg_le_neg (Nat.le_ceil t))
theorem _root_.w_arith.Pri_100.eventually_dist_bound_of_integrable (c : ℕ)
    (h_loc_7519 : 4 * c + 1 ≤ w_arith.Pri_100.Ari_100.be) : ∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, ∀ {L : Type} [CompleteValuedLattice L] (x : Mri_100 L) (a : ℝ≥0), filtration_integrability_condition x →
    (a : ℝ) ≤ s.lam ^ c → 10 * √(w_arith.Pri_100.hom_200 s) * isi_100 x ≤ a → dist x (x.prime_weight_bound_of_uniform_estimate a) ≤ s.inu_100 c := by
  filter_upwards [w_arith.Pri_100.log_index_upper_bound,
    w_arith.Pri_100.eventually_scale_bounds,
    w_arith.Pri_100.eventually_mul_pow_le_scale 1 (4 * c) (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.Pri_100.eventually_pos_and_antitone] with s h_le_8402 ⟨ht, hl, blo_104⟩ h_mem_999 ⟨_, _, inu_100, _⟩ L _ x a hx ha hσ
  clear h_loc_7519
  have hlo_200 : 0 < s.lam := by linarith
  have h_loc_16021 : 0 < s.J := by linarith
  rcases eq_or_lt_of_le (zero_le (a := a)) with rfl | pos
  · have root : 0 < 10 * √(w_arith.Pri_100.hom_200 s) := by positivity
    have zero : x = 0 := gauge_eq_zero_iff.1 (le_antisymm              (nonpos_of_mul_nonpos_right hσ root) (matrix_norm_nonneg x))
    have range : filtration_level_condition x (0 : ℝ≥0) := zero ▸ ⟨Mri_100.const_step_eq_top (by simp), fun _ => Mri_100.const_step_eq_bot_of_lt⟩
    rw [range.truncate_normalized_eq, dist_self]
    exact (inu_100 c).le
  refine (pow_le_pow_iff_left₀ dist_nonneg (inu_100 c).le two_ne_zero).1 ?_
  calc dist x (x.prime_weight_bound_of_uniform_estimate a) ^ 2 ≤ a ^ 2 * (2 * ⌈(w_arith.Pri_100.hom_200 s)⌉₊ * isi_100 x ^ 2 / a ^ 2) ^ ⌈(w_arith.Pri_100.hom_200 s)⌉₊ :=
        hx.dist_sq_approx_le_pow le_rfl pos (Nat.ceil_pos.2 (by linarith))
    _ ≤ (s.lam ^ c) ^ 2 * Real.exp (-(w_arith.Pri_100.hom_200 s)) := by
        gcongr
        exact moment_bound_le_exp_neg ht pos (matrix_norm_nonneg x) hσ
    _ ≤ (s.lam ^ c) ^ 2 * s.J⁻¹ := mul_le_mul_of_nonneg_left (by
        rw [Real.exp_neg]; exact inv_anti₀ h_loc_16021 ((Real.log_le_iff_le_exp h_loc_16021).1 h_le_8402)) (sq_nonneg _)
    _ ≤ (s.lam ^ c) ^ 2 * (s.lam ^ (4 * c))⁻¹ := by gcongr; simpa using h_mem_999
    _ = s.inu_100 c ^ 2 := by rw [Sc.inu_100, inv_pow]; field
end Exact
section Model
variable {K : Type} [Field K] {W : NormalizedMeasureAction K}
end Model
end Ari_102.PrimeLocalAnalysis
