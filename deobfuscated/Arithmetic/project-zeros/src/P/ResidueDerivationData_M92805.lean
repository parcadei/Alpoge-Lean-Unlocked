module

public import P.RationalUltrascale_M24752
public import P.GeneratedAlgebraOfIdealBounds_M44901

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1

open com_125

structure ResidueDerivationData (c : ℕ) (B x : ℝ) (sc : RationalUltrascale) (h : ℝ) : Prop where
  hundred_le_thirtieth_power : x ^ c ≤ sc.T
  n_eq : sc.n = ⌈x⌉₊
  linear_count_le_log_cube : sc.e ≤ (sc.T ^ c)⁻¹
  prime_estimate_identity : h⁻¹ ≤ sc.τ
  galois_factor_ne_zero : 100 * sc.T * h⁻¹ ≤ sc.τ
  scale_pow_le_2 : sc.T ^ c ≤ h
  lower_scale_ge : (h * sc.T) ^ c ≤ sc.lo
  bound_trans_eq : (h * sc.T) ^ c ≤ sc.ω.Λ
  valuation_identity : sc.lo = (⌊sc.lo⌋₊ : ℝ)
  thin : sc.ω.complex_realization_condition ⌊sc.lo⌋₊ (sc.T ^ c)⁻¹
  scale_bounds_1 : sc.Y ≤ 2 * sc.lo
  log_scale_le_3 : Real.log sc.Y ≤ B * Real.log x
  bound_eq_trans : (h * sc.T) ^ c ≤ sc.G
  growth_pow_le_lambda : sc.G ^ c ≤ sc.ω.Λ

structure GaloisScaleEstimate {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : com_125.Field.Quantitative_1.FlatUltrafilterModel L)
    (c : ℕ) (B x : ℝ) (sc : RationalUltrascale) (h : ℝ) : Prop extends ResidueDerivationData c B x sc h where
  index_condition_1 : w.parameter_size_condition sc.ω ⌊sc.lo⌋₊ (sc.T ^ c)⁻¹
  extension_set_le : w.extension_set_of_finset ^ 10 ≤ Real.log x


structure RationalScaleBounds (c : ℕ) (B x : ℝ) (sc : RationalUltrascale) (h : ℝ) : Prop where
  hundred_le_thirtieth_power : x ^ c ≤ sc.T
  scale_error_le_fourth_pow : sc.n ≤ ⌈x⌉₊
  linear_count_le_log_cube : sc.e ≤ (sc.T ^ c)⁻¹
  prime_estimate_identity : h⁻¹ ≤ sc.τ
  scale_pow_le_2 : sc.T ^ c ≤ h
  lower_scale_ge : (h * sc.T) ^ c ≤ sc.lo
  bound_trans_eq : (h * sc.T) ^ c ≤ sc.ω.Λ
  valuation_identity : sc.lo = (⌊sc.lo⌋₊ : ℝ)
  thin : sc.ω.complex_realization_condition ⌊sc.lo⌋₊ (sc.T ^ c)⁻¹
  scale_bounds_1 : sc.Y ≤ 2 * sc.lo
  log_scale_le_3 : Real.log sc.Y ≤ B * Real.log x
  bound_eq_trans : (h * sc.T) ^ c ≤ sc.G
  growth_pow_le_lambda : sc.G ^ c ≤ sc.ω.Λ

theorem ResidueDerivationData.toD {c : ℕ} {B x : ℝ} {sc : RationalUltrascale} {h : ℝ} (hs : ResidueDerivationData c B x sc h) : RationalScaleBounds c B x sc h :=
  ⟨hs.hundred_le_thirtieth_power, hs.n_eq.le, hs.linear_count_le_log_cube, hs.prime_estimate_identity, hs.scale_pow_le_2, hs.lower_scale_ge, hs.bound_trans_eq, hs.valuation_identity, hs.thin, hs.scale_bounds_1,
    hs.log_scale_le_3, hs.bound_eq_trans, hs.growth_pow_le_lambda⟩

theorem _root_.com_125.RationalUltrascale.mul_log_y_le (sc : RationalUltrascale) (m : ℕ) (hm : m ≤ sc.n) : m * Real.log sc.Y ≤ sc.T := by
  rcases le_or_gt 0 (Real.log sc.Y) with hY | hY
  · calc (m : ℝ) * Real.log sc.Y ≤ sc.n * Real.log sc.Y :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hY
      _ ≤ sc.T := sc.log_bound_eq
  · have h0 : (m : ℝ) * Real.log sc.Y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) hY.le
    linarith [sc.hundred_le_thirtieth_power]

def _root_.com_125.RationalUltrascale.truncate_ultrascale (sc : RationalUltrascale) (m : ℕ) (h1 : 1 ≤ m) (hm : m ≤ sc.n) : RationalUltrascale :=
  { sc with n := m, one_le_parameter := h1, log_bound_eq := sc.mul_log_y_le m hm }

theorem _root_.com_125.RationalUltrascale.error_le_inv_scale (sc : RationalUltrascale) (T₁ : ℝ) (h2 : 100 ≤ T₁) (h3 : T₁ ≤ sc.T) :
    sc.e ≤ 1 / T₁ :=
  sc.linear_count_le_log_cube.trans (one_div_le_one_div_of_le (by linarith) h3)

theorem _root_.com_125.RationalUltrascale.tau_le_error_ratio_pow (sc : RationalUltrascale) (T₁ : ℝ) (h2 : 100 ≤ T₁) (h3 : T₁ ≤ sc.T) :
    sc.τ ≤ (sc.e / T₁) ^ 4 := by
  have he := sc.ramification_index_pos
  have pol_110 : 0 < T₁ := by linarith
  have h : sc.e / sc.T ≤ sc.e / T₁ := div_le_div_of_nonneg_left he.le pol_110 h3
  have h0 : 0 ≤ sc.e / sc.T := div_nonneg he.le (by linarith [sc.hundred_le_thirtieth_power])
  exact sc.tau_eq_1.trans (pow_le_pow_left₀ h0 h 4)

def _root_.com_125.RationalUltrascale.restrict_ultrascale (sc : RationalUltrascale) (T₁ : ℝ) (h1 : sc.n * Real.log sc.Y ≤ T₁) (h2 : 100 ≤ T₁)
    (h3 : T₁ ≤ sc.T) : RationalUltrascale where
  ω := sc.ω
  n := sc.n
  T := T₁
  e := sc.e
  τ := sc.τ
  G := sc.G
  lo := sc.lo
  Y := sc.Y
  exists_computable_growth_exponent := sc.exists_computable_growth_exponent
  one_le_parameter := sc.one_le_parameter
  log_bound_eq := h1
  hundred_le_thirtieth_power := h2
  cubic_splitting_bound := h3.trans sc.cubic_splitting_bound
  ramification_index_pos := sc.ramification_index_pos
  linear_count_le_log_cube := com_125.RationalUltrascale.error_le_inv_scale sc T₁ h2 h3
  tau_pos := sc.tau_pos
  tau_eq_1 := com_125.RationalUltrascale.tau_le_error_ratio_pow sc T₁ h2 h3
  bound_trans_eq := sc.bound_trans_eq

end ExtendedRiemannHypothesis_1
