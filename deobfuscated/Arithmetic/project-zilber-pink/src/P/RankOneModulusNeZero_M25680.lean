module
public import P.LocalSplitCoordinates_M51206
public import P.GaloisNumberFieldCondition_M71675
public import P.SevenLeScale_M02033

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : FlatUltrafilterModel L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {add_le_pow_add_succ : κ → ℕ} [∀ α, NeZero (add_le_pow_add_succ α)] {representation_mem_of_pair : ℕ} [NeZero representation_mem_of_pair]

namespace PlaceIntegration_2

variable (D : RankOneComparisonData w c c₁ k κ add_le_pow_add_succ representation_mem_of_pair)

theorem rank_one_modulus_ne_zero (h_arg_13812 : RankOneComparisonData w c c₁ k κ add_le_pow_add_succ representation_mem_of_pair) : NeZero w.m0 := ⟨Nat.pos_iff_ne_zero.mp w.radial_contraction.initial_index_pos_1⟩

instance ne_zero_base_modulus : NeZero D.N₀ :=
  ⟨Finset.prod_ne_zero_iff.mpr fun Q _ => Q.2.ne_zero⟩

instance inst_ne_zero_modulus (α : κ) : NeZero (D.M α) := by
  have h := NeZero.ne (add_le_pow_add_succ α)
  rw [D.factor_eq_prime_prod α] at h
  exact ⟨mul_ne_zero (NeZero.ne D.N₀) (right_ne_zero_of_mul (left_ne_zero_of_mul h))⟩

instance ne_zero_base_modulus_1 : NeZero D.v₁ := by
  refine ⟨fun h => ?_⟩
  have h1 := D.scale_pow_le_1
  rw [h, Nat.cast_zero] at h1
  have h2 : 0 < D.sc.T ^ c := pow_pos (by linarith [D.sc.hundred_le_thirtieth_power]) c
  linarith

instance ne_zero_coordinate_modulus (α : κ) : NeZero (D.v' α) := by
  have h := NeZero.ne representation_mem_of_pair
  rw [D.eq_mul_factor α] at h
  exact ⟨right_ne_zero_of_mul h⟩

def coordinate_restriction (X : κ × Fin D.N → characteristic_locus → mem_of_coordinate_extension w.D representation_mem_of_pair) (i : κ × Fin D.N) : characteristic_locus → mem_of_coordinate_extension w.D (D.M i.1) :=
  fun o => change_coordinate_modulus w.m0 (D.M i.1) (X i o)

def ultrascale_condition (a : ℕ) (s : RationalUltrascale) : Prop :=
  s.ω = D.ultrascale.ω ∧ s.n = D.ultrascale.n ∧ s.lo = D.ultrascale.lo ∧ s.Y = D.ultrascale.Y ∧ s.T = D.ultrascale.T ∧ s.τ = D.ultrascale.τ ∧
    s.G = D.ultrascale.G ∧ s.e = (D.ultrascale.T ^ a)⁻¹ ∧ w.ball_scale_condition a s D.g

def galois_interval_comparison (s s₁ : RationalUltrascale) : Prop :=
  s₁.n = 1 ∧ s₁.ω = s.ω ∧ s₁.T = s.T ∧ s₁.e = s.e ∧ s₁.τ = s.τ ∧ s₁.G = s.G ∧ s₁.lo = s.lo ∧ s₁.Y = s.Y

def ultrascale_compatible (w : FlatUltrafilterModel L) (s sU : RationalUltrascale) : Prop :=
  sU.ω = s.ω ∧ sU.n = s.n ∧ sU.lo = s.lo ∧ sU.Y = s.Y ∧ sU.T = s.T ∧ sU.τ = s.τ ∧
    sU.e = s.T ^ 2 * s.e ∧ sU.G = 50 * w.extension_set_of_finset * ((Fintype.card w.D : ℝ) + 2) ^ 2 * s.T * s.G ∧
    60 * (Fintype.card w.D : ℝ) * s.e ≤ sU.e ∧ (Fintype.card w.D : ℝ) * s.e + sU.e / 2 ≤ 1 / 10 ∧
    Real.log (s.G / s.e) ≤ sU.T

theorem exists_interval_comparison (a : ℕ) (ha : 20 ≤ a) (hc₁ : 4 * a + 4 ≤ c₁) (hk : 20 * c₁ + 2 ≤ k) :
    ∃ s s₁ sU : RationalUltrascale, ultrascale_condition D a s ∧ galois_interval_comparison s s₁ ∧ ultrascale_compatible w s sU := by
  obtain ⟨-, -, -, -, -, -, h_mem_1684, hτ, he, -, -, -, h_loc_2028⟩ := D.local_valuation_condition_30
  set sc := D.ultrascale with aev_102
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < sc.T := by linarith
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have hac : a ≤ c₁ := by omega
  have h_le_4924 : 0 < sc.T ^ a := pow_pos adj_101 a
  have hG : sc.T ≤ sc.G := sc.cubic_splitting_bound
  have hne_106 : 0 ≤ sc.G := by linarith
  have extension_size_le : (100 : ℝ) ≤ w.extension_set_of_finset := w.radial_contraction.hundred
  have hd : (Fintype.card w.D : ℝ) ≤ w.extension_set_of_finset := w.radial_contraction.finite_conjugates_of_integral_tuple
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have h_lt_1085 : w.extension_set_of_finset ^ 10 ≤ sc.T := h_loc_2028.2.2.2
  have h_analytic_53 : w.finite_ball_scale_bound a sc D.g sc.T := FlatUltrafilterModel.finite_ball_scale_bound.finite_ball_condition_of_le w h_loc_2028.2 pol_110 hac
  have hsplit : sc.T ^ a = sc.T ^ (a - 2) * sc.T ^ 2 := by rw [← pow_add]; congr 1; omega
  have h_mem_1269 : sc.T ^ 2 * (sc.T ^ a)⁻¹ = (sc.T ^ (a - 2))⁻¹ := by
    rw [hsplit]; field_simp
  have hUle : sc.T ^ 2 * (sc.T ^ a)⁻¹ ≤ 1 / sc.T := by
    rw [h_mem_1269, one_div]
    exact inv_anti₀ adj_101 (le_self_pow₀ pol_110 (by omega))
  have h_loc_7203 : (sc.T ^ a)⁻¹ ≤ sc.T ^ 2 * (sc.T ^ a)⁻¹ :=
    le_mul_of_one_le_left (inv_nonneg.mpr h_le_4924.le) (one_le_pow₀ pol_110)
  have h_loc_878 : sc.τ ≤ ((sc.T ^ a)⁻¹ / sc.T) ^ 4 := by
    have h1 : ((sc.T ^ a)⁻¹ / sc.T) ^ 4 = (sc.T ^ (4 * a + 4))⁻¹ := by
      field_simp; ring
    rw [h1]
    exact hτ.trans (inv_anti₀ (pow_pos adj_101 _) (pow_le_pow_right₀ pol_110 hc₁))
  have normalized_weight_parameter_eq : sc.e ≤ (sc.T ^ a)⁻¹ := by
    rw [he]; exact inv_anti₀ h_le_4924 (pow_le_pow_right₀ pol_110 hac)
  have h_analytic_22 : (sc.G / (sc.T ^ a)⁻¹) ^ 20 ≤ sc.ω.Λ := by
    refine le_trans ?_ sc.bound_trans_eq
    have h2 : sc.G / (sc.T ^ a)⁻¹ ≤ sc.G / sc.e := div_le_div_of_nonneg_left hne_106 sc.ramification_index_pos normalized_weight_parameter_eq
    exact pow_le_pow_left₀ (div_nonneg hne_106 (inv_nonneg.mpr h_le_4924.le)) h2 20
  have hK1 : (1 : ℝ) ≤ 50 * w.extension_set_of_finset * ((Fintype.card w.D : ℝ) + 2) ^ 2 := by nlinarith
  have h_le_363 : 50 * w.extension_set_of_finset * ((Fintype.card w.D : ℝ) + 2) ^ 2 ≤ sc.T := by
    have h1 : ((Fintype.card w.D : ℝ) + 2) ^ 2 ≤ (2 * w.extension_set_of_finset) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h2 : 50 * w.extension_set_of_finset * ((Fintype.card w.D : ℝ) + 2) ^ 2 ≤ 200 * w.extension_set_of_finset ^ 3 := by nlinarith
    have h3 : 200 * w.extension_set_of_finset ^ 3 ≤ w.extension_set_of_finset ^ 5 := by
      have : (200 : ℝ) ≤ w.extension_set_of_finset ^ 2 := by nlinarith
      have h4 : 0 ≤ w.extension_set_of_finset ^ 3 := pow_nonneg (by linarith) 3
      nlinarith
    have h5 : w.extension_set_of_finset ^ 5 ≤ w.extension_set_of_finset ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  let s : RationalUltrascale :=
    { ω := sc.ω, n := sc.n, T := sc.T, e := (sc.T ^ a)⁻¹, τ := sc.τ, G := sc.G, lo := sc.lo, Y := sc.Y
      exists_computable_growth_exponent := sc.exists_computable_growth_exponent, one_le_parameter := sc.one_le_parameter, log_bound_eq := sc.log_bound_eq, hundred_le_thirtieth_power := sc.hundred_le_thirtieth_power, cubic_splitting_bound := sc.cubic_splitting_bound
      ramification_index_pos := inv_pos.mpr h_le_4924, linear_count_le_log_cube := h_loc_7203.trans hUle, tau_pos := sc.tau_pos, tau_eq_1 := h_loc_878, bound_trans_eq := h_analytic_22 }
  let s₁ : RationalUltrascale :=
    { s with n := 1, one_le_parameter := le_rfl
             log_bound_eq := by rw [Nat.cast_one, one_mul]; exact sc.log_scale_le }
  have hK0 : (0 : ℝ) ≤ 50 * w.extension_set_of_finset * ((Fintype.card w.D : ℝ) + 2) ^ 2 := by linarith
  have h_loc_7893 : 0 < sc.T ^ 2 * (sc.T ^ a)⁻¹ := mul_pos (pow_pos adj_101 2) (inv_pos.mpr h_le_4924)
  have h_loc_5913 : 0 ≤ sc.T * sc.G * (sc.T ^ a)⁻¹ := mul_nonneg (mul_nonneg adj_101.le hne_106) (inv_nonneg.mpr h_le_4924.le)
  have h_loc_10979 : (50 * w.extension_set_of_finset * ((Fintype.card w.D : ℝ) + 2) ^ 2 * sc.T * sc.G / (sc.T ^ 2 * (sc.T ^ a)⁻¹)) ^ 20
      ≤ sc.ω.Λ := by
    refine le_trans ?_ h_analytic_22
    refine pow_le_pow_left₀ (div_nonneg (mul_nonneg (mul_nonneg hK0 adj_101.le) hne_106) h_loc_7893.le) ?_ 20
    rw [div_le_div_iff₀ h_loc_7893 (inv_pos.mpr h_le_4924)]
    nlinarith [mul_le_mul_of_nonneg_left h_le_363 h_loc_5913]
  let sU : RationalUltrascale :=
    { s with e := sc.T ^ 2 * (sc.T ^ a)⁻¹, G := 50 * w.extension_set_of_finset * ((Fintype.card w.D : ℝ) + 2) ^ 2 * sc.T * sc.G
             ramification_index_pos := h_loc_7893, linear_count_le_log_cube := hUle
             cubic_splitting_bound := by
               have : sc.T ≤ sc.T * sc.G := le_mul_of_one_le_right adj_101.le (by linarith)
               nlinarith
             tau_eq_1 := by
               refine h_loc_878.trans (pow_le_pow_left₀ (div_nonneg (inv_nonneg.mpr h_le_4924.le) adj_101.le) ?_ 4)
               exact div_le_div_of_nonneg_right h_loc_7203 adj_101.le
             bound_trans_eq := h_loc_10979 }
  have h_loc_24193 : (Fintype.card w.D : ℝ) ≤ sc.T := by
    have : w.extension_set_of_finset ≤ w.extension_set_of_finset ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have he0 : 0 ≤ (sc.T ^ a)⁻¹ := inv_nonneg.mpr h_le_4924.le
  have h_le_2297 : 60 * sc.T ≤ sc.T ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) adj_101.le
  refine ⟨s, s₁, sU, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨⟨⟨le_rfl, h_mem_1684⟩, h_analytic_53.1⟩, h_analytic_53⟩⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, s.log_scale_ratio_le_1⟩⟩
  · show 60 * (Fintype.card w.D : ℝ) * (sc.T ^ a)⁻¹ ≤ sc.T ^ 2 * (sc.T ^ a)⁻¹
    have : 60 * (Fintype.card w.D : ℝ) ≤ sc.T ^ 2 := by linarith
    exact mul_le_mul_of_nonneg_right this he0
  · show (Fintype.card w.D : ℝ) * (sc.T ^ a)⁻¹ + sc.T ^ 2 * (sc.T ^ a)⁻¹ / 2 ≤ 1 / 10
    have h1 : (Fintype.card w.D : ℝ) * (sc.T ^ a)⁻¹ ≤ sc.T ^ 2 * (sc.T ^ a)⁻¹ := by
      have : (Fintype.card w.D : ℝ) ≤ sc.T ^ 2 := by linarith
      exact mul_le_mul_of_nonneg_right this he0
    have h2 : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hT
    linarith

end PlaceIntegration_2
end com_125.Field.Quantitative_1
