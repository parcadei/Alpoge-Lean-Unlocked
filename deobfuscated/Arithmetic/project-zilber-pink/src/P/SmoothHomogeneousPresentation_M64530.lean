module
public import P.ExistsUltrafilterErrorExponent_M93843
public import P.SmoothHomogeneousPresentation_M76438

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

namespace ProjectiveKobayashiChain
open com_125.ProjectiveKobayashiChain (weight_integral_bound measure_bound_nonneg measure_bound_le_twice profile_scale_condition)

def galois_height_condition (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (c : ℕ) : Prop :=
  ∀ (w : FlatUltrafilterModel L) (ω : indexed_polynomial_family_parameter_condition) (β : L ≃ₐ[ℚ] L) (S G iterated_ratio_closure l B err : ℝ) (k b q q₀ : ℕ) [NeZero q] [NeZero q₀]
    (e : ℝ → ℝ≥0),
    w.UltrafilterScale ω S G → w.extension_set_of_finset ≤ iterated_ratio_closure → 2 ≤ iterated_ratio_closure → iterated_ratio_closure ^ c ≤ S → Real.log S ≤ iterated_ratio_closure → (∀ P ∈ ω.S, Real.log P ≤ iterated_ratio_closure) →
    S ^ 60 ≤ l → l ^ 2 ≤ G → profile_scale_condition l e → (∀ P ∈ ω.S, l ^ 2 ≤ P) → 3 ≤ k → (k : ℝ) ≤ iterated_ratio_closure ^ 2 →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * iterated_ratio_closure → b ^ 4 ≤ q →
    Real.log q ≤ S ^ (1 / 4 : ℝ) → B ≤ l * S → err ≤ S ^ (-(1 / 2) : ℝ) → q₀ = Nat.sqrt q * b →
    galois_approximation_bound w ω S l e β q₀ B err →
    galois_approximation_bound w ω S l (error_bound_transform k e) β q
      (B + Real.log (Nat.sqrt q) * (2 * (l * ∫ x, (error_bound_transform k e x : ℝ)) - l * ∫ x, (e x : ℝ)) + l * iterated_ratio_closure ^ c)
      (err + 10 / S)

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def ultrafilter_size_condition (w : FlatUltrafilterModel L) (ω : indexed_polynomial_family_parameter_condition) (S G l : ℝ) : Prop :=
  ∀ (β : L ≃ₐ[ℚ] L) (e : ℝ → ℝ≥0) (q q' : ℕ) [NeZero q] [NeZero q'] (B err : ℝ), profile_scale_condition l e →
    w.EncodingSizeBounds ω S 1 (fun _ : Unit => q) → w.EncodingSizeBounds ω S 1 (fun _ : Unit => q') → (q' : ℝ) * S ^ 20 ≤ q → B ≤ G →
    err ≤ 1 → galois_approximation_bound w ω S l e β q B err → galois_approximation_bound w ω S l e β q' (B + 2 * S ^ 45) (err + 2 / S)

structure SmoothHomogeneousPresentation (w : FlatUltrafilterModel L) (ω : indexed_polynomial_family_parameter_condition) (S G iterated_ratio_closure l : ℝ) (b continuous_dbar_norm_sq_sum K : ℕ) : Prop where
  reg : w.UltrafilterScale ω S G
  extension_le_closure : w.extension_set_of_finset ≤ iterated_ratio_closure
  prime_level_subgroup_1 : 3 ≤ K
  FiniteEnumeration_3 : (K : ℝ) ≤ iterated_ratio_closure ^ 2
  ratio_closure_lower_bound : 100 ≤ iterated_ratio_closure
  coordinate_sublattice_1 : Real.log S ≤ iterated_ratio_closure
  scale_bound : ∀ P ∈ ω.S, Real.log P ≤ iterated_ratio_closure
  ratio_pow_le : iterated_ratio_closure ^ continuous_dbar_norm_sq_sum ≤ S
  scale_pow_le : S ^ 60 ≤ l
  length_sq_le : l ^ 2 ≤ G
  residue_polynomial_1 : ∀ P ∈ ω.S, l ^ 2 ≤ P
  prime_scale_pow_le : ∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b
  bL : Real.log b ≤ 30 * iterated_ratio_closure
  step : galois_height_condition L continuous_dbar_norm_sq_sum
  shrink : ultrafilter_size_condition w ω S G l

namespace SmoothHomogeneousPresentation
variable {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S G iterated_ratio_closure l : ℝ} {b continuous_dbar_norm_sq_sum K : ℕ} (hs : SmoothHomogeneousPresentation w ω S G iterated_ratio_closure l b continuous_dbar_norm_sq_sum K)
include hs

theorem hundred_le_scale : 100 ≤ S := hs.reg.1.1

theorem parameter_pos : 0 < l := lt_of_lt_of_le (by have := hs.hundred_le_scale; positivity) hs.scale_pow_le

theorem modulus_error_estimate {β : L ≃ₐ[ℚ] L} {e : ℝ → ℝ≥0} {q q₀ : ℕ} [NeZero q] [NeZero q₀] {B err : ℝ}
    (he : profile_scale_condition l e) (hbq : b ^ 4 ≤ q) (hq : Real.log q ≤ S ^ (1 / 4 : ℝ)) (hB : B ≤ l * S)
    (hlo_101 : err ≤ S ^ (-(1 / 2) : ℝ)) (hq₀ : q₀ = Nat.sqrt q * b) (h : galois_approximation_bound w ω S l e β q₀ B err) :
    galois_approximation_bound w ω S l (error_bound_transform K e) β q
      (B + Real.log (Nat.sqrt q) * (2 * weight_integral_bound l (error_bound_transform K e) - weight_integral_bound l e) + l * iterated_ratio_closure ^ continuous_dbar_norm_sq_sum)
      (err + 10 / S) :=
  hs.step w ω β S G iterated_ratio_closure l B err K b q q₀ e hs.reg hs.extension_le_closure (by linarith [hs.ratio_closure_lower_bound]) hs.ratio_pow_le hs.coordinate_sublattice_1 hs.scale_bound hs.scale_pow_le
    hs.length_sq_le he hs.residue_polynomial_1 hs.prime_level_subgroup_1 hs.FiniteEnumeration_3 hs.prime_scale_pow_le hs.bL hbq hq hB hlo_101 hq₀ h

end SmoothHomogeneousPresentation

def PositiveTraceInvolution (w : FlatUltrafilterModel L) (ω : indexed_polynomial_family_parameter_condition) (S l : ℝ) (e : ℝ → ℝ≥0) (β : L ≃ₐ[ℚ] L) (q : ℕ) [NeZero q] (X E : ℝ) :
    Prop :=
  ∃ B err, galois_approximation_bound w ω S l e β q B err ∧ B ≤ weight_integral_bound l e * Real.log q + X ∧ err ≤ E

namespace SmoothHomogeneousPresentation
variable {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S G iterated_ratio_closure l : ℝ} {b continuous_dbar_norm_sq_sum K : ℕ} (hs : SmoothHomogeneousPresentation w ω S G iterated_ratio_closure l b continuous_dbar_norm_sq_sum K)
include hs

theorem weight_integral_scale_estimate {β : L ≃ₐ[ℚ] L} {e : ℝ → ℝ≥0} {q q₀ : ℕ} [NeZero q] [NeZero q₀] {X E : ℝ}
    (he : profile_scale_condition l e) (hbq : b ^ 4 ≤ q) (hq : Real.log q ≤ S ^ (1 / 4 : ℝ))
    (hB : weight_integral_bound l e * Real.log q₀ + X ≤ l * S) (hE : E ≤ S ^ (-(1 / 2) : ℝ)) (hq₀ : q₀ = Nat.sqrt q * b)
    (h : PositiveTraceInvolution w ω S l e β q₀ X E) :
    PositiveTraceInvolution w ω S l (error_bound_transform K e) β q (X + weight_integral_bound l e * Real.log b + l * iterated_ratio_closure ^ continuous_dbar_norm_sq_sum) (E + 10 / S) := by
  obtain ⟨B, err, hH, h_loc_22652, hlo_101⟩ := h
  refine ⟨_, _, hs.modulus_error_estimate he hbq hq (h_loc_22652.trans hB) (hlo_101.trans hE) hq₀ hH, ?_, by linarith⟩
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := by
    rintro rfl
    exact NeZero.ne q₀ (by simpa using hq₀)
  have h_ne_zero_368 : Nat.sqrt q ≠ 0 := by
    intro h0
    exact NeZero.ne q₀ (by simp [hq₀, h0])
  have exh_100 : Real.log q₀ = Real.log (Nat.sqrt q) + Real.log b := by
    rw [hq₀]; push_cast
    exact Real.log_mul (by exact_mod_cast h_ne_zero_368) (by exact_mod_cast analytic_polynomial_condition_of_special_linear)
  have key := com_125.ProjectiveKobayashiChain.affine_error_le (B := B) (d := weight_integral_bound l e) (d' := weight_integral_bound l (error_bound_transform K e))
    (h_arg_3449 := Real.log (Nat.sqrt q)) (h_le_3002 := Real.log b) (h_arg_7300 := Real.log q) (ex := X)
    (by rw [← exh_100]; exact h_loc_22652) (com_125.ProjectiveKobayashiChain.twice_log_nat_sqrt_le q) (measure_bound_nonneg hs.parameter_pos.le _)
  linarith

theorem encoding_modulus_estimate {β : L ≃ₐ[ℚ] L} {e : ℝ → ℝ≥0} {q q' : ℕ} [NeZero q] [NeZero q'] {X E : ℝ}
    (he : profile_scale_condition l e) (hq : w.EncodingSizeBounds ω S 1 (fun _ : Unit => q)) (hq' : w.EncodingSizeBounds ω S 1 (fun _ : Unit => q'))
    (hlo_172 : (q' : ℝ) * S ^ 20 ≤ q) (hG : weight_integral_bound l e * Real.log q + X ≤ G) (hE : E ≤ 1)
    (h : PositiveTraceInvolution w ω S l e β q X E) :
    PositiveTraceInvolution w ω S l e β q' (X + weight_integral_bound l e * (Real.log q - Real.log q') + 2 * S ^ 45) (E + 2 / S) := by
  obtain ⟨B, err, hH, h_loc_22652, hlo_101⟩ := h
  refine ⟨_, _, hs.shrink β e q q' B err he hq hq' hlo_172 (h_loc_22652.trans hG) (hlo_101.trans hE) hH, ?_, by linarith⟩
  have : weight_integral_bound l e * Real.log q' + (X + weight_integral_bound l e * (Real.log q - Real.log q') + 2 * S ^ 45) =
      weight_integral_bound l e * Real.log q + X + 2 * S ^ 45 := by ring
  linarith

end SmoothHomogeneousPresentation

namespace SmoothHomogeneousPresentation
variable {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S G iterated_ratio_closure l : ℝ} {b continuous_dbar_norm_sq_sum K : ℕ} (hs : SmoothHomogeneousPresentation w ω S G iterated_ratio_closure l b continuous_dbar_norm_sq_sum K)
include hs

theorem one_le_s : 1 ≤ S := by linarith [hs.hundred_le_scale]

theorem scale_le_length : S ≤ l :=
  le_trans (le_self_pow₀ hs.one_le_s (by norm_num)) hs.scale_pow_le

theorem scale_pow_le_length : S ^ 45 ≤ l :=
  le_trans (pow_le_pow_right₀ hs.one_le_s (by norm_num)) hs.scale_pow_le

theorem length_mul_scale_le_growth : l * S ≤ G := by
  have := hs.scale_le_length
  have := hs.parameter_pos
  nlinarith [hs.length_sq_le]

theorem nonempty_blowup_comparison : ω.S.Nonempty := by
  rcases Finset.eq_empty_or_nonempty ω.S with h | h
  · have := ω.sum_fiber_eq_sum_sigma; rw [h] at this; simp at this
  · exact h

theorem scale_pow_le_base : S ^ 21 ≤ b := by
  obtain ⟨P, hP⟩ := hs.nonempty_blowup_comparison
  have h1 := hs.prime_scale_pow_le P hP
  have hP2 : (2 : ℝ) ≤ P := by exact_mod_cast P.2.two_le
  have : (0 : ℝ) ≤ S ^ 21 := by have := hs.one_le_s; positivity
  nlinarith

theorem one_le_b : 1 ≤ b := by
  have h := hs.scale_pow_le_base
  have : (1 : ℝ) ≤ S ^ 21 := one_le_pow₀ hs.one_le_s
  exact_mod_cast this.trans h

theorem one_le_log_base : 1 ≤ Real.log b := by
  have h := hs.scale_pow_le_base
  have h3 : (3 : ℝ) ≤ S ^ 21 := le_trans (by linarith [hs.hundred_le_scale]) (le_self_pow₀ hs.one_le_s (by norm_num))
  have h_mem_2364 : (3 : ℝ) ≤ b := h3.trans h
  have : Real.exp 1 ≤ b := le_trans (le_of_lt (lt_of_lt_of_le Real.exp_one_lt_d9 (by norm_num))) h_mem_2364
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log b := Real.log_le_log (Real.exp_pos 1) this

theorem encoding_size_bounds_const {n : ℕ} (hn : b ≤ n) (hln : (Fintype.card w.D : ℝ) * Real.log n ≤ S) :
    w.EncodingSizeBounds ω S 1 (fun _ : Unit => n) := by
  intro _
  refine ⟨hln, fun P hP => ?_⟩
  have h1 := hs.prime_scale_pow_le P hP
  have hP0 : (0 : ℝ) ≤ P := by positivity
  have hS : S ^ 20 ≤ S ^ 21 := pow_le_pow_right₀ hs.one_le_s (by norm_num)
  have admissible_forms_criterion : (b : ℝ) ≤ n := by exact_mod_cast hn
  have : (0 : ℝ) ≤ S ^ 20 := by have := hs.one_le_s; positivity
  nlinarith

def U (_hs : SmoothHomogeneousPresentation w ω S G iterated_ratio_closure l b continuous_dbar_norm_sq_sum K) : ℝ := l * (360 * iterated_ratio_closure + 2 + iterated_ratio_closure ^ continuous_dbar_norm_sq_sum)

theorem weight_log_cost_le {e : ℝ → ℝ≥0} (he : profile_scale_condition l e) :
    weight_integral_bound l e * Real.log b + l * iterated_ratio_closure ^ continuous_dbar_norm_sq_sum ≤ hs.U := by
  have hm := measure_bound_le_twice hs.parameter_pos he
  have hm0 := measure_bound_nonneg hs.parameter_pos.le e
  have hlb := hs.bL
  have h_ne_zero_494 : 0 ≤ Real.log b := le_trans zero_le_one hs.one_le_log_base
  have hl := hs.parameter_pos
  have hL := hs.ratio_closure_lower_bound
  unfold U
  nlinarith [mul_le_mul hm hlb h_ne_zero_494 (by linarith)]

theorem weight_integral_estimate {e : ℝ → ℝ≥0} (he : profile_scale_condition l e) {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 6 * Real.log b) :
    weight_integral_bound l e * x + 2 * S ^ 45 ≤ hs.U := by
  have hm := measure_bound_le_twice hs.parameter_pos he
  have hm0 := measure_bound_nonneg hs.parameter_pos.le e
  have hlb := hs.bL
  have hl := hs.parameter_pos
  have hL := hs.ratio_closure_lower_bound
  have h_le_2079 := hs.scale_pow_le_length
  have hLc : 0 ≤ iterated_ratio_closure ^ continuous_dbar_norm_sq_sum := by positivity
  unfold U
  nlinarith [mul_le_mul hm hx hx0 (by linarith)]

end SmoothHomogeneousPresentation

end ProjectiveKobayashiChain

end com_125.Field.Quantitative_1
