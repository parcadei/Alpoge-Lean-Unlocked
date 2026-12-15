module
public import P.PolynomialOrderBoundLe_M28411
public import P.LogScaleGrowthBound_M06917
public import P.MeasurableIndexedTransform_M94669

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

theorem FlatUltrafilterModel.BaseChangeCompatibility.base_change_bound_mono {w : FlatUltrafilterModel} {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.BaseChangeCompatibility ω S n a q B e) (hB : B ≤ B') (he : e ≤ e') : w.BaseChangeCompatibility ω S n a q B' e' := by
  intro X hX
  obtain ⟨y, f, hy, eq_zero_of_rat_mul_integral, hfe, hf⟩ := h X hX
  exact ⟨y, f, ⟨hy.fin, hy.mean, hy.range, hy.ht.trans hB⟩, eq_zero_of_rat_mul_integral, hfe.trans he, hf⟩

theorem pow_le_pow_of_one_le {x y : ℝ} {m n : ℕ} (hx : 1 ≤ x) (hxy : x ≤ y) (hmn : m ≤ n) : x ^ m ≤ y ^ n :=
  (pow_le_pow_left₀ (by linarith) hxy m).trans (pow_le_pow_right₀ (hx.trans hxy) hmn)

theorem fourth_root_pow_four {S : ℝ} (hS : 0 ≤ S) : (S ^ (1 / 4 : ℝ)) ^ 4 = S := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hS]
  norm_num

theorem fourth_pow_le_of_le_fourth_root {L S : ℝ} {c : ℕ} (hc : 1 ≤ c) (hL : 100 ≤ L) (hS : 0 ≤ S)
    (h : L ^ c ≤ S ^ (1 / 4 : ℝ)) : L ^ 4 ≤ S := by
  have h1 : L ≤ L ^ c := le_self_pow₀ (by linarith) (by omega)
  have h2 : L ≤ S ^ (1 / 4 : ℝ) := h1.trans h
  have h3 := pow_le_pow_left₀ (by linarith) h2 4
  rwa [fourth_root_pow_four hS] at h3

theorem logarithmic_parameter_bound {b : ℕ} {S L : ℝ} (hb : b ≠ 0) (hS : 1 ≤ S) (hL : 1 ≤ L) (hlb : Real.log b ≤ 30 * L)
    (h_mem_1551 : Real.log S ≤ L) : Real.log ((b ^ 6 * ⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ 250 * L := by
  have h_loc_6700 : 1 ≤ S ^ 20 := one_le_pow₀ hS
  have hc0 : (⌈S ^ 20⌉₊ : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ ⌈S ^ 20⌉₊ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by
      intro h0; rw [Nat.ceil_eq_zero] at h0; linarith)
    linarith
  have analytic_polynomial_condition_of_special_linear : ((b : ℝ)) ≠ 0 := by exact_mod_cast hb
  have hceil : (⌈S ^ 20⌉₊ : ℝ) ≤ 2 * S ^ 20 := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ S ^ 20)
    linarith
  have hcpos : (0 : ℝ) < ⌈S ^ 20⌉₊ := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hc0)
  push_cast
  rw [Real.log_mul (pow_ne_zero 6 analytic_polynomial_condition_of_special_linear) hc0, Real.log_pow]
  have h2 : Real.log (⌈S ^ 20⌉₊ : ℝ) ≤ Real.log 2 + 20 * Real.log S := by
    calc Real.log (⌈S ^ 20⌉₊ : ℝ) ≤ Real.log (2 * S ^ 20) := Real.log_le_log hcpos hceil
      _ = Real.log 2 + 20 * Real.log S := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
  have exc_100 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have abv_100 : ((6 : ℕ) : ℝ) = 6 := by norm_num
  rw [abv_100]
  linarith

theorem mul_pow_div_le_mul_pow_add_three {l L η : ℝ} (hl : 0 ≤ l) (hL : 1 ≤ L) (hη : 0 < η) (h_le_7100 : 1 / η ≤ L) (c : ℕ) :
    l * L ^ c / η ≤ l * L ^ (c + 3) := by
  have h3 : L ≤ L ^ 3 := le_self_pow₀ hL (by norm_num)
  have h2 : 1 / η ≤ L ^ 3 := h_le_7100.trans h3
  have hA : 0 ≤ l * L ^ c := mul_nonneg hl (by positivity)
  calc l * L ^ c / η = l * L ^ c * (1 / η) := by ring
    _ ≤ l * L ^ c * L ^ 3 := mul_le_mul_of_nonneg_left h2 hA
    _ = l * L ^ (c + 3) := by ring

theorem div_scale_le_pow_div {S L η : ℝ} (hS : 0 < S) (hL : 100 ≤ L) (hη : 0 < η) (h_le_7100 : 1 / η ≤ L) (c : ℕ) :
    900 / (η * S) ≤ L ^ (c + 3) / S := by
  have coefficient_norm_4 : 1 ≤ L := by linarith
  have complex_coordinates : 1 ≤ L * η := by
    have := (div_le_iff₀ hη).1 h_le_7100
    linarith
  have h_le_2234 : (100 : ℝ) * 100 ≤ L * L := mul_le_mul hL hL (by norm_num) (by linarith)
  have h_loc_6050 : 900 ≤ L * L * (L * η) := by
    have : L * L * 1 ≤ L * L * (L * η) := mul_le_mul_of_nonneg_left complex_coordinates (by positivity)
    linarith
  have hc : 1 ≤ L ^ c := one_le_pow₀ coefficient_norm_4
  have hlo_102 : 900 ≤ L ^ (c + 3) * η := by
    have : L * L * (L * η) = L ^ 3 * η := by ring
    have h3 : L ^ 3 * η ≤ L ^ c * L ^ 3 * η := by
      have : 0 ≤ L ^ 3 * η := by positivity
      nlinarith
    rw [pow_add]
    linarith
  rw [div_le_div_iff₀ (by positivity) hS]
  have := mul_le_mul_of_nonneg_right hlo_102 hS.le
  linarith

set_option maxHeartbeats 800000 in
theorem exists_galois_scale_exponent_1 (hP : galois_profile_base_change_bound) : ∃ c : ℕ, ∀ (w : FlatUltrafilterModel) (ω : indexed_polynomial_family_parameter_condition) (S G L η l a : ℝ) (Y b q : ℕ)
    [NeZero b] [NeZero q],
    UltrafilterScale ω S G → 100 ≤ L → Real.log S ≤ L → Real.log G ≤ L → L ^ c ≤ S ^ (1 / 4 : ℝ) →
    0 < η → η ≤ 1 / 5 → 1 / η ≤ L → S ^ c ≤ l → l ≤ a → a ^ c ≤ Y → a ^ 4 ≤ G →
    ω.BoundedFiltration (a ^ c) (Real.exp L) → ω.complex_realization_condition Y (S ^ c)⁻¹ →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * L →
    EncodingSizeBounds ω S 1 (fun _ : Unit => q) → b ≤ q → Real.log q ≤ S ^ (1 / 4 : ℝ) →
    w.BaseChangeCompatibility ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => profile_sequence fun μ => scaled_error L (nonnegative_cutoff η) (μ / l))
      (fun _ => q) (l * (∫ x, (scaled_error L (nonnegative_cutoff η) x : ℝ)) * Real.log q + l * L ^ c) (L ^ c / S) := by
  obtain ⟨c₁, hc₁⟩ := hP
  obtain ⟨c₂, hc₂⟩ := log_scale_growth_bound (3 * c₁)
  obtain ⟨c₃, hc₃⟩ := exists_prime_scale_exponent (c₂ + 3)
  refine ⟨c₁ + c₂ + c₃ + 60, ?_⟩
  intro w ω S G L η l a Y b q _ _ hreg hL h_loc_3728 h_loc_10339 hLc hlt_103 hη h_le_7100 h_loc_7240 hla h_le_8482 haG hW hT hb hlb hq hbq hlq
  set c := c₁ + c₂ + c₃ + 60 with h_arg_12545
  have h_loc_2220 : 100 ≤ S := hreg.1
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 ≤ S := by linarith
  have coefficient_norm_4 : 1 ≤ L := by linarith
  have hSc : S ≤ S ^ c := le_self_pow₀ hS1 (by omega)
  have h_le_8448 : 100 ≤ l := by linarith
  have level_ne_one : 1 ≤ l := by linarith
  have harnack_imaginary_part : 1 ≤ a := level_ne_one.trans hla
  have exponential_coordinates : L ^ 4 ≤ S := fourth_pow_le_of_le_fourth_root (by omega) hL hS0 hLc
  have hq4 : S ^ (1 / 4 : ℝ) ≤ S := by
    have := Real.rpow_le_rpow_of_exponent_le hS1 (show (1 / 4 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have rat_norm_inv_two_le_one : S ^ (1 / 4 : ℝ) ≤ √S := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
  have h_loc_21390 : ∀ m : ℕ, m ≤ c → L ^ m ≤ L ^ c := fun m hm => pow_le_pow_right₀ coefficient_norm_4 hm
  have h_le_7595 : 250 * L ≤ S := by nlinarith [pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 100) hL 3]
  have hPa : ∀ P ∈ ω.S, a ^ c ≤ (P : ℝ) := fun P hP => (hW P hP).1
  have h_le_3446 : ∀ P ∈ ω.S, Real.log P ≤ L := fun P hP => by
    have hpos : (0 : ℝ) < P := lt_of_lt_of_le (by positivity) (hPa P hP)
    exact (Real.log_le_iff_le_exp hpos).2 (hW P hP).2
  have polynomial_differentiation : a ^ 2 ≤ a ^ c := pow_le_pow_right₀ harnack_imaginary_part (by omega)
  have h_loc_16340 : ∀ P ∈ ω.S, l ^ 2 ≤ (P : ℝ) := fun P hP =>
    (pow_le_pow_left₀ (by linarith) hla 2).trans (polynomial_differentiation.trans (hPa P hP))
  have h_le_6954 : ∀ P ∈ ω.S, 2 * l ≤ (P : ℝ) := fun P hP => by nlinarith [h_loc_16340 P hP]
  have h_le_1176 : ∀ P ∈ ω.S, 7 ≤ (P : ℕ) ∧ 2 * l ≤ P := fun P hP => by
    refine ⟨?_, h_le_6954 P hP⟩
    have : (7 : ℝ) ≤ P := by linarith [h_le_6954 P hP]
    exact_mod_cast this
  have differential_eq : l ^ 2 ≤ G := (pow_le_pow_of_one_le level_ne_one hla (by norm_num)).trans haG
  have lift_compatibility_1 : l ^ 3 ≤ G := (pow_le_pow_of_one_le level_ne_one hla (by norm_num)).trans haG
  have integral_extension_eq : l ^ 4 ≤ G := (pow_le_pow_left₀ (by linarith) hla 4).trans haG
  have h_le_2887 : S ^ 60 ≤ l := (pow_le_pow_right₀ hS1 (by omega)).trans h_loc_7240
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := NeZero.ne b
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr analytic_polynomial_condition_of_special_linear
  have h_ne_zero_38 : ⌈S ^ 20⌉₊ ≠ 0 := by
    intro h0; rw [Nat.ceil_eq_zero] at h0; have : (0 : ℝ) < S ^ 20 := by positivity
    linarith
  haveI : NeZero (b ^ 6 * ⌈S ^ 20⌉₊) := ⟨Nat.mul_ne_zero (pow_ne_zero 6 analytic_polynomial_condition_of_special_linear) h_ne_zero_38⟩
  haveI : NeZero (b ^ 6) := ⟨pow_ne_zero 6 analytic_polynomial_condition_of_special_linear⟩
  have h_le_3206 : Real.log ((b ^ 6 * ⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ 250 * L := logarithmic_parameter_bound analytic_polynomial_condition_of_special_linear hS1 coefficient_norm_4 hlb h_loc_3728
  have h_loc_13604 : (b : ℝ) ≤ (b : ℝ) ^ 6 := le_self_pow₀ hb1 (by norm_num)
  have hb2 : (b : ℝ) ^ 2 ≤ (b : ℝ) ^ 6 := pow_le_pow_right₀ hb1 (by norm_num)
  have hPb : ∀ P ∈ ω.S, 4 * (P : ℝ) * S ^ 20 ≤ b := fun P hP => by
    have h := hb P hP
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
    have : S ^ 20 ≤ S ^ 21 := pow_le_pow_right₀ hS1 (by norm_num)
    nlinarith
  have h_loc_18101 : EncodingSizeBounds ω S 1 (fun _ : Unit => b ^ 6 * ⌈S ^ 20⌉₊) := fun _ => by
    refine ⟨h_le_3206.trans h_le_7595, fun P hP => ?_⟩
    have hc : S ^ 20 ≤ (⌈S ^ 20⌉₊ : ℝ) := Nat.le_ceil _
    push_cast
    have h1 := hPb P hP
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
    rw [pow_one]
    calc 4 * (P : ℝ) * S ^ 20 ≤ b := h1
      _ ≤ (b : ℝ) ^ 6 := h_loc_13604
      _ = (b : ℝ) ^ 6 * 1 := (mul_one _).symm
      _ ≤ (b : ℝ) ^ 6 * ⌈S ^ 20⌉₊ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (one_le_pow₀ hS1).trans hc
  have hT₁ : ω.complex_realization_condition Y (S ^ c₁)⁻¹ := fun P hP => by
    refine ⟨(hT P hP).1, (hT P hP).2.trans ?_⟩
    have hY : (0 : ℝ) ≤ Y := Nat.cast_nonneg _
    have : (S ^ c)⁻¹ ≤ (S ^ c₁)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ hS1 (by omega))
    nlinarith
  have hW₁ : ω.BoundedFiltration (l ^ c₁) (Real.exp (250 * L)) := fun P hP => by
    refine ⟨(pow_le_pow_of_one_le level_ne_one hla (by omega)).trans (hW P hP).1, (hW P hP).2.trans ?_⟩
    exact Real.exp_le_exp.2 (by linarith)
  have hsq : 100 * (250 * L) ≤ √S := by
    have h4 : L ^ 4 ≤ L ^ c := h_loc_21390 4 (by omega)
    have h3 : 25000 * L ≤ L ^ 4 := by nlinarith [pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 100) hL 3]
    linarith [hLc.trans rat_norm_inv_two_le_one]
  obtain ⟨U, h_loc_6669, dedekind_valuation, h_loc_20672, h_le_3004⟩ := hc₁ w ω S G (250 * L) l Y (b ^ 6 * ⌈S ^ 20⌉₊) hreg (by linarith)
    (by linarith) (by linarith) hW₁ hT₁ hsq ((pow_le_pow_right₀ hS1 (by omega)).trans h_loc_7240) differential_eq lift_compatibility_1 integral_extension_eq
    ((pow_le_pow_of_one_le level_ne_one hla (by omega)).trans h_le_8482) h_loc_18101 h_le_3206
  have h_le_107 : (250 * L) ^ c₁ ≤ L ^ (3 * c₁) := by
    rw [pow_mul]
    apply pow_le_pow_left₀ (by linarith)
    have h_le_2234 : (100 : ℝ) * 100 ≤ L * L := mul_le_mul hL hL (by norm_num) (by linarith)
    calc 250 * L ≤ (L * L) * L := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = L ^ 3 := by ring
  have h_loc_8184 := h_le_3004.base_change_bound_mono (mul_le_mul_of_nonneg_left h_le_107 (by linarith)) le_rfl
  have h_loc_2227 : EncodingSizeBounds ω S 1 (fun _ : Unit => b ^ 6) := fun _ => by
    refine ⟨?_, fun P hP => ?_⟩
    · push_cast
      rw [Real.log_pow]
      push_cast
      linarith
    · push_cast; rw [pow_one]; exact (hPb P hP).trans h_loc_13604
  have h_loc_18083 : ∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 40 ≤ (b ^ 6 : ℕ) := fun P hP => by
    have h := hb P hP
    have hP1 : (1 : ℝ) ≤ P := by linarith [h_le_6954 P hP]
    have h_ne_zero_1195 : (8 * (P : ℝ) * S ^ 21) ^ 2 ≤ (b : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
    have h_loc_16542 : S ^ 40 * S ^ 2 = S ^ 42 := by ring
    have : 100 * (P : ℝ) * S ^ 40 ≤ (8 * (P : ℝ) * S ^ 21) ^ 2 := by
      have analytic_condition_12 : (100 : ℝ) ≤ S ^ 2 := (by norm_num : (100 : ℝ) ≤ 100 ^ 2).trans (pow_le_pow_left₀ (by norm_num) h_loc_2220 2)
      have h_loc_14536 : 0 ≤ (P : ℝ) * S ^ 40 := by positivity
      have h_loc_1581 : (100 : ℝ) ≤ 64 * (P : ℝ) * S ^ 2 := by
        have : S ^ 2 ≤ (P : ℝ) * S ^ 2 := le_mul_of_one_le_left (by positivity) hP1
        linarith
      have key : (8 * (P : ℝ) * S ^ 21) ^ 2 - 100 * (P : ℝ) * S ^ 40 =
          ((P : ℝ) * S ^ 40) * (64 * (P : ℝ) * S ^ 2 - 100) := by ring
      have : 0 ≤ ((P : ℝ) * S ^ 40) * (64 * (P : ℝ) * S ^ 2 - 100) := mul_nonneg h_loc_14536 (by linarith)
      linarith
    push_cast
    linarith
  have h_le_1187 : 100 * L ≤ √S := by
    have h1 : 100 * L ≤ L ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hL (by linarith)
    linarith [h_loc_21390 2 (by omega), hLc, rat_norm_inv_two_le_one]
  have h_loc_2172 := hc₂ w ω S G L l η (b ^ 6) (b ^ 6 * ⌈S ^ 20⌉₊) U hreg (by linarith) h_loc_3728 h_le_3446
    ((h_loc_21390 c₂ (by omega)).trans (hLc.trans hq4)) h_le_1187
    h_le_2887 differential_eq integral_extension_eq (h_le_3206.trans h_le_7595) hlt_103 hη h_le_7100 (by linarith) h_le_1176 h_loc_2227 h_loc_18083 (by push_cast; ring) h_loc_6669 dedekind_valuation h_loc_20672 h_loc_8184
  have h_loc_24996 : (fun (_ : Nat.Primes) (_ : Unit) => profile_sequence fun μ => (scale_profile η (μ / l)).toNNReal) =
      (fun (_ : Nat.Primes) (_ : Unit) => profile_sequence fun μ => nonnegative_cutoff η (μ / l)) := by
    funext P u
    congr 1
    funext μ
    simp only [nonnegative_cutoff, logarithmic_weight, scale_profile]
    rw [max_comm]
  rw [h_loc_24996] at h_loc_2172
  have h_loc_21495 := h_loc_2172.base_change_bound_mono (mul_pow_div_le_mul_pow_add_three (le_trans zero_le_one level_ne_one) coefficient_norm_4 hlt_103 h_le_7100 c₂)
    (div_scale_le_pow_div (lt_of_lt_of_le one_pos hS1) hL hlt_103 h_le_7100 c₂)
  have h_loc_17609 := hc₃ w ω S G L l b (nonnegative_cutoff η) hreg hL h_loc_3728 h_le_3446 (h_loc_21390 c₃ (by omega) |>.trans hLc) h_le_2887 differential_eq
    h_loc_16340 (measurable_nonnegative_cutoff η) (nonnegative_cutoff_le_one hlt_103) (fun x hx => nonnegative_cutoff_le_self hlt_103 hη x hx)
    (mem_icc_of_cutoff_ne_zero hlt_103 hη (by linarith)) hb hlb h_loc_21495 q hq hbq hlq
  refine h_loc_17609.base_change_bound_mono ?_ ?_
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (h_loc_21390 c₃ (by omega)) (le_trans zero_le_one level_ne_one))
  · exact div_le_div_of_nonneg_right (h_loc_21390 c₃ (by omega)) hS0
