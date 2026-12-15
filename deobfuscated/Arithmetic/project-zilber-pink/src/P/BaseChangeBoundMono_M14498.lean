module
public import P.PolynomialOrderBoundLe_M92276
public import P.LogScaleGrowthBound_M53884
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.MeasurableIndexedTransform_M94669
public import P.BaseChangeBoundMono_M52401

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem FlatUltrafilterModel.BaseChangeCompatibility.base_change_bound_mono {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.BaseChangeCompatibility ω S n a β q B e) (hB : B ≤ B') (he : e ≤ e') : w.BaseChangeCompatibility ω S n a β q B' e' := by
  intro X hX
  obtain ⟨y, f, hy, eq_zero_of_rat_mul_integral, hfe, hf⟩ := h X hX
  exact ⟨y, f, ⟨hy.fin, hy.mean, hy.range, hy.ht.trans hB⟩, eq_zero_of_rat_mul_integral, hfe.trans he, hf⟩

set_option maxHeartbeats 800000 in
theorem exists_galois_scale_exponent_1 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hP : galois_profile_base_change_bound L) :
    ∃ c : ℕ, ∀ (w : FlatUltrafilterModel L) (ω : indexed_polynomial_family_parameter_condition) (β : L ≃ₐ[ℚ] L) (S G iterated_ratio_closure η l a : ℝ) (Y b q : ℕ) [NeZero b] [NeZero q],
    w.UltrafilterScale ω S G → w.extension_set_of_finset ≤ iterated_ratio_closure → 100 ≤ iterated_ratio_closure → Real.log S ≤ iterated_ratio_closure → Real.log G ≤ iterated_ratio_closure → iterated_ratio_closure ^ c ≤ S ^ (1 / 4 : ℝ) →
    0 < η → η ≤ 1 / 5 → 1 / η ≤ iterated_ratio_closure → S ^ c ≤ l → l ≤ a → a ^ c ≤ Y → a ^ 4 ≤ G →
    ω.BoundedFiltration (a ^ c) (Real.exp iterated_ratio_closure) → w.parameter_size_condition ω Y (S ^ c)⁻¹ →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * iterated_ratio_closure →
    w.EncodingSizeBounds ω S 1 (fun _ : Unit => q) → b ≤ q → Real.log q ≤ S ^ (1 / 4 : ℝ) →
    w.BaseChangeCompatibility ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => profile_sequence fun μ => scaled_error iterated_ratio_closure (nonnegative_cutoff η) (μ / l)) β
      (fun _ => q) (l * (∫ x, (scaled_error iterated_ratio_closure (nonnegative_cutoff η) x : ℝ)) * Real.log q + l * iterated_ratio_closure ^ c) (iterated_ratio_closure ^ c / S) := by
  obtain ⟨c₁, hc₁⟩ := hP
  obtain ⟨c₂, hc₂⟩ := log_scale_growth_bound L (3 * c₁)
  obtain ⟨c₃, hc₃⟩ := exists_prime_scale_exponent L (c₂ + 3)
  refine ⟨c₁ + c₂ + c₃ + 60, ?_⟩
  intro w ω β S G iterated_ratio_closure η l a Y b q _ _ hreg extension_size_le hL h_loc_3728 h_loc_10339 hLc hlt_103 hη h_arg_3924 h_loc_7240 hla h_le_8482 haG hW hT hb hlb hq hbq hlq
  set c := c₁ + c₂ + c₃ + 60 with h_arg_12545
  have h_loc_2220 : 100 ≤ S := hreg.1.1
  have hd : (Fintype.card w.D : ℝ) ≤ iterated_ratio_closure := w.card_domain_le_bound.trans extension_size_le
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 ≤ S := by linarith
  have coefficient_norm_4 : 1 ≤ iterated_ratio_closure := by linarith
  have hSc : S ≤ S ^ c := le_self_pow₀ hS1 (by omega)
  have h_le_8448 : 100 ≤ l := by linarith
  have level_ne_one : 1 ≤ l := by linarith
  have harnack_imaginary_part : 1 ≤ a := level_ne_one.trans hla
  have exponential_coordinates : iterated_ratio_closure ^ 4 ≤ S := fourth_pow_le_of_le_fourth_root (by omega) hL hS0 hLc
  have hq4 : S ^ (1 / 4 : ℝ) ≤ S := by
    have := Real.rpow_le_rpow_of_exponent_le hS1 (show (1 / 4 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have rat_norm_inv_two_le_one : S ^ (1 / 4 : ℝ) ≤ √S := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
  have h_loc_21390 : ∀ m : ℕ, m ≤ c → iterated_ratio_closure ^ m ≤ iterated_ratio_closure ^ c := fun m hm => pow_le_pow_right₀ coefficient_norm_4 hm
  have h_le_7595 : 250 * iterated_ratio_closure ≤ S := by nlinarith [pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 100) hL 3]
  have hPa : ∀ P ∈ ω.S, a ^ c ≤ (P : ℝ) := fun P hP => (hW P hP).1
  have h_le_3446 : ∀ P ∈ ω.S, Real.log P ≤ iterated_ratio_closure := fun P hP => by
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
  have h_le_3206 : Real.log ((b ^ 6 * ⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ 250 * iterated_ratio_closure := logarithmic_parameter_bound analytic_polynomial_condition_of_special_linear hS1 coefficient_norm_4 hlb h_loc_3728
  have h_loc_13604 : (b : ℝ) ≤ (b : ℝ) ^ 6 := le_self_pow₀ hb1 (by norm_num)
  have hb2 : (b : ℝ) ^ 2 ≤ (b : ℝ) ^ 6 := pow_le_pow_right₀ hb1 (by norm_num)
  have hPb : ∀ P ∈ ω.S, 4 * (P : ℝ) * S ^ 20 ≤ b := fun P hP => by
    have h := hb P hP
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
    have : S ^ 20 ≤ S ^ 21 := pow_le_pow_right₀ hS1 (by norm_num)
    nlinarith
  have h_le_5359 : iterated_ratio_closure * (250 * iterated_ratio_closure) ≤ S := by nlinarith [pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 100) hL 2]
  have h_loc_18101 : w.EncodingSizeBounds ω S 1 (fun _ : Unit => b ^ 6 * ⌈S ^ 20⌉₊) := fun _ => by
    refine ⟨?_, fun P hP => ?_⟩
    · calc (Fintype.card w.D : ℝ) * Real.log ((b ^ 6 * ⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ (Fintype.card w.D : ℝ) * (250 * iterated_ratio_closure) :=
            mul_le_mul_of_nonneg_left h_le_3206 has_matrix_derivative_at_ratio
        _ ≤ iterated_ratio_closure * (250 * iterated_ratio_closure) := mul_le_mul_of_nonneg_right hd (by linarith)
        _ ≤ S := h_le_5359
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
  have hT₁ : w.parameter_size_condition ω Y (S ^ c₁)⁻¹ :=
    FlatUltrafilterModel.parameter_size_condition.mono (w := w) (inv_anti₀ (by positivity) (pow_le_pow_right₀ hS1 (by omega))) hT
  have hW₁ : ω.BoundedFiltration (l ^ c₁) (Real.exp (250 * iterated_ratio_closure)) := fun P hP => by
    refine ⟨(pow_le_pow_of_one_le level_ne_one hla (by omega)).trans (hW P hP).1, (hW P hP).2.trans ?_⟩
    exact Real.exp_le_exp.2 (by linarith)
  have hsq : 100 * (250 * iterated_ratio_closure) ≤ √S := by
    have h4 : iterated_ratio_closure ^ 4 ≤ iterated_ratio_closure ^ c := h_loc_21390 4 (by omega)
    have h3 : 25000 * iterated_ratio_closure ≤ iterated_ratio_closure ^ 4 := by nlinarith [pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 100) hL 3]
    linarith [hLc.trans rat_norm_inv_two_le_one]
  obtain ⟨U, h_loc_6669, dedekind_valuation, h_loc_20672, h_le_3004⟩ := hc₁ w ω β S G (250 * iterated_ratio_closure) l Y (b ^ 6 * ⌈S ^ 20⌉₊) hreg (by linarith) (by linarith)
    (by linarith) (by linarith) hW₁ hT₁ hsq ((pow_le_pow_right₀ hS1 (by omega)).trans h_loc_7240) differential_eq lift_compatibility_1 integral_extension_eq
    ((pow_le_pow_of_one_le level_ne_one hla (by omega)).trans h_le_8482) h_loc_18101 h_le_3206
  have h_le_107 : (250 * iterated_ratio_closure) ^ c₁ ≤ iterated_ratio_closure ^ (3 * c₁) := by
    rw [pow_mul]
    apply pow_le_pow_left₀ (by linarith)
    have h_le_2234 : (100 : ℝ) * 100 ≤ iterated_ratio_closure * iterated_ratio_closure := mul_le_mul hL hL (by norm_num) (by linarith)
    calc 250 * iterated_ratio_closure ≤ (iterated_ratio_closure * iterated_ratio_closure) * iterated_ratio_closure := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = iterated_ratio_closure ^ 3 := by ring
  have h_loc_8184 := h_le_3004.base_change_bound_mono (mul_le_mul_of_nonneg_left h_le_107 (by linarith)) le_rfl
  have h_loc_2227 : w.EncodingSizeBounds ω S 1 (fun _ : Unit => b ^ 6) := fun _ => by
    refine ⟨?_, fun P hP => ?_⟩
    · push_cast
      rw [Real.log_pow]
      push_cast
      have abv_100 : (Fintype.card w.D : ℝ) * (6 * Real.log b) ≤ (Fintype.card w.D : ℝ) * (250 * iterated_ratio_closure) :=
        mul_le_mul_of_nonneg_left (by linarith) has_matrix_derivative_at_ratio
      have h7 : (Fintype.card w.D : ℝ) * (250 * iterated_ratio_closure) ≤ iterated_ratio_closure * (250 * iterated_ratio_closure) := mul_le_mul_of_nonneg_right hd (by linarith)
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
  have h_le_1187 : 100 * iterated_ratio_closure ≤ √S := by
    have h1 : 100 * iterated_ratio_closure ≤ iterated_ratio_closure ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hL (by linarith)
    linarith [h_loc_21390 2 (by omega), hLc, rat_norm_inv_two_le_one]
  have h_loc_2172 := hc₂ w ω β S G iterated_ratio_closure l η (b ^ 6) (b ^ 6 * ⌈S ^ 20⌉₊) U hreg extension_size_le (by linarith) h_loc_3728 h_le_3446
    ((h_loc_21390 c₂ (by omega)).trans (hLc.trans hq4)) h_le_1187
    h_le_2887 differential_eq integral_extension_eq (h_loc_18101 ()).1 hlt_103 hη h_arg_3924 (by linarith) h_le_1176 h_loc_2227 h_loc_18083 (by push_cast; ring) h_loc_6669 dedekind_valuation h_loc_20672 h_loc_8184
  have h_loc_24996 : (fun (_ : Nat.Primes) (_ : Unit) => profile_sequence fun μ => (scale_profile η (μ / l)).toNNReal) =
      (fun (_ : Nat.Primes) (_ : Unit) => profile_sequence fun μ => nonnegative_cutoff η (μ / l)) := by
    funext P u
    congr 1
    funext μ
    simp only [nonnegative_cutoff, logarithmic_weight, scale_profile]
    rw [max_comm]
  rw [h_loc_24996] at h_loc_2172
  have h_loc_21495 := h_loc_2172.base_change_bound_mono (mul_pow_div_le_mul_pow_add_three (le_trans zero_le_one level_ne_one) coefficient_norm_4 hlt_103 h_arg_3924 c₂)
    (div_scale_le_pow_div (lt_of_lt_of_le one_pos hS1) hL hlt_103 h_arg_3924 c₂)
  have h_loc_17609 := hc₃ w ω β S G iterated_ratio_closure l b (nonnegative_cutoff η) hreg extension_size_le hL h_loc_3728 h_le_3446 (h_loc_21390 c₃ (by omega) |>.trans hLc) h_le_2887 differential_eq
    h_loc_16340 (measurable_nonnegative_cutoff η) (nonnegative_cutoff_le_one hlt_103) (fun x hx => nonnegative_cutoff_le_self hlt_103 hη x hx)
    (mem_icc_of_cutoff_ne_zero hlt_103 hη (by linarith)) hb hlb h_loc_21495 q hq hbq hlq
  refine h_loc_17609.base_change_bound_mono ?_ ?_
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (h_loc_21390 c₃ (by omega)) (le_trans zero_le_one level_ne_one))
  · exact div_le_div_of_nonneg_right (h_loc_21390 c₃ (by omega)) hS0

end com_125.Field.Quantitative_1
