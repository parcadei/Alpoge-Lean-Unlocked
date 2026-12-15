module
public import P.PolynomialOrderBoundLe_M92276
public import P.LogScaleGrowthBound_M53884
public import P.EvalWeightedHomogeneousScale_M55214
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.LogScaleGrowthBound_M06917
public import P.MeasurableIndexedTransform_M94669

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1.ArithmeticAverages_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


private theorem base_change_compatibility_mono_1 {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.BaseChangeCompatibility ω S n a β q B e) (hB : B ≤ B') (he : e ≤ e') : w.BaseChangeCompatibility ω S n a β q B' e' :=
  fun X hX => (h X hX).mono hB he

private theorem pow_le_pow_of_one_le_1 {x y : ℝ} {m n : ℕ} (hx : 1 ≤ x) (hxy : x ≤ y) (hmn : m ≤ n) :
    x ^ m ≤ y ^ n :=
  (pow_le_pow_left₀ (by linarith) hxy m).trans (pow_le_pow_right₀ (hx.trans hxy) hmn)

private theorem log_mul_ceil_pow_le {b : ℕ} {S iterated_ratio_closure : ℝ} (hb : b ≠ 0) (hS : 1 ≤ S) (hL : 1 ≤ iterated_ratio_closure)
    (hlb : Real.log b ≤ 30 * iterated_ratio_closure) (h_mem_1551 : Real.log S ≤ iterated_ratio_closure) : Real.log ((b ^ 6 * ⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ 250 * iterated_ratio_closure := by
  have h_loc_6700 : 1 ≤ S ^ 20 := one_le_pow₀ hS
  have hcpos : (0 : ℝ) < ⌈S ^ 20⌉₊ := by
    have : (0 : ℕ) < ⌈S ^ 20⌉₊ := Nat.ceil_pos.mpr (by linarith)
    exact_mod_cast this
  have analytic_polynomial_condition_of_special_linear : ((b : ℝ)) ≠ 0 := by exact_mod_cast hb
  have hceil : (⌈S ^ 20⌉₊ : ℝ) ≤ 2 * S ^ 20 := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ S ^ 20)
    linarith
  push_cast
  rw [Real.log_mul (pow_ne_zero 6 analytic_polynomial_condition_of_special_linear) hcpos.ne', Real.log_pow]
  have h2 : Real.log (⌈S ^ 20⌉₊ : ℝ) ≤ Real.log 2 + 20 * Real.log S := by
    calc Real.log (⌈S ^ 20⌉₊ : ℝ) ≤ Real.log (2 * S ^ 20) := Real.log_le_log hcpos hceil
      _ = Real.log 2 + 20 * Real.log S := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
  have exc_100 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  push_cast
  linarith

private theorem scale_profile_to_nnreal (η : ℝ) (l : ℝ) :
    (fun μ => (scale_profile η (μ / l)).toNNReal) = fun μ => nonnegative_cutoff η (μ / l) := by
  funext μ
  simp only [nonnegative_cutoff, logarithmic_weight, scale_profile]
  rw [max_comm]

theorem exists_galois_scale_exponent_1 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hP : galois_profile_base_change_bound L) :
    ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c → ∀ (w : FlatUltrafilterModel L) (ω : indexed_polynomial_family_parameter_condition) (β : L ≃ₐ[ℚ] L) (S G iterated_ratio_closure η l a : ℝ)
    (Y b q : ℕ) [NeZero b] [NeZero q],
    w.UltrafilterScale ω S G → w.extension_set_of_finset ≤ iterated_ratio_closure → 100 ≤ iterated_ratio_closure → Real.log S ≤ iterated_ratio_closure → Real.log G ≤ iterated_ratio_closure → iterated_ratio_closure ^ c ≤ S ^ (1 / 4 : ℝ) →
    0 < η → η ≤ 1 / 5 → 1 / η ≤ iterated_ratio_closure → S ^ c ≤ l → l ≤ a → a ^ c ≤ Y → a ^ 4 ≤ G →
    ω.BoundedFiltration (a ^ c) (Real.exp iterated_ratio_closure) → w.parameter_size_condition ω Y (S ^ c)⁻¹ →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * iterated_ratio_closure →
    w.EncodingSizeBounds ω S 1 (fun _ : Unit => q) → b ≤ q → Real.log q ≤ S ^ (1 / 4 : ℝ) →
    w.BaseChangeCompatibility ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => profile_sequence fun μ => scaled_error iterated_ratio_closure (nonnegative_cutoff η) (μ / l)) β
      (fun _ => q) (l * (∫ x, (scaled_error iterated_ratio_closure (nonnegative_cutoff η) x : ℝ)) * Real.log q + l * iterated_ratio_closure ^ c₁) (iterated_ratio_closure ^ c₁ / S) := by
  obtain ⟨coordinate_field_const, h_arg_5202⟩ := hP
  obtain ⟨eq_zero_of_forall_lie_eq_zero, h_loc_5768⟩ := log_scale_growth_bound L (3 * coordinate_field_const)
  obtain ⟨tot_100, hchain⟩ := exists_prime_scale_exponent L (eq_zero_of_forall_lie_eq_zero + 3)
  refine ⟨coordinate_field_const + eq_zero_of_forall_lie_eq_zero + tot_100 + 60, ?_⟩
  intro c hc w ω β S G iterated_ratio_closure η l a Y b q _ _ hreg extension_size_le hL h_mem_1551 h_loc_18329 hLc hη complex_coordinates h_arg_3924 h_loc_7240 hla h_le_8482 haG hW hT h_le_4639 hlb h_loc_15316 hbq hlq
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have coefficient_norm_4 : (1 : ℝ) ≤ iterated_ratio_closure := by linarith
  have h_loc_21733 : coordinate_field_const ≤ c := by omega
  have h_loc_6340 : eq_zero_of_forall_lie_eq_zero ≤ c := by omega
  have h_loc_19548 : tot_100 ≤ c := by omega
  have h_le_6738 : 60 ≤ c := by omega
  have hq4 : S ^ (1 / 4 : ℝ) ≤ S := by
    calc S ^ (1 / 4 : ℝ) ≤ S ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
      _ = S := Real.rpow_one S
  have hL2 : iterated_ratio_closure ^ 2 ≤ S ^ (1 / 4 : ℝ) := (pow_le_pow_right₀ coefficient_norm_4 (by omega : 2 ≤ c)).trans hLc
  have exponential_coordinates : iterated_ratio_closure ^ 4 ≤ √S := by
    have h0 : 0 ≤ S ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
    have h1 : (S ^ (1 / 4 : ℝ)) ^ 2 = √S := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    calc iterated_ratio_closure ^ 4 = (iterated_ratio_closure ^ 2) ^ 2 := by ring
      _ ≤ (S ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hL2 2
      _ = √S := h1
  have h_le_2234 : (10000 : ℝ) ≤ iterated_ratio_closure ^ 2 := by
    calc (10000 : ℝ) = 100 * 100 := by norm_num
      _ ≤ iterated_ratio_closure * iterated_ratio_closure := mul_le_mul hL hL (by norm_num) (by linarith)
      _ = iterated_ratio_closure ^ 2 := by ring
  have period_coordinates_2 : 10000 * iterated_ratio_closure ≤ iterated_ratio_closure ^ 3 := by
    have : iterated_ratio_closure ^ 3 = iterated_ratio_closure ^ 2 * iterated_ratio_closure := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right h_le_2234 (by linarith)
  have h_le_3751 : 1000000 * iterated_ratio_closure ≤ iterated_ratio_closure ^ 4 := by
    calc 1000000 * iterated_ratio_closure = (10000 * iterated_ratio_closure) * 100 := by ring
      _ ≤ iterated_ratio_closure ^ 3 * iterated_ratio_closure := mul_le_mul period_coordinates_2 hL (by norm_num) (by positivity)
      _ = iterated_ratio_closure ^ 4 := by ring
  have h_loc_24654 : 100 * (250 * iterated_ratio_closure) ≤ √S := by linarith
  have h_loc_3728 : iterated_ratio_closure ^ 4 ≤ S := by
    have h2 : √S ≤ S := by
      refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
      have := mul_le_mul_of_nonneg_left hS1 (by linarith : (0 : ℝ) ≤ S)
      linarith
    exact exponential_coordinates.trans h2
  have h_le_7595 : 250 * iterated_ratio_closure ≤ S := by linarith
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ (Fintype.card w.D : ℝ) := by positivity
  have hd : (Fintype.card w.D : ℝ) ≤ iterated_ratio_closure := w.card_domain_le_bound.trans extension_size_le
  have h_le_6267 : iterated_ratio_closure * (250 * iterated_ratio_closure) ≤ S := by
    have e : iterated_ratio_closure ^ 4 = iterated_ratio_closure ^ 2 * iterated_ratio_closure ^ 2 := by ring
    nlinarith [h_le_2234, h_loc_3728]
  have h_mem_842 : ∀ x : ℝ, x ≤ 250 * iterated_ratio_closure → (Fintype.card w.D : ℝ) * x ≤ S := fun x hx =>
    (mul_le_mul_of_nonneg_left hx has_matrix_derivative_at_ratio).trans ((mul_le_mul_of_nonneg_right hd (by linarith)).trans h_le_6267)
  have h_le_4665 : iterated_ratio_closure ^ eq_zero_of_forall_lie_eq_zero ≤ S := (pow_le_pow_right₀ coefficient_norm_4 h_loc_6340).trans (hLc.trans hq4)
  have h_le_1808 : iterated_ratio_closure ^ tot_100 ≤ S ^ (1 / 4 : ℝ) := (pow_le_pow_right₀ coefficient_norm_4 h_loc_19548).trans hLc
  have hSc : S ≤ S ^ c := le_self_pow₀ hS1 (by omega)
  have h_le_8448 : (100 : ℝ) ≤ l := by linarith
  have level_ne_one : (1 : ℝ) ≤ l := by linarith
  have exc_100 : (2 : ℝ) ≤ l := by linarith
  have h_le_2887 : S ^ 60 ≤ l := (pow_le_pow_right₀ hS1 h_le_6738).trans h_loc_7240
  have h_le_3677 : S ^ coordinate_field_const ≤ l := (pow_le_pow_right₀ hS1 h_loc_21733).trans h_loc_7240
  have h_loc_18329 : ∀ k, k ≤ 4 → l ^ k ≤ G := fun k hk => (pow_le_pow_of_one_le_1 level_ne_one hla hk).trans haG
  have h_loc_2689 : l ^ coordinate_field_const ≤ (Y : ℝ) := (pow_le_pow_of_one_le_1 level_ne_one hla h_loc_21733).trans h_le_8482
  have h_inj_58 : ∀ P ∈ ω.S, l ^ 2 ≤ (P : ℝ) ∧ 2 * l ≤ (P : ℝ) ∧ l ^ coordinate_field_const ≤ (P : ℝ) ∧ Real.log P ≤ iterated_ratio_closure ∧
      (P : ℝ) ≤ Real.exp iterated_ratio_closure := by
    intro P hP
    obtain ⟨h1, h2⟩ := hW P hP
    have h_le_1029 : l ^ 2 ≤ (P : ℝ) := (pow_le_pow_of_one_le_1 level_ne_one hla (by omega : 2 ≤ c)).trans h1
    have h_lt_117 : (0 : ℝ) < (P : ℝ) := by exact_mod_cast P.prop.pos
    have h_loc_3173 : 2 * l ≤ l * l := mul_le_mul_of_nonneg_right exc_100 (by linarith)
    refine ⟨h_le_1029, by linarith [h_loc_3173, show l ^ 2 = l * l by ring], (pow_le_pow_of_one_le_1 level_ne_one hla h_loc_21733).trans h1, ?_, h2⟩
    calc Real.log P ≤ Real.log (Real.exp iterated_ratio_closure) := Real.log_le_log h_lt_117 h2
      _ = iterated_ratio_closure := Real.log_exp iterated_ratio_closure
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne b)
  have h_loc_13604 : (b : ℝ) ≤ (b : ℝ) ^ 6 := le_self_pow₀ hb1 (by norm_num)
  have h_le_799 : S ^ 20 ≤ S ^ 21 := pow_le_pow_right₀ hS1 (by norm_num)
  have h_mem_2555 : ∀ P ∈ ω.S, 4 * (P : ℝ) * S ^ 20 ≤ b := by
    intro P hP
    have h_lt_117 : (0 : ℝ) ≤ (P : ℝ) := by positivity
    have := h_le_4639 P hP
    have : (P : ℝ) * S ^ 20 ≤ (P : ℝ) * S ^ 21 := mul_le_mul_of_nonneg_left h_le_799 h_lt_117
    have : (0 : ℝ) ≤ (P : ℝ) * S ^ 21 := by positivity
    linarith
  have hceil : (1 : ℝ) ≤ (⌈S ^ 20⌉₊ : ℝ) := by
    have : (0 : ℕ) < ⌈S ^ 20⌉₊ := Nat.ceil_pos.mpr (by positivity)
    exact_mod_cast this
  have hq₁ : b ^ 6 * ⌈S ^ 20⌉₊ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (NeZero.ne b)) (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr (by positivity)))
  have : NeZero (b ^ 6 * ⌈S ^ 20⌉₊) := ⟨hq₁⟩
  have : NeZero (b ^ 6) := ⟨pow_ne_zero _ (NeZero.ne b)⟩
  have h_loc_21928 : Real.log ((b ^ 6 * ⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ 250 * iterated_ratio_closure := log_mul_ceil_pow_le (NeZero.ne b) hS1 coefficient_norm_4 hlb h_mem_1551
  have h_loc_18234 : (Fintype.card w.D : ℝ) * Real.log ((b ^ 6 * ⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ S := h_mem_842 _ h_loc_21928
  have h_loc_18101 : w.EncodingSizeBounds ω S 1 (fun _ : Unit => b ^ 6 * ⌈S ^ 20⌉₊) := by
    intro _
    refine ⟨h_loc_18234, fun P hP => ?_⟩
    push_cast
    have := h_mem_2555 P hP
    have h_loc_8970 : (b : ℝ) ^ 6 ≤ (b : ℝ) ^ 6 * (⌈S ^ 20⌉₊ : ℝ) := le_mul_of_one_le_right (by positivity) hceil
    rw [pow_one]
    linarith
  have h_loc_2227 : w.EncodingSizeBounds ω S 1 (fun _ : Unit => b ^ 6) := by
    intro _
    refine ⟨?_, fun P hP => ?_⟩
    · push_cast
      rw [Real.log_pow]
      push_cast
      exact h_mem_842 _ (by linarith)
    · push_cast
      rw [pow_one]
      linarith [h_mem_2555 P hP]
  have h_loc_18083 : ∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 40 ≤ ((b ^ 6 : ℕ) : ℝ) := by
    intro P hP
    push_cast
    have h_le_1176 : (7 : ℝ) ≤ (P : ℝ) := by exact_mod_cast ω.seven_le_mem P hP
    have h1 := h_le_4639 P hP
    have h_loc_23343 : (0 : ℝ) ≤ S ^ 21 := by positivity
    have h2 : 8 * S ^ 21 ≤ (b : ℝ) := by
      have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ (P : ℝ)) (by positivity : (0 : ℝ) ≤ 8 * S ^ 21)
      linarith
    have h3 : (8 * (P : ℝ) * S ^ 21) * (8 * S ^ 21) ≤ (b : ℝ) * b :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have h4 : (b : ℝ) * b ≤ (b : ℝ) ^ 6 := by
      have : (b : ℝ) ^ 2 ≤ (b : ℝ) ^ 6 := pow_le_pow_right₀ hb1 (by norm_num)
      linarith
    have h5 : 100 * (P : ℝ) * S ^ 40 ≤ (8 * (P : ℝ) * S ^ 21) * (8 * S ^ 21) := by
      have e1 : (8 * (P : ℝ) * S ^ 21) * (8 * S ^ 21) = 64 * (P : ℝ) * S ^ 40 * S ^ 2 := by ring
      rw [e1]
      have abv_100 : (10000 : ℝ) ≤ S ^ 2 := by
        calc (10000 : ℝ) = 100 * 100 := by norm_num
          _ ≤ S * S := mul_le_mul hS hS (by norm_num) (by linarith)
          _ = S ^ 2 := by ring
      have h_loc_14536 : (0 : ℝ) ≤ (P : ℝ) * S ^ 40 := by positivity
      have := mul_le_mul_of_nonneg_left abv_100 h_loc_14536
      linarith
    linarith
  have hW' : ω.BoundedFiltration (l ^ coordinate_field_const) (Real.exp (250 * iterated_ratio_closure)) := fun P hP =>
    ⟨(h_inj_58 P hP).2.2.1, (h_inj_58 P hP).2.2.2.2.trans (Real.exp_le_exp.mpr (by linarith))⟩
  have hT' : w.parameter_size_condition ω Y (S ^ coordinate_field_const)⁻¹ :=
    FlatUltrafilterModel.parameter_size_condition.mono w (inv_anti₀ (by positivity) (pow_le_pow_right₀ hS1 h_loc_21733)) hT
  obtain ⟨U, h_loc_6669, dedekind_valuation, hUI, h_arg_2414⟩ := h_arg_5202 w ω β S G (250 * iterated_ratio_closure) l Y (b ^ 6 * ⌈S ^ 20⌉₊) hreg (by linarith) (by linarith)
    (by linarith) (by linarith) hW' hT' h_loc_24654 h_le_3677
    (h_loc_18329 2 (by norm_num)) (h_loc_18329 3 (by norm_num)) (h_loc_18329 4 le_rfl) h_loc_2689 h_loc_18101 h_loc_21928
  have h_le_110 : ∀ P ∈ ω.S, Real.log P ≤ iterated_ratio_closure := fun P hP => (h_inj_58 P hP).2.2.2.1
  have h_le_8649 : 250 * iterated_ratio_closure ≤ iterated_ratio_closure ^ 3 := by linarith
  have h_loc_23458 : w.BaseChangeCompatibility ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => profile_sequence U) β (fun _ => b ^ 6 * ⌈S ^ 20⌉₊)
      (l * iterated_ratio_closure ^ (3 * coordinate_field_const)) (200 / S) := by
    refine base_change_compatibility_mono_1 h_arg_2414 ?_ le_rfl
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [pow_mul]
    exact pow_le_pow_left₀ (by linarith) h_le_8649 coordinate_field_const
  have h_le_1855 : ∀ P ∈ ω.S, 7 ≤ (P : ℕ) ∧ 2 * l ≤ (P : ℝ) := fun P hP => ⟨ω.seven_le_mem P hP, (h_inj_58 P hP).2.1⟩
  have ht := h_loc_5768 w ω β S G iterated_ratio_closure l η (b ^ 6) (b ^ 6 * ⌈S ^ 20⌉₊) U hreg extension_size_le (by linarith) h_mem_1551 h_le_110 h_le_4665
    (by linarith) h_le_2887 (h_loc_18329 2 (by norm_num)) (h_loc_18329 4 le_rfl) h_loc_18234 hη complex_coordinates h_arg_3924 exc_100 h_le_1855 h_loc_2227 h_loc_18083 rfl
    h_loc_6669 dedekind_valuation hUI h_loc_23458
  rw [scale_profile_to_nnreal] at ht
  have h_lt_154 : 0 < η := hη
  have ht' : w.BaseChangeCompatibility ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => profile_sequence fun μ => nonnegative_cutoff η (μ / l)) β
      (fun _ => b ^ 6) (l * iterated_ratio_closure ^ (eq_zero_of_forall_lie_eq_zero + 3)) (iterated_ratio_closure ^ (eq_zero_of_forall_lie_eq_zero + 3) / S) := by
    refine base_change_compatibility_mono_1 ht ?_ ?_
    · have h_loc_18130 : 0 ≤ l * iterated_ratio_closure ^ eq_zero_of_forall_lie_eq_zero := by positivity
      calc l * iterated_ratio_closure ^ eq_zero_of_forall_lie_eq_zero / η = (l * iterated_ratio_closure ^ eq_zero_of_forall_lie_eq_zero) * (1 / η) := by ring
        _ ≤ (l * iterated_ratio_closure ^ eq_zero_of_forall_lie_eq_zero) * iterated_ratio_closure := mul_le_mul_of_nonneg_left      h_arg_3924 h_loc_18130
        _ ≤ (l * iterated_ratio_closure ^ eq_zero_of_forall_lie_eq_zero) * iterated_ratio_closure ^ 3 := mul_le_mul_of_nonneg_left  (le_self_pow₀ coefficient_norm_4 (by norm_num)) h_loc_18130
        _ = l * iterated_ratio_closure ^ (eq_zero_of_forall_lie_eq_zero + 3) := by ring
    · have hS0 : 0 < S := by linarith
      have h1 : 900 * (1 / η) ≤ iterated_ratio_closure ^ (eq_zero_of_forall_lie_eq_zero + 3) := by
        have h2 : iterated_ratio_closure ^ 3 ≤ iterated_ratio_closure ^ (eq_zero_of_forall_lie_eq_zero + 3) := pow_le_pow_right₀ coefficient_norm_4 (by omega)
        have h3 : 900 * (1 / η) ≤ 900 * iterated_ratio_closure := by linarith
        linarith
      calc 900 / (η * S) = 900 * (1 / η) / S := by field_simp
        _ ≤ iterated_ratio_closure ^ (eq_zero_of_forall_lie_eq_zero + 3) / S := div_le_div_of_nonneg_right h1 hS0.le
  have hc := hchain w ω β S G iterated_ratio_closure l b (nonnegative_cutoff η) hreg extension_size_le hL h_mem_1551 h_le_110 h_le_1808 h_le_2887 (h_loc_18329 2 (by norm_num))
    (fun P hP => (h_inj_58 P hP).1) (measurable_nonnegative_cutoff η) (nonnegative_cutoff_le_one hη)
    (fun x hx => nonnegative_cutoff_le_self hη complex_coordinates x hx) (fun x hx => mem_icc_of_cutoff_ne_zero hη complex_coordinates exc_100 x hx) h_le_4639 hlb ht' q h_loc_15316
    hbq hlq
  refine base_change_compatibility_mono_1 hc ?_ ?_
  · have : l * iterated_ratio_closure ^ tot_100 ≤ l * iterated_ratio_closure ^ (coordinate_field_const + eq_zero_of_forall_lie_eq_zero + tot_100 + 60) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ coefficient_norm_4 (by omega)) (by linarith)
    linarith
  · exact div_le_div_of_nonneg_right (pow_le_pow_right₀ coefficient_norm_4 (by omega)) (by linarith)

end com_125.Field.Quantitative_1.ArithmeticAverages_1
