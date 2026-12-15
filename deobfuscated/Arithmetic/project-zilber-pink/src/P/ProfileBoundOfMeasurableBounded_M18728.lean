module
public import P.GaloisProfileBaseChangeBound_M70160
public import P.PolynomialOrderBoundLe_M92276
public import P.NonnegativeFamilyBoundZero_M75994
public import P.EvalWeightedHomogeneousScale_M55214
public import P.DistLeOfRareResidueError_M62434
public import P.UniformizationOfEncodingBounds_M73993
public import P.LogWindowWeightEqZero_M24022
public import P.LogScaleGrowthBound_M06917
public import P.LogScaleGrowthBound_M53884
public import P.MeasurableIndexedTransform_M94669
public import P.PrimeFamilyEstimate_M49943
public import P.PairedIntegralsEqDiagonal_M44762
public import P.PrimeConeSummability_M96020
public import P.ExpGridBrackets_M66477
public import P.PowLePowOfOneLe_M44124
public import P.ExistsDerivationOverAlgebraicExtension_M42796

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

private theorem profile_sequence_bound_1 {γ : ℝ → ℝ≥0} (hγ : Measurable γ) {B : ℝ≥0} (hB : ∀ μ, γ μ ≤ B) :
    nonnegative_function_family_bound 1 (profile_sequence γ) := by
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold profile_sequence
    split_ifs
    · exact hγ
    · exact measurable_const
  · unfold profile_sequence
    split_ifs
    · exact hB μ
    · simp
  · unfold profile_sequence
    split_ifs <;> simp_all
  · unfold profile_sequence
    simp [show m ≠ 0 by omega]

private theorem profile_bound_of_measurable_bounded (ω : indexed_polynomial_family_parameter_condition) {S : ℝ} (hS : 1 ≤ S) {γ : ℝ → ℝ≥0} (hγ : Measurable γ)
    {B : ℝ≥0} (hB : ∀ μ, γ μ ≤ B) (hBS : (B : ℝ) ≤ S) (exh_100 : ∀ P ∈ ω.S, Real.log P ≤ S) :
    prime_family_estimate ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => profile_sequence γ) := by
  refine ⟨fun P _ => ⟨fun _ => profile_sequence_bound_1 hγ hB, fun _ m μ => ?_⟩, by simpa using hS,
    fun P hP => by simpa using exh_100 P hP⟩
  dsimp only [profile_sequence]
  split_ifs
  · exact (NNReal.coe_le_coe.2 (hB μ)).trans hBS
  · simp only [Pi.zero_apply, NNReal.coe_zero]
    linarith

private theorem prime_family_sum_profile (s : Finset ℤ) (c : ℝ≥0) (γ : ℤ → ℝ → ℝ≥0) :
    (∑ j ∈ s, c • fun (_ : Nat.Primes) (_ : Unit) => profile_sequence (γ j)) =
      fun (_ : Nat.Primes) (_ : Unit) => profile_sequence fun μ => ∑ j ∈ s, c * γ j μ := by
  funext P α m μ
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, profile_sequence]
  split_ifs <;> simp

private theorem integral_cutoff_le_one {e : ℝ → ℝ} {η : ℝ} (he : LipschitzCutoff η e) (hη : 0 < η)
    (complex_coordinates : η ≤ 1 / 5) : ∫ x, e x ≤ 1 := by
  have hle : ∀ x, e x ≤ (Set.Icc (0 : ℝ) 2).indicator (fun _ => (1 / 2 : ℝ)) x := by
    intro x
    by_cases hx : e x = 0
    · rw [hx]
      exact Set.indicator_nonneg (fun _ _ => by norm_num) x
    · have hm := he.supp x hx
      rw [Set.indicator_of_mem (show x ∈ Set.Icc (0 : ℝ) 2 from ⟨by linarith [hm.1], by linarith [hm.2]⟩)]
      exact he.error_le_half x
  calc ∫ x, e x ≤ ∫ x, (Set.Icc (0 : ℝ) 2).indicator (fun _ => (1 / 2 : ℝ)) x :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall he.nonneg)
          ((continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc)
          (Filter.Eventually.of_forall hle)
    _ = 1 := by
      rw [integral_indicator_const _ measurableSet_Icc]
      simp

private theorem log_interval_term_nonneg {e : ℝ → ℝ} {η h β : ℝ} (he : LipschitzCutoff η e) (hη : 0 < η) (complex_coordinates : η ≤ 1 / 5)
    (hh : 0 < h) (hh' : h ≤ η ^ 2 / 100) (j₁ j₂ : ℤ) (μ : ℝ) : 0 ≤ log_interval_term e η h β j₁ j₂ μ := by
  unfold log_interval_term
  split_ifs
  · exact (log_window_weight_mem_unit_interval he hη complex_coordinates hh hh' _ _ _).1
  · exact le_rfl

private theorem log_interval_term_le_one {e : ℝ → ℝ} {η h β : ℝ} (he : LipschitzCutoff η e) (hη : 0 < η) (complex_coordinates : η ≤ 1 / 5)
    (hh : 0 < h) (hh' : h ≤ η ^ 2 / 100) (j₁ j₂ : ℤ) (μ : ℝ) : log_interval_term e η h β j₁ j₂ μ ≤ 1 := by
  unfold log_interval_term
  split_ifs
  · exact (log_window_weight_mem_unit_interval he hη complex_coordinates hh hh' _ _ _).2
  · norm_num

private theorem measurable_log_interval_term_1 (e : ℝ → ℝ) (η h β : ℝ) (j₁ j₂ : ℤ) :
    Measurable (log_interval_term e η h β j₁ j₂) := by
  unfold log_interval_term
  refine Measurable.ite (measurableSet_lt measurable_const measurable_id) ?_ measurable_const
  exact (measurable_from_top (f := fun t : ℤ => log_window_weight e η h j₁ j₂ t)).comp
    (Int.measurable_floor.comp ((Real.measurable_log.comp (measurable_id.div_const β)).div_const h))

private theorem log_product_parameter_estimate (c₁ : ℕ) {lq z Φ exists_minor_with_bounded_coordinates_1 log_product_ratio_le_matrix_bound A h η L S : ℝ} (hL : 100 ≤ L) (h_ne_zero_861 : 0 < A)
    (hqz : lq ≤ z) (h_loc_8439 : 0 ≤ z) (hX1 : 0 ≤ exists_minor_with_bounded_coordinates_1) (h1 : exists_minor_with_bounded_coordinates_1 ≤ Φ + 500 * A * h / η ^ 2) (h2 : log_product_ratio_le_matrix_bound ≤ 100 * A / η)
    (h_le_7100 : 1 / η ≤ L) (h_loc_23704 : S ^ 30 ≤ A) :
    lq * exists_minor_with_bounded_coordinates_1 + L ^ c₁ * log_product_ratio_le_matrix_bound + S ^ 30 ≤ z * Φ + A * (500 * z * h / η ^ 2 + L ^ (c₁ + 70)) := by
  have h_lt_325 : 0 < L := by linarith
  have rational_function_derivation_identity := mul_le_mul hqz h1 hX1 h_loc_8439
  have rat_func_derivation_identity := mul_le_mul_of_nonneg_left h2 (pow_nonneg h_lt_325.le c₁)
  have step3 : 100 * A / η ≤ 100 * A * L := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left h_le_7100 (by linarith)
  have step4 := mul_le_mul_of_nonneg_left step3 (pow_nonneg h_lt_325.le c₁)
  have e1 : 100 * L ^ (c₁ + 1) ≤ L ^ (c₁ + 2) := by
    rw [pow_succ L (c₁ + 1)]
    exact mul_le_mul_of_nonneg_left hL (pow_nonneg h_lt_325.le _) |>.trans_eq' (by ring)
  have e2 : 1 ≤ L ^ (c₁ + 2) := one_le_pow₀ (by linarith)
  have spe_100 : 2 * L ^ (c₁ + 2) ≤ L ^ (c₁ + 3) := by
    rw [pow_succ L (c₁ + 2)]
    have hlo_146 : (2 : ℝ) ≤ L := by linarith
    exact mul_le_mul_of_nonneg_left hlo_146 (pow_nonneg h_lt_325.le _) |>.trans_eq' (by ring)
  have finite_prime_condition_of_max_valuation_diff : L ^ (c₁ + 3) ≤ L ^ (c₁ + 70) := pow_le_pow_right₀ (by linarith) (by omega)
  have h_loc_21390 : 100 * L ^ (c₁ + 1) + 1 ≤ L ^ (c₁ + 70) := by linarith
  have step5 := mul_le_mul_of_nonneg_left h_loc_21390 h_ne_zero_861.le
  have ten_101 : L ^ c₁ * (100 * A * L) = A * (100 * L ^ (c₁ + 1)) := by ring
  have h_loc_2100 : z * (Φ + 500 * A * h / η ^ 2) = z * Φ + A * (500 * z * h / η ^ 2) := by ring
  have hfin : A * (500 * z * h / η ^ 2 + L ^ (c₁ + 70)) = A * (500 * z * h / η ^ 2) + A * L ^ (c₁ + 70) := by
    ring
  have h_loc_16987 : A * (100 * L ^ (c₁ + 1) + 1) = A * (100 * L ^ (c₁ + 1)) + A := by ring
  rw [hfin]
  linarith only [rational_function_derivation_identity, rat_func_derivation_identity, step4, ten_101, h_loc_2100, step5, h_loc_23704, h_loc_16987]

private theorem absorb_scale_error (c₁ : ℕ) {K c S L h η s : ℝ} (hL : 100 ≤ L) (hS0 : 0 < S) (hK1 : 1 ≤ K)
    (hc1 : c ≤ 1) (hh : 0 ≤ h) (hη : 0 < η) (hs : 0 ≤ s) :
    K * (c * (L ^ c₁ / S)) + 1 / S + 550 * h / η * s ≤ L ^ (c₁ + 70) * (K / S + h / η * s) := by
  have h_lt_325 : 0 < L := by linarith
  have coefficient_norm_4 : 1 ≤ L := by linarith
  have h_le_3858 : 0 ≤ L ^ c₁ / S := div_nonneg (pow_nonneg h_lt_325.le _) hS0.le
  have f1 : K * (c * (L ^ c₁ / S)) ≤ K * (L ^ c₁ / S) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  have f2 : 1 / S ≤ K * (L ^ c₁ / S) := by
    have : 1 / S ≤ L ^ c₁ / S := div_le_div_of_nonneg_right (one_le_pow₀ coefficient_norm_4) hS0.le
    have := mul_le_mul_of_nonneg_right hK1 h_le_3858
    linarith
  have hlo_146 : 2 * L ^ c₁ ≤ L ^ (c₁ + 70) := by
    have h1 := pow_le_pow_right₀ coefficient_norm_4 (by omega : c₁ + 1 ≤ c₁ + 70)
    rw [pow_succ] at h1
    have h_loc_16854 : (2 : ℝ) ≤ L := by linarith
    have := mul_le_mul_of_nonneg_left h_loc_16854 (pow_nonneg h_lt_325.le c₁)
    linarith
  have h_le_5495 : 550 ≤ L ^ (c₁ + 70) := by
    have h1 := pow_le_pow_right₀ coefficient_norm_4 (by omega : 2 ≤ c₁ + 70)
    nlinarith
  have map_ring_bifiltration_exp_mul_exp : 2 * (K * (L ^ c₁ / S)) ≤ L ^ (c₁ + 70) * (K / S) := by
    calc 2 * (K * (L ^ c₁ / S)) = K / S * (2 * L ^ c₁) := by ring
      _ ≤ K / S * L ^ (c₁ + 70) := mul_le_mul_of_nonneg_left hlo_146 (div_nonneg (by linarith) hS0.le)
      _ = L ^ (c₁ + 70) * (K / S) := by ring
  have lie_bracket_matrix_intertwine : 550 * h / η * s ≤ L ^ (c₁ + 70) * (h / η * s) := by
    calc 550 * h / η * s = 550 * (h / η * s) := by ring
      _ ≤ L ^ (c₁ + 70) * (h / η * s) := mul_le_mul_of_nonneg_right h_le_5495 (mul_nonneg (div_nonneg hh hη.le) hs)
  have : L ^ (c₁ + 70) * (K / S + h / η * s) = L ^ (c₁ + 70) * (K / S) + L ^ (c₁ + 70) * (h / η * s) := by ring
  rw [this]
  linarith

theorem exists_ultrafilter_interval_constants (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hP : galois_profile_base_change_bound L) :
    ∃ c : ℕ, ∀ (w : FlatUltrafilterModel L) (ω : indexed_polynomial_family_parameter_condition) (β : L ≃ₐ[ℚ] L) (S G iterated_ratio_closure η h l z : ℝ)
    (Y b q : ℕ) [NeZero b] [NeZero q] (j₁ j₂ : ℤ),
    w.UltrafilterScale ω S G → w.extension_set_of_finset ≤ iterated_ratio_closure → 100 ≤ iterated_ratio_closure → Real.log S ≤ iterated_ratio_closure → Real.log G ≤ iterated_ratio_closure → iterated_ratio_closure ^ c ≤ S ^ (1 / 4 : ℝ) →
    0 < η → η ≤ 1 / 5 → 1 / η ≤ iterated_ratio_closure → 0 < h → h ≤ η ^ 2 / 100 →
    j₁ < j₂ → (((j₂ - j₁ : ℤ) : ℝ)) ≤ √S → 0 < l → S ^ c ≤ l * Real.exp (j₁ * h) →
    (l * Real.exp (((j₂ : ℝ) + log_scale_index η h) * h)) ^ c ≤ Y → (l * Real.exp (((j₂ : ℝ) + log_scale_index η h) * h)) ^ 4 ≤ G →
    ω.BoundedFiltration ((l * Real.exp (((j₂ : ℝ) + log_scale_index η h) * h)) ^ c) (Real.exp iterated_ratio_closure) → w.parameter_size_condition ω Y (S ^ c)⁻¹ →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * iterated_ratio_closure →
    w.EncodingSizeBounds ω S 1 (fun _ : Unit => q) → b ≤ q → Real.log q ≤ z → z ≤ S ^ (1 / 4 : ℝ) →
    w.BaseChangeCompatibility ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => profile_sequence fun μ => (log_interval_term (fun x => (scaled_error iterated_ratio_closure (nonnegative_cutoff η) x : ℝ)) η h l j₁ j₂ μ).toNNReal) β (fun _ => q)
      (z * (∫ μ, log_interval_term (fun x => (scaled_error iterated_ratio_closure (nonnegative_cutoff η) x : ℝ)) η h l j₁ j₂ μ) + (l * Real.exp (((j₂ : ℝ) + log_scale_index η h) * h)) * (500 * z * h / η ^ 2 + iterated_ratio_closure ^ c))
      (iterated_ratio_closure ^ c * ((((j₂ - j₁ : ℤ) : ℝ)) / S + h / η * √((((j₂ - j₁ : ℤ) : ℝ)) * h + 1))) := by
  obtain ⟨c₁, hc₁⟩ := ArithmeticAverages_1.exists_galois_scale_exponent_1 L hP
  refine ⟨c₁ + 70, ?_⟩
  intro w ω β S G iterated_ratio_closure η h l z Y b q analytic_polynomial_condition_of_special_linear tan_101 j₁ j₂ hreg extension_size_le hL h_mem_1551 h_loc_18329 hLc hη complex_coordinates h_arg_3924 hh hh' hj hK h_loc_9606 h_loc_7240 hY hG hW hT hb
    hlb h_loc_15316 hbq hqz hz
  have he : LipschitzCutoff η (fun x => (scaled_error iterated_ratio_closure (nonnegative_cutoff η) x : ℝ)) := scaled_error_lipschitz_cutoff hη complex_coordinates (by linarith)
  have hS : 100 ≤ S := hreg.1.1
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 < S := by linarith
  have coefficient_norm_4 : 1 ≤ iterated_ratio_closure := by linarith
  have h_lt_325 : 0 < iterated_ratio_closure := by linarith
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have h_lt_1202 : 0 ≤ Real.log q := Real.log_nonneg tangent_size_one_of_height_axioms
  have h_loc_8439 : 0 ≤ z := h_lt_1202.trans hqz
  have h_ne_zero_861 : 0 < (l * Real.exp (((j₂ : ℝ) + log_scale_index η h) * h)) := mul_pos h_loc_9606 (Real.exp_pos _)
  have hK1 : (1 : ℝ) ≤ (((j₂ - j₁ : ℤ) : ℝ)) := by exact_mod_cast (by omega : (1 : ℤ) ≤ j₂ - j₁)
  have hcard : ((Finset.Ico j₁ j₂).card : ℝ) = (((j₂ - j₁ : ℤ) : ℝ)) := by
    have : ((Finset.Ico j₁ j₂).card : ℤ) = j₂ - j₁ := by
      rw [Int.card_Ico]; exact Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  have h_le_6474 : √S ≤ S := Real.sqrt_le_iff.mpr ⟨hS0.le, by nlinarith⟩
  have h_loc_20812 : (((j₂ - j₁ : ℤ) : ℝ)) ≤ S := hK.trans h_le_6474
  have integral_polynomial_data_1 : S ^ (1 / 4 : ℝ) ≤ S := by
    calc S ^ (1 / 4 : ℝ) ≤ S ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
      _ = S := Real.rpow_one S
  have h_loc_3728 : iterated_ratio_closure ≤ S := ((le_self_pow₀ coefficient_norm_4 (by omega : c₁ + 70 ≠ 0)).trans hLc).trans integral_polynomial_data_1
  have h_le_2071 : iterated_ratio_closure ^ c₁ ≤ S := ((pow_le_pow_right₀ coefficient_norm_4 (by omega : c₁ ≤ c₁ + 70)).trans hLc).trans integral_polynomial_data_1
  have h_le_5617 : Real.log q ≤ S := (FlatUltrafilterModel.EncodingSizeBounds.exists_derivation_over_algebraic_extension w h_loc_15316 ()).1
  have h_le_110 : ∀ P ∈ ω.S, Real.log P ≤ S := fun P hP =>
    ((Real.log_le_log (by exact_mod_cast P.2.pos) (hW P hP).2).trans (Real.log_exp iterated_ratio_closure).le).trans h_loc_3728
  have h_lt_1192 : S ^ (c₁ + 70) ≤ (l * Real.exp (((j₂ : ℝ) + log_scale_index η h) * h)) := h_loc_7240.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_right (by
      have : (j₁ : ℝ) ≤ j₂ := by exact_mod_cast hj.le
      linarith [(Nat.cast_nonneg (log_scale_index η h) : (0 : ℝ) ≤ log_scale_index η h)]) hh.le)) h_loc_9606.le)
  have harnack_imaginary_part : 1 ≤ (l * Real.exp (((j₂ : ℝ) + log_scale_index η h) * h)) := (one_le_pow₀ hS1).trans h_lt_1192
  have h_loc_23704 : S ^ 30 ≤ (l * Real.exp (((j₂ : ℝ) + log_scale_index η h) * h)) := (pow_le_pow_right₀ hS1 (by omega)).trans h_lt_1192
  have h_le_4476 : 2 * S ^ 2 ≤ (l * Real.exp (((j₂ : ℝ) + log_scale_index η h) * h)) := by
    have h3 : 2 * S ^ 2 ≤ S ^ 3 := by
      have : S ^ 3 = S * S ^ 2 := by ring
      rw [this]; nlinarith [sq_nonneg S]
    exact h3.trans ((pow_le_pow_right₀ hS1 (by omega)).trans h_lt_1192)
  have haG : (l * Real.exp (((j₂ : ℝ) + log_scale_index η h) * h)) ^ 2 ≤ G := (pow_le_pow_right₀ harnack_imaginary_part (by norm_num)).trans hG
  have hl : ∀ j ∈ Finset.Ico j₁ j₂, S ^ (c₁ + 70) ≤ l * Real.exp ((j : ℝ) * h) ∧
      l * Real.exp ((j : ℝ) * h) ≤ (l * Real.exp (((j₂ : ℝ) + log_scale_index η h) * h)) := by
    intro j hjm
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hjm
    have h_loc_21736 : (j₁ : ℝ) ≤ j := by exact_mod_cast h1
    have h2' : (j : ℝ) ≤ j₂ := by exact_mod_cast h2.le
    exact ⟨h_loc_7240.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_right h_loc_21736 hh.le)) h_loc_9606.le),
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
        (by linarith [(Nat.cast_nonneg (log_scale_index η h) : (0 : ℝ) ≤ log_scale_index η h)]) hh.le)) h_loc_9606.le⟩
  have h_mem_2392 := log_error_term_lower_bound he hη complex_coordinates hh hh'
  have h_le_4474 : 50 * h ≤ η := by nlinarith
  have h_le_1862 : 1 ≤ (log_error_term (fun x => (scaled_error iterated_ratio_closure (nonnegative_cutoff η) x : ℝ)) η h) := le_trans (by rw [le_div_iff₀ (by linarith)]; linarith) h_mem_2392
  have h_le_8255 : 0 < (log_error_term (fun x => (scaled_error iterated_ratio_closure (nonnegative_cutoff η) x : ℝ)) η h) := by linarith
  obtain ⟨c0, h_loc_10536⟩ : ∃ c0 : ℝ≥0, c0 = (1 / (log_error_term (fun x => (scaled_error iterated_ratio_closure (nonnegative_cutoff η) x : ℝ)) η h)).toNNReal := ⟨_, rfl⟩
  have hc0 : (c0 : ℝ) = 1 / (log_error_term (fun x => (scaled_error iterated_ratio_closure (nonnegative_cutoff η) x : ℝ)) η h) := by rw [h_loc_10536]; exact Real.coe_toNNReal _ (by positivity)
  have h_le_6055 : c0 ≤ 1 := by
    rw [← NNReal.coe_le_coe, hc0, NNReal.coe_one]; exact (div_le_one h_le_8255).2 h_le_1862
  have h_loc_14474 : (c0 : ℝ) ≤ 1 := by exact_mod_cast h_le_6055
  obtain ⟨γ, hγ⟩ : ∃ γ : ℤ → ℝ → ℝ≥0,
      γ = fun (j : ℤ) (μ : ℝ) => scaled_error iterated_ratio_closure (nonnegative_cutoff η) (μ / (l * Real.exp ((j : ℝ) * h))) := ⟨_, rfl⟩
  have h_le_3720 : ∀ j, Measurable (γ j) := fun j => by
    rw [hγ]; exact (measurable_scaled_error_cutoff η iterated_ratio_closure).comp (measurable_id.div_const _)
  have h_loc_14981 : ∀ j μ, γ j μ ≤ 1 := fun j μ => by
    rw [hγ, ← NNReal.coe_le_coe]
    have := he.error_le_half (μ / (l * Real.exp ((j : ℝ) * h)))
    show (scaled_error iterated_ratio_closure (nonnegative_cutoff η) (μ / (l * Real.exp ((j : ℝ) * h))) : ℝ) ≤ ((1 : ℝ≥0) : ℝ)
    rw [NNReal.coe_one]
    linarith
  have hI0 : 0 ≤ (∫ x, (scaled_error iterated_ratio_closure (nonnegative_cutoff η) x : ℝ)) := integral_nonneg fun x => he.nonneg x
  have hI1 : (∫ x, (scaled_error iterated_ratio_closure (nonnegative_cutoff η) x : ℝ)) ≤ 1 := integral_cutoff_le_one he hη complex_coordinates
  have h_loc_9611 : ∀ j ∈ Finset.Ico j₁ j₂, w.BaseChangeCompatibility ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => profile_sequence (γ j)) β
      (fun _ => q) (l * Real.exp ((j : ℝ) * h) * (∫ x, (scaled_error iterated_ratio_closure (nonnegative_cutoff η) x : ℝ)) * Real.log q + l * Real.exp ((j : ℝ) * h) * iterated_ratio_closure ^ c₁) (iterated_ratio_closure ^ c₁ / S) := by
    intro j hjm
    rw [hγ]
    exact hc₁ (c₁ + 70) (by omega) w ω β S G iterated_ratio_closure η _ (l * Real.exp (((j₂ : ℝ) + log_scale_index η h) * h)) Y b q hreg extension_size_le hL h_mem_1551 h_loc_18329 hLc hη complex_coordinates h_arg_3924 (hl j hjm).1
      (hl j hjm).2 hY hG hW hT hb hlb h_loc_15316 hbq (hqz.trans hz)
  have h_loc_23063 : ∀ j ∈ Finset.Ico j₁ j₂, 0 ≤ (l * Real.exp ((j : ℝ) * h) * (∫ x, (scaled_error iterated_ratio_closure (nonnegative_cutoff η) x : ℝ)) * Real.log q + l * Real.exp ((j : ℝ) * h) * iterated_ratio_closure ^ c₁) ∧ (l * Real.exp ((j : ℝ) * h) * (∫ x, (scaled_error iterated_ratio_closure (nonnegative_cutoff η) x : ℝ)) * Real.log q + l * Real.exp ((j : ℝ) * h) * iterated_ratio_closure ^ c₁) ≤ 2 * (l * Real.exp (((j₂ : ℝ) + log_scale_index η h) * h)) * S := by
    intro j hjm
    have hlo_200 : 0 ≤ l * Real.exp ((j : ℝ) * h) := mul_nonneg h_loc_9606.le (Real.exp_pos _).le
    have hla := (hl j hjm).2
    refine ⟨add_nonneg (mul_nonneg (mul_nonneg hlo_200 hI0) h_lt_1202) (mul_nonneg hlo_200 (pow_nonneg h_lt_325.le _)), ?_⟩
    have e1 : l * Real.exp ((j : ℝ) * h) * (∫ x, (scaled_error iterated_ratio_closure (nonnegative_cutoff η) x : ℝ)) ≤ (l * Real.exp (((j₂ : ℝ) + log_scale_index η h) * h)) * 1 := mul_le_mul hla hI1 hI0 (by linarith)
    have e2 := mul_le_mul e1 h_le_5617 h_lt_1202 (by linarith)
    have spe_100 := mul_le_mul hla h_le_2071 (pow_nonneg h_lt_325.le _) (by linarith)
    linarith
  intro X hX
  have hA : ∀ j ∈ Finset.Ico j₁ j₂, w.prime_weight_estimate_1 ω S 1 (c0 • fun (_ : Nat.Primes) (_ : Unit) => profile_sequence (γ j))
      (fun α o => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (X α o)) ((c0 : ℝ) * (l * Real.exp ((j : ℝ) * h) * (∫ x, (scaled_error iterated_ratio_closure (nonnegative_cutoff η) x : ℝ)) * Real.log q + l * Real.exp ((j : ℝ) * h) * iterated_ratio_closure ^ c₁)) ((c0 : ℝ) * (iterated_ratio_closure ^ c₁ / S)) := fun j hjm =>
    (h_loc_9611 j hjm X hX).residue_estimate_smul_of_le_one hS0.le hreg.2.1 (fun P _ _ => profile_sequence_bound_1 (h_le_3720 j) (h_loc_14981 j)) h_le_6055
  have h_loc_3113 : ∀ j ∈ Finset.Ico j₁ j₂, w.SublatticeShiftAndTailConditions ω S 1 (c0 • fun (_ : Nat.Primes) (_ : Unit) => profile_sequence (γ j))
      (fun α o => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (X α o)) := by
    intro j _
    have : (c0 • fun (_ : Nat.Primes) (_ : Unit) => profile_sequence (γ j)) =
        fun (_ : Nat.Primes) (_ : Unit) => profile_sequence fun μ => c0 * γ j μ := by
      simpa using prime_family_sum_profile {j} c0 γ
    rw [this]
    exact uniformization_of_encoding_bounds w hS1 hreg.2.1 (profile_bound_of_measurable_bounded ω hS1 ((h_le_3720 j).const_mul c0)
      (fun μ => mul_le_one' h_le_6055 (h_loc_14981 j μ)) (by simpa using hS1) h_le_110) h_loc_15316 hX
  have hgm : Measurable fun μ => ∑ j ∈ Finset.Ico j₁ j₂, c0 * γ j μ :=
    Finset.measurable_sum _ fun j _ => (h_le_3720 j).const_mul c0
  have h_le_472 : ∀ μ, ∑ j ∈ Finset.Ico j₁ j₂, c0 * γ j μ ≤ ((Finset.Ico j₁ j₂).card : ℝ≥0) := fun μ => by
    simpa using Finset.sum_le_card_nsmul (Finset.Ico j₁ j₂) (fun j => c0 * γ j μ) 1
      (fun j _ => mul_le_one' h_le_6055 (h_loc_14981 j μ))
  have h_le_396 : (((Finset.Ico j₁ j₂).card : ℝ≥0) : ℝ) ≤ S := by
    rw [NNReal.coe_natCast, hcard]; exact h_loc_20812
  have h_loc_24504 := profile_bound_of_measurable_bounded ω hS1 hgm h_le_472 h_le_396 h_le_110
  have h_mem_2157 : w.SublatticeShiftAndTailConditions ω S 1 (∑ j ∈ Finset.Ico j₁ j₂, c0 • fun (_ : Nat.Primes) (_ : Unit) => profile_sequence (γ j))
      (fun α o => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (X α o)) := by
    rw [prime_family_sum_profile]
    exact uniformization_of_encoding_bounds w hS1 hreg.2.1 h_loc_24504 h_loc_15316 hX
  have h_le_1151 : 2 * S ≤ 2 * S ^ 2 := by
    have := mul_le_mul_of_nonneg_left hS1 hS0.le
    rw [mul_one] at this
    rw [sq]
    linarith
  have h_le_950 : 2 * S ≤ (l * Real.exp (((j₂ : ℝ) + log_scale_index η h) * h)) := h_le_1151.trans h_le_4476
  have h_loc_17527 : 2 * (l * Real.exp (((j₂ : ℝ) + log_scale_index η h) * h)) * S ≤ (l * Real.exp (((j₂ : ℝ) + log_scale_index η h) * h)) ^ 2 := by
    calc 2 * (l * Real.exp (((j₂ : ℝ) + log_scale_index η h) * h)) * S = (l * Real.exp (((j₂ : ℝ) + log_scale_index η h) * h)) * (2 * S) := by ring
      _ ≤ (l * Real.exp (((j₂ : ℝ) + log_scale_index η h) * h)) * (l * Real.exp (((j₂ : ℝ) + log_scale_index η h) * h)) := mul_le_mul_of_nonneg_left h_le_950 h_ne_zero_861.le
      _ = (l * Real.exp (((j₂ : ℝ) + log_scale_index η h) * h)) ^ 2 := by ring
  have h_lt_646 : ∀ j ∈ Finset.Ico j₁ j₂, (c0 : ℝ) * (l * Real.exp ((j : ℝ) * h) * (∫ x, (scaled_error iterated_ratio_closure (nonnegative_cutoff η) x : ℝ)) * Real.log q + l * Real.exp ((j : ℝ) * h) * iterated_ratio_closure ^ c₁) ≤ G := fun j hjm =>
    ((mul_le_of_le_one_left (h_loc_23063 j hjm).1 h_loc_14474).trans (h_loc_23063 j hjm).2).trans (h_loc_17527.trans haG)
  have h_mem_546 : ∑ j ∈ Finset.Ico j₁ j₂, (c0 : ℝ) * (l * Real.exp ((j : ℝ) * h) * (∫ x, (scaled_error iterated_ratio_closure (nonnegative_cutoff η) x : ℝ)) * Real.log q + l * Real.exp ((j : ℝ) * h) * iterated_ratio_closure ^ c₁) ≤ G := by
    calc ∑ j ∈ Finset.Ico j₁ j₂, (c0 : ℝ) * (l * Real.exp ((j : ℝ) * h) * (∫ x, (scaled_error iterated_ratio_closure (nonnegative_cutoff η) x : ℝ)) * Real.log q + l * Real.exp ((j : ℝ) * h) * iterated_ratio_closure ^ c₁) ≤ ∑ j ∈ Finset.Ico j₁ j₂, 2 * (l * Real.exp (((j₂ : ℝ) + log_scale_index η h) * h)) * S :=
          Finset.sum_le_sum fun j hjm => (mul_le_of_le_one_left (h_loc_23063 j hjm).1 h_loc_14474).trans (h_loc_23063 j hjm).2
      _ = ((Finset.Ico j₁ j₂).card : ℝ) * (2 * (l * Real.exp (((j₂ : ℝ) + log_scale_index η h) * h)) * S) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ S * (2 * (l * Real.exp (((j₂ : ℝ) + log_scale_index η h) * h)) * S) := mul_le_mul_of_nonneg_right (hcard ▸ h_loc_20812)
          (mul_nonneg (mul_nonneg (by norm_num) h_ne_zero_861.le) hS0.le)
      _ = (l * Real.exp (((j₂ : ℝ) + log_scale_index η h) * h)) * (2 * S ^ 2) := by ring
      _ ≤ (l * Real.exp (((j₂ : ℝ) + log_scale_index η h) * h)) * (l * Real.exp (((j₂ : ℝ) + log_scale_index η h) * h)) := mul_le_mul_of_nonneg_left h_le_4476 h_ne_zero_861.le
      _ ≤ G := by rw [← sq]; exact haG
  have number_field_polynomial_4 : ∀ j ∈ Finset.Ico j₁ j₂, (c0 : ℝ) * (iterated_ratio_closure ^ c₁ / S) ≤ 1 := fun j _ =>
    (mul_le_of_le_one_left (div_nonneg (pow_nonneg h_lt_325.le _) hS0.le) h_loc_14474).trans ((div_le_one hS0).2 h_le_2071)
  have hsum := com_125.Field.Quantitative_1.FlatUltrafilterModel.prime_weight_estimate_1.pol_100 hreg (Finset.Ico j₁ j₂) (hcard ▸ h_loc_20812) h_loc_3113 h_mem_2157 h_lt_646 h_mem_546 number_field_polynomial_4 hA
  rw [prime_family_sum_profile] at hsum
  have com_102 : ∀ μ, ((∑ j ∈ Finset.Ico j₁ j₂, c0 * γ j μ : ℝ≥0) : ℝ) =
      ∑ j ∈ Finset.Ico j₁ j₂, (fun x => (scaled_error iterated_ratio_closure (nonnegative_cutoff η) x : ℝ)) (μ / (l * Real.exp ((j : ℝ) * h))) / (log_error_term (fun x => (scaled_error iterated_ratio_closure (nonnegative_cutoff η) x : ℝ)) η h) := by
    intro μ
    rw [NNReal.coe_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [NNReal.coe_mul, hc0, hγ]
    ring
  have h_loc_10227 : ∀ μ, ((log_interval_term (fun x => (scaled_error iterated_ratio_closure (nonnegative_cutoff η) x : ℝ)) η h l j₁ j₂ μ).toNNReal : ℝ) = log_interval_term (fun x => (scaled_error iterated_ratio_closure (nonnegative_cutoff η) x : ℝ)) η h l j₁ j₂ μ :=
    fun μ => Real.coe_toNNReal _ (log_interval_term_nonneg he hη complex_coordinates hh hh' j₁ j₂ μ)
  have h_le_4577 : 0 ≤ (((j₂ - j₁ : ℤ) : ℝ)) * h + 1 := add_nonneg (mul_nonneg (by linarith) hh.le) zero_le_one
  have h_loc_13417 : η ^ 2 ≤ 1 / 25 := by
    have := mul_le_mul complex_coordinates complex_coordinates hη.le (by norm_num)
    rw [sq]; linarith
  have h_le_1549 : (log_scale_index η h : ℝ) * h ≤ η + h := by
    have h1 : (log_scale_index η h : ℝ) < η / h + 1 := Nat.ceil_lt_add_one (div_nonneg hη.le hh.le)
    have h2 : (η / h + 1) * h = η + h := by field_simp
    have h3 := mul_lt_mul_of_pos_right h1 hh
    rw [h2] at h3
    exact h3.le
  have h_loc_6372 : Real.log ((l * Real.exp (((j₂ : ℝ) + log_scale_index η h) * h)) / (l * Real.exp (((j₁ : ℝ) - log_scale_index η h) * h))) ≤ (((j₂ - j₁ : ℤ) : ℝ)) * h + 1 := by
    rw [mul_div_mul_left _ _ h_loc_9606.ne', ← Real.exp_sub, Real.log_exp]
    push_cast
    linarith
  have hAB : (l * Real.exp (((j₁ : ℝ) - log_scale_index η h) * h)) ≤ (l * Real.exp (((j₂ : ℝ) + log_scale_index η h) * h)) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by
      have : (j₁ : ℝ) ≤ j₂ := by exact_mod_cast hj.le
      linarith [(Nat.cast_nonneg (log_scale_index η h) : (0 : ℝ) ≤ log_scale_index η h)]) hh.le)) h_loc_9606.le
  have hδ : 0 ≤ 550 * h / η := div_nonneg (by linarith) hη.le
  have hr : 0 ≤ (550 * h / η * √((((j₂ - j₁ : ℤ) : ℝ)) * h + 1)) := mul_nonneg hδ (Real.sqrt_nonneg _)
  have h_loc_15225 := profile_bound_of_measurable_bounded ω hS1 (measurable_log_interval_term_1 (fun x => (scaled_error iterated_ratio_closure (nonnegative_cutoff η) x : ℝ)) η h l j₁ j₂).real_toNNReal (B := 1)
    (fun μ => Real.toNNReal_le_one.2 (log_interval_term_le_one he hη complex_coordinates hh hh' j₁ j₂ μ)) (by simpa using hS1) h_le_110
  have h_loc_15107 := hsum.subspace_comparison_sum_bound h_loc_24504 h_loc_15225 hr (by
    intro P _
    simp only [Finset.univ_unique, Finset.sum_singleton, Cone.subspace_comparison, Finset.range_one, profile_sequence, ↓reduceIte]
    calc _ ≤ (550 * h / η) ^ 2 * Real.log ((l * Real.exp (((j₂ : ℝ) + log_scale_index η h) * h)) / (l * Real.exp (((j₁ : ℝ) - log_scale_index η h) * h))) :=
          ArithmeticAverages_1.prime_cone_summability (mul_pos h_loc_9606 (Real.exp_pos _)) hAB hδ (fun μ => by
            rw [com_102, h_loc_10227]
            exact ArithmeticAverages_1.abs_log_window_sum_le he hη complex_coordinates hh hh' h_loc_9606 j₁ j₂ μ) (fun μ eva_108 => by
            refine ArithmeticAverages_1.log_window_sum_identity he hη complex_coordinates hh hh' h_loc_9606 j₁ j₂ μ fun heq => eva_108 ?_
            apply NNReal.coe_injective
            rw [com_102, h_loc_10227]
            exact heq)
      _ ≤ (550 * h / η) ^ 2 * ((((j₂ - j₁ : ℤ) : ℝ)) * h + 1) := mul_le_mul_of_nonneg_left h_loc_6372 (sq_nonneg _)
      _ = (550 * h / η * √((((j₂ - j₁ : ℤ) : ℝ)) * h + 1)) ^ 2 := by rw [mul_pow, Real.sq_sqrt h_le_4577])
  have hsplit : ∑ j ∈ Finset.Ico j₁ j₂, (c0 : ℝ) * (l * Real.exp ((j : ℝ) * h) * (∫ x, (scaled_error iterated_ratio_closure (nonnegative_cutoff η) x : ℝ)) * Real.log q + l * Real.exp ((j : ℝ) * h) * iterated_ratio_closure ^ c₁) =
      Real.log q * ∑ j ∈ Finset.Ico j₁ j₂, l * Real.exp ((j : ℝ) * h) * (∫ x, (scaled_error iterated_ratio_closure (nonnegative_cutoff η) x : ℝ)) / (log_error_term (fun x => (scaled_error iterated_ratio_closure (nonnegative_cutoff η) x : ℝ)) η h) +
        iterated_ratio_closure ^ c₁ * ∑ j ∈ Finset.Ico j₁ j₂, l * Real.exp ((j : ℝ) * h) / (log_error_term (fun x => (scaled_error iterated_ratio_closure (nonnegative_cutoff η) x : ℝ)) η h) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hc0]
    ring
  have h1 : ∑ j ∈ Finset.Ico j₁ j₂, l * Real.exp ((j : ℝ) * h) * (∫ x, (scaled_error iterated_ratio_closure (nonnegative_cutoff η) x : ℝ)) / (log_error_term (fun x => (scaled_error iterated_ratio_closure (nonnegative_cutoff η) x : ℝ)) η h) ≤
      (∫ μ, log_interval_term (fun x => (scaled_error iterated_ratio_closure (nonnegative_cutoff η) x : ℝ)) η h l j₁ j₂ μ) + 500 * (l * Real.exp (((j₂ : ℝ) + log_scale_index η h) * h)) * h / η ^ 2 := scaled_sum_le_log_interval_integral he hη complex_coordinates hh hh' h_loc_9606 j₁ j₂
  have h2 : ∑ j ∈ Finset.Ico j₁ j₂, l * Real.exp ((j : ℝ) * h) / (log_error_term (fun x => (scaled_error iterated_ratio_closure (nonnegative_cutoff η) x : ℝ)) η h) ≤ 100 * (l * Real.exp (((j₂ : ℝ) + log_scale_index η h) * h)) / η :=
    sum_exp_div_log_error_le he hη complex_coordinates hh hh' h_loc_9606 j₁ j₂
  have hX1 : 0 ≤ ∑ j ∈ Finset.Ico j₁ j₂, l * Real.exp ((j : ℝ) * h) * (∫ x, (scaled_error iterated_ratio_closure (nonnegative_cutoff η) x : ℝ)) / (log_error_term (fun x => (scaled_error iterated_ratio_closure (nonnegative_cutoff η) x : ℝ)) η h) :=
    Finset.sum_nonneg fun j _ => div_nonneg (mul_nonneg (mul_nonneg h_loc_9606.le (Real.exp_pos _).le) hI0) h_le_8255.le
  refine h_loc_15107.mono ?_ ?_
  · rw [hsplit]
    exact log_product_parameter_estimate c₁ hL h_ne_zero_861 hqz h_loc_8439 hX1 h1 h2 h_arg_3924 h_loc_23704
  · rw [Finset.sum_const, nsmul_eq_mul, hcard]
    exact absorb_scale_error c₁ hL hS0 hK1 h_loc_14474 hh.le hη (Real.sqrt_nonneg _)

end com_125.Field.Quantitative_1
