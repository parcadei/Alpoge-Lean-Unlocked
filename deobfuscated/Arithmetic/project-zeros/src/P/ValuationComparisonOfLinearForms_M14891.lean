module

public import P.PadicPointProximityMono_M79457
public import P.HasDerivAtChartAffineLine_M60564
public import P.ModularScaleInduction_M74885
public import P.RefinedApproximationWeightLeOne_M07457

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.DiscreteScaleMeasures
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 ExtendedRiemannHypothesis_1.DiscreteScaleBounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem valuation_comparison_of_linear_forms (w₀ : FlatUltrafilterModel L) {ϖ : 𝓞 L} (hgen : IntermediateField.adjoin ℚ {((ϖ : 𝓞 L) : L)} = ⊤)
    (hconj : ∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → τ • ϖ ≠ τ' • ϖ)
    (ind_103 : ∀ (τ : L ≃ₐ[ℚ] L) (v : ℤ), 1 ≤ v → v ≤ 3 → τ • ϖ ≠ (v : 𝓞 L))
    (w : FlatUltrafilterModel L) (hw : w.toMaskedCoefficientBounds = w₀.toMaskedCoefficientBounds) {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : w.UltrafilterScale ω S G)
    {n N k M r : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ) {c₀ : ℝ≥0} (hc₀ : 0 < c₀) (h_arg_5299 : c₀ ≤ 1)
    (hP : ∀ P ∈ ω.S, max (Classical.choose (has_100 w₀ hgen hconj ind_103)) (Classical.choose (modular_scale_induction w₀ hgen hconj))
      ≤ (P : ℝ) ∧ r < (P : ℕ))
    (hcard : (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S)
    {β₀ : ℝ} (h_mem_156 : NumberFieldApproximationData ω n k f β₀ h η) (hS : S ^ 12 ≤ h) (hG : h / c₀ ≤ G)
    {q₁ m : ℕ} [NeZero q₁] [NeZero m] (hm : Classical.choose (modular_scale_induction w₀ hgen hconj) ^ r * S ^ 30 ≤ m)
    (h_arg_3319 : (4 : ℝ) ^ r * S ^ 30 ≤ m) (h_loc_15676 : ContainsSpecialLinear_1 ω S n q₁)
    (h_loc_15316 : (Fintype.card w.D : ℝ) * Real.log (q₁ * m * m) ≤ S)
    {B₁ e₁ ν : ℝ} (hB₁ : 0 ≤ B₁) (he₁ : 0 ≤ e₁) (hν : 0 ≤ ν) (he : e₁ + 3 / S ≤ 1)
    (h_lt_646 : B₁ + S ^ 31 + Classical.choose (has_100 w₀ hgen hconj ind_103) *
        (h / c₀ * (ν + 3 * (e₁ + 1 / S) + 2) ^ 2 + S ^ 5 * Real.log (2 * h * S ^ 5 / c₀)) + S ^ 40 ≤ G)
    (h_loc_16993 : ∀ P ∈ ω.S, ∀ (s : ZMod ((P : ℕ) ^ n))
      (E : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n)),
      siegel_uniformization_1 (fun o i => E i o) → isi_100 (galois_residue_profile w P n (fun β i => c₀ • local_section_transform_1 (n := k) f h η r β i) (fun _ => s) E) ≤ ν)
    (hQ : w.exists_derivation_over_algebraic_extension.BaseChangeCompatibility ω S n (fun _ (ν : (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D) =>
      c₀ • local_section_transform_1 (n := k) f h η r ν.1 ν.2.1) (fun _ => q₁ * m * m) B₁ e₁)
    (τ : L ≃ₐ[ℚ] L) :
    prime_weight_family_condition w ω S n (fun _ (ν : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) =>
        c₀ • indexed_sign_order (n := k) f h η r h ν.1.1 (if ν.2 = τ then ν.1.2 else Fin.rev ν.1.2))
      (fun _ => q₁)
      (B₁ + S ^ 31 + Classical.choose (has_100 w₀ hgen hconj ind_103) *
        (h / c₀ * (ν + 3 * (e₁ + 1 / S) + 2) ^ 2 + S ^ 5 * Real.log (2 * h * S ^ 5 / c₀)) + S ^ 40)
      (e₁ + 3 / S) := by
  classical
  have h_loc_2220 : 100 ≤ S := hreg.1.1
  have hS1 : 1 ≤ S := by linarith
  have h_lt_1189 : 0 < S := by linarith
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have tan_101 : 0 < q₁ := Nat.pos_of_ne_zero (NeZero.ne q₁)
  haveI : NeZero (q₁ * m) := ⟨Nat.mul_ne_zero (NeZero.ne q₁) (NeZero.ne m)⟩
  haveI : NeZero (q₁ * m * m) := ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne m)⟩
  have hD1 : (1 : ℝ) ≤ Fintype.card w.D := by
    have hc : Fintype.card w.D = Module.finrank ℚ L := by
      rw [← Module.finrank_eq_card_basis w.ω, NumberField.RingOfIntegers.rank]
    have h1 : 1 ≤ Fintype.card w.D := by
      rw [hc]
      exact Module.finrank_pos
    exact_mod_cast h1
  have level_ne_one : q₁ ≤ q₁ * m := Nat.le_mul_of_pos_right q₁ hm0
  have exc_100 : q₁ * m ≤ q₁ * m * m := Nat.le_mul_of_pos_right _ hm0
  have h4 : 4 * S ^ 20 ≤ S ^ 80 := by
    have h_le_2297 : (4 : ℝ) ≤ S ^ 60 := le_trans (by linarith) (le_self_pow₀ hS1 (by norm_num))
    calc 4 * S ^ 20 ≤ S ^ 60 * S ^ 20 := by gcongr
      _ = S ^ 80 := by ring
  have h_loc_18582 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ), q₁ ≤ q → q ≤ q₁ * m * m →
      w.EncodingSizeBounds ω S n (fun _ : σ => q) := by
    intro σ _ _ q hlo hhi α
    refine ⟨?_, fun P hP' => ?_⟩
    · have h_mem_1226 : (0 : ℝ) < q := by exact_mod_cast lt_of_lt_of_le tan_101 hlo
      have hle : Real.log q ≤ Real.log  ((q₁ : ℝ) * m * m) := Real.log_le_log h_mem_1226 (by exact_mod_cast hhi)
      exact le_trans (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)) h_loc_15316
    · have h_mem_1963 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ n := by positivity
      calc 4 * ((P : ℕ) : ℝ) ^ n * S ^ 20 = ((P : ℕ)    : ℝ) ^ n * (4 * S ^ 20) := by ring
        _ ≤ ((P : ℕ) : ℝ) ^ n * S ^ 80 := mul_le_mul_of_nonneg_left h4 h_mem_1963
        _ ≤ q₁ := h_loc_15676 P hP'
        _ ≤ q := by exact_mod_cast hlo
  have h_loc_14407 : ContainsSpecialLinear_1 ω S n (q₁ * m) := fun P hP' => le_trans (h_loc_15676 P hP') (by exact_mod_cast level_ne_one)
  have h_le_6114 : ∀ P ∈ ω.S, (n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ S := by
    intro P hP'
    have h_lt_117 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
    have h80 : (1 : ℝ) ≤ S ^ 80 := one_le_pow₀ hS1
    have h_mem_1963 : ((P : ℕ) : ℝ) ^ n ≤ (q₁ : ℝ) * m * m := by
      have hb := h_loc_15676 P hP'
      have hq : (q₁ : ℝ) ≤ (q₁ : ℝ) * m * m := by exact_mod_cast le_trans level_ne_one exc_100
      have h_ne_zero_1186 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ n := by positivity
      nlinarith
    have exh_100 : (n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ Real.log ((q₁ : ℝ) * m * m) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) h_mem_1963
    have hle_124 : 0 ≤ Real.log ((q₁ : ℝ) * m * m) := by
      have := Real.log_natCast_nonneg (q₁ * m * m)
      push_cast at this
      exact this
    exact le_trans exh_100 (le_trans (le_mul_of_one_le_left hle_124 hD1) h_loc_15316)
  have h_loc_13194 : ∀ P ∈ ω.S, r < (P : ℕ) := fun P hP' => (hP P hP').2
  have h_loc_4143 : (0 : ℝ) < c₀ := by exact_mod_cast hc₀
  have h_loc_14919 : (c₀ : ℝ) ≤ 1 := by exact_mod_cast h_arg_5299
  have h_le_3732 : 1 ≤ h := h_mem_156.2.2.2.2.2.2.1
  have h_loc_4856 := Classical.choose_spec (has_100 w₀ hgen hconj ind_103)
  have h_le_1259 := Classical.choose_spec (modular_scale_induction w₀ hgen hconj)
  have hX : 0 ≤ Classical.choose (has_100 w₀ hgen hconj ind_103) *
      (h / c₀ * (ν + 3 * (e₁ + 1 / S) + 2) ^ 2 + S ^ 5 * Real.log (2 * h * S ^ 5 / c₀)) := by
    have polynomial_field_data : 1 ≤ S ^ 5 := one_le_pow₀ hS1
    have h_loc_9650 : 1 ≤ 2 * h * S ^ 5 / c₀ := by
      rw [le_div_iff₀ h_loc_4143]
      nlinarith
    have hlg : 0 ≤ Real.log (2 * h * S ^ 5 / c₀) := Real.log_nonneg h_loc_9650
    have h_loc_6867 : 0 ≤ h / c₀ := div_nonneg (by linarith) h_loc_4143.le
    exact mul_nonneg h_loc_4856.1.le (add_nonneg (mul_nonneg h_loc_6867 (sq_nonneg _)) (mul_nonneg (by positivity) hlg))
  have h_le_2247 : 0 ≤ S ^ 40 := by positivity
  have h_le_3931 : 0 ≤ S ^ 31 := by positivity
  have h_le_6566 : B₁ ≤ G := by linarith
  have h_le_1164 : B₁ + S ^ 31 ≤ G := by linarith
  have h_loc_2861 : 0 < S⁻¹ := inv_pos.mpr h_lt_1189
  have h_loc_456 : S⁻¹ ≤ 1 / 100 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h_loc_2220
  have h_le_5725 : (0 : ℝ) ≤ S⁻¹ ^ 10 := by positivity
  have hδ1 : S⁻¹ ^ 11 ≤ S⁻¹ ^ 10 := pow_le_pow_of_le_one h_loc_2861.le (by linarith) (by norm_num)
  have hδ2 : 3 * S⁻¹ ^ 11 + S⁻¹ ^ 11 ≤ S⁻¹ ^ 10 := by
    have : 3 * S⁻¹ ^ 11 + S⁻¹ ^ 11 = (4 * S⁻¹) * S⁻¹ ^ 10 := by ring
    rw [this]
    exact mul_le_of_le_one_left h_le_5725 (by linarith)
  have h_loc_13756 : 3 * S ^ 5 + 20 ≤ S ^ 6 := by
    have polynomial_field_data : 1 ≤ S ^ 5 := one_le_pow₀ hS1
    have : S ^ 6 = S * S ^ 5 := by ring
    rw [this]
    nlinarith
  have hiS : 0 ≤ 1 / S := by positivity
  have h_loc_20295 : 3 / S = 3 * (1 / S) := by ring
  have h_loc_10203 : com_125.EncodingSizeBounds ω S n (fun _ : (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D => q₁ * m * m) := by
    intro α
    obtain ⟨h1, h2⟩ := (h_loc_18582 (σ := (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D) (q₁ * m * m)
      (le_trans level_ne_one exc_100) le_rfl) α
    exact ⟨le_trans (le_mul_of_one_le_left (Real.log_natCast_nonneg _) hD1) h1, h2⟩
  have h_loc_11649 := h_loc_4856.2 w hw hreg (fun P hP' => le_trans (le_max_left _ _) (hP P hP').1) f h η hc₀ h_arg_5299 hcard h_loc_13194
    h_mem_156 hS hG (q₂ := q₁ * m) h_loc_14407 (h_loc_18582 (q₁ * m) level_ne_one exc_100) (one_le_pow₀ hS1) le_rfl h_le_1164 (by linarith)
    (by linarith) (by positivity) hδ1 hν h_loc_16993
    (fun v hv1 h_le_6051 => enter hreg f h η hc₀ h_arg_5299 hcard h_loc_13194 (q₂ := q₁ * m) (q₃ := q₁ * m * m) (m := m) rfl h_loc_14407 h_arg_3319
      (h_loc_18582 (q₁ * m) level_ne_one exc_100) h_loc_10203
      (DiscreteFieldMeasure.galois_coordinate_card_estimate w f h η h_arg_5299 hcard h_mem_156 h_le_6114) h_le_6566 (by linarith) hQ v ⟨hv1, h_le_6051⟩) τ
  have h_loc_14432 := h_le_1259.2 w hw hreg (fun P hP' => le_trans (le_max_right _ _) (hP P hP').1) f h η hc₀ h_arg_5299 hcard h_loc_13194
    h_mem_156 (q₁ := q₁) (q₂ := q₁ * m) (m := m) rfl hm h_loc_15676 (h_loc_18582 q₁ le_rfl (le_trans level_ne_one exc_100))
    (h_loc_18582 (q₁ * m) level_ne_one exc_100) (DiscreteFieldMeasure.prime_measure_coordinate_estimate w.exists_int_of_linear_tests f h η h_arg_5299 hcard h_mem_156 h_le_6114) h_loc_13756 h_lt_646 (by positivity)
    (by linarith) hδ2 τ h_loc_11649
  have h_loc_4200 : e₁ + 1 / S + 1 / S + 1 / S = e₁ + 3 / S := by ring
  rw [← h_loc_4200]
  exact h_loc_14432

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.DiscreteScaleMeasures
