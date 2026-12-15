module
public import P.ExistsMaximalIdealOfValuation_M25131
public import P.ExistsThresholdForLogBound_M24021
public import P.ExistsFiniteCongruenceRepresentatives_M49982
public import P.EmbeddingComparisonOfLocalBounds_M73990
public import P.ScaleRadiusPreserved_M04972
public import P.ExistsSupportedHeightApproximation_M68618
import P.FiltrationLevelConditionBoundedFiltrat_M52114
import P.MatrixFamilyPairingComm_M10674
import P.IndependentSumMatrixEstimate_M99878

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace com_125.Field.GaloisAction_3
open Ari_102 MetricCone Had_100

namespace GaloisOrbit_3
open Ari_102.PrimeLocalAnalysis
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem pairing_singleton_eq_integral (h : Ext L) : paired_integrals_eq_diagonal (h.W.M.Sub Unit) = 1 := by
  rw [Fin_101.weight_integral_eq_double_sum]; exact h.W.mass

theorem scale_radius_preserved (h : Ext L) (g : configuration_permutation_subgroup prime_measure_index) {y : h.W.M.F} {δ R : ℝ} (hy : scale_radius_condition_1 y δ R) :
    scale_radius_condition_1 (h.W.aeval_preserves_congruence g y) δ R := by
  obtain ⟨h1, h2, h3⟩ := hy
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [NormalizedMeasureAction.action_step, NormalizedMeasureAction.action_step, h1 a]
  · rw [NormalizedMeasureAction.action_step, h2, map_top]
  · rw [NormalizedMeasureAction.action_step, h3 a ha, map_bot]

theorem action_truncate (h : Ext L) (g : configuration_permutation_subgroup prime_measure_index) (A : ℝ≥0) (y : h.W.M.F) :
    h.W.aeval_preserves_congruence g (y.prime_weight_bound_of_uniform_estimate A) = (h.W.aeval_preserves_congruence g y).prime_weight_bound_of_uniform_estimate A := by
  refine Mri_100.ext (funext fun a => ?_)
  rw [NormalizedMeasureAction.action_step, Mri_100.truncated_filtration_step, Mri_100.truncated_filtration_step, NormalizedMeasureAction.action_step]
  split_ifs
  · exact map_top _
  · rfl
  · exact map_bot _

theorem supported_on_variables_weight_bound {h : Ext L} {K : Finset prime_measure_index} {y : h.W.M.F} (hy : supported_on_variables K y) (A : ℝ≥0) :
    supported_on_variables K (y.prime_weight_bound_of_uniform_estimate A) := by
  intro g I' hg hd
  have e := hy g I' hg hd
  rw [NormalizedMeasureAction.smul_eq_left_mul_matrix] at e ⊢
  rw [action_truncate, e]

theorem supported_on_union {h : Ext L} {K K' : Finset prime_measure_index} {x x' : h.W.M.F} (hx : supported_on_variables K x)
    (hx' : supported_on_variables K' x') : supported_on_variables (K ∪ K') (x ⊞₂ x') := by
  intro g I' hg hd
  have e := hx g I' hg (hd.mono_left Finset.subset_union_left)
  have e' := hx' g I' hg (hd.mono_left Finset.subset_union_right)
  rw [NormalizedMeasureAction.smul_eq_left_mul_matrix] at e e' ⊢
  rw [NormalizedMeasureAction.action_map_add, e, e']

theorem le_mul_int_iff_ceil_le {δ : ℝ} (hδ : 0 < δ) (m : ℤ) (a : ℝ) : a ≤ δ * m ↔ δ * ⌈a / δ⌉ ≤ δ * m := by
  rw [mul_le_mul_iff_of_pos_left hδ, Int.cast_le, Int.ceil_le, div_le_iff₀ hδ, mul_comm]

theorem scale_radius_truncate {L' : Type} [CompleteValuedLattice L'] {w : Mri_100 L'} {δ R R' : ℝ} (hδ : 0 < δ) (hw : scale_radius_condition_1 w δ R') (n : ℤ) (A : ℝ≥0)
    (hA : (A : ℝ) = δ * n) (h_le_1577 : (A : ℝ) ≤ R) : scale_radius_condition_1 (w.prime_weight_bound_of_uniform_estimate A) δ R := by
  obtain ⟨h1, -, -⟩ := hw
  have e1 : ∀ a, a ≤ -(A : ℝ) ↔ δ * ⌈a / δ⌉ ≤ -(A : ℝ) := fun a => by
    have e := le_mul_int_iff_ceil_le hδ (-n) a
    rw [hA]
    push_cast at e
    simpa only [mul_neg] using e
  have e2 : ∀ a, a ≤ (A : ℝ) ↔ δ * ⌈a / δ⌉ ≤ (A : ℝ) := fun a => by
    rw [hA]
    exact le_mul_int_iff_ceil_le hδ n a
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [Mri_100.truncated_filtration_step, Mri_100.truncated_filtration_step]
    by_cases harnack_imaginary_part : a ≤ -(A : ℝ)
    · rw [if_pos harnack_imaginary_part, if_pos ((e1 a).1 harnack_imaginary_part)]
    · rw [if_neg harnack_imaginary_part, if_neg (mt (e1 a).2 harnack_imaginary_part)]
      by_cases polynomial_differentiation : a ≤ (A : ℝ)
      · rw [if_pos polynomial_differentiation, if_pos ((e2 a).1 polynomial_differentiation)]
        exact h1 a
      · rw [if_neg polynomial_differentiation, if_neg (mt (e2 a).2 polynomial_differentiation)]
  · rw [Mri_100.truncated_filtration_step, if_pos (by linarith)]
  · have h_ne_zero_861 : (0 : ℝ) ≤ A := A.2
    rw [Mri_100.truncated_filtration_step, if_neg (by linarith), if_neg (by linarith)]

theorem truncate_eq_self {L' : Type} [CompleteValuedLattice L'] {y : Mri_100 L'} {δ R : ℝ} (hδ : 0 < δ) (hy : scale_radius_condition_1 y δ R) (A : ℝ≥0)
    (hA : (A : ℝ) = δ * ⌊R / δ⌋) : y.prime_weight_bound_of_uniform_estimate A = y := by
  obtain ⟨h1, h2, h3⟩ := hy
  apply filtration_level_condition.truncate_normalized_eq
  refine ⟨?_, fun a ha => ?_⟩
  · have e : -(A : ℝ) = δ * ⌈-R / δ⌉ := by
      rw [hA, neg_div, Int.ceil_neg]
      push_cast
      ring
    rw [e, ← h1, h2]
  · have h4 : (⌊R / δ⌋ : ℝ) < a / δ := by
      rw [lt_div_iff₀ hδ, mul_comm, ← hA]
      exact ha
    have h5 : ⌊R / δ⌋ < ⌈a / δ⌉ := by exact_mod_cast h4.trans_le (Int.le_ceil _)
    have h_loc_20698 : ⌊R / δ⌋ + 1 ≤ ⌈a / δ⌉ := Int.add_one_le_iff.mpr h5
    have h_loc_9582 : (⌊R / δ⌋ : ℝ) + 1 ≤ ⌈a / δ⌉ := by exact_mod_cast h_loc_20698
    have h7 : R / δ < (⌊R / δ⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have h_loc_102 := (div_lt_iff₀ hδ).1 (h7.trans_le h_loc_9582)
    rw [h1 a]
    exact h3 _ (by linarith [mul_comm (⌈a / δ⌉ : ℝ) δ])

theorem local_bound_of_parity_and_scale (h : MaskedCoefficientBounds L) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ (Adj_101 v₀ : h.W.M.F) (R δ : ℝ) (J' K₀ I' : Finset prime_measure_index), h.type_a_weight_parity_condition Adj_101 → scale_radius_condition_1 Adj_101 δ (R + 1) →
    PrimeLocalAnalysis.supported_on_variables J' Adj_101 → h.type_a_weight_parity_condition v₀ → scale_radius_condition_1 v₀ δ R → PrimeLocalAnalysis.supported_on_variables K₀ v₀ → Disjoint K₀ (J' ∪ I') →
    0 < δ → δ ≤ 1 → 1 ≤ R → ∀ j : ℕ, ∃ (v : h.W.M.F) (K : Finset prime_measure_index), h.type_a_weight_parity_condition v ∧ scale_radius_condition_1 v (δ / 2 ^ j) R ∧
      PrimeLocalAnalysis.supported_on_variables K v ∧ Disjoint K (J' ∪ I') ∧ PrimeLocalAnalysis.exi_148 v = PrimeLocalAnalysis.exi_148 v₀ ∧
      isi_100 v ^ 2 - isi_100 (PrimeLocalAnalysis.exi_148 v₀) ^ 2 = (isi_100 v₀ ^ 2 - isi_100 (PrimeLocalAnalysis.exi_148 v₀) ^ 2) / 2 ^ j ∧
      h.height_1 (Adj_101 ⊞₂ v) ≤ h.height_1 (Adj_101 ⊞₂ v₀) +
        j * (c * (2 * R + 1) * Real.log (2 * (2 * R + 1) * 2 ^ j / δ)) := by
  obtain ⟨C₁, hC₁⟩ := permutation_cycle_constraint h
  refine ⟨max C₁ 0, le_max_right _ _, ?_⟩
  intro Adj_101 v₀ R δ J' K₀ I' h_arg_14486 h_arg_4089 h_arg_4660 h_loc_4802 h_loc_8261 h_loc_14628 h_loc_12482 hδ hδ1 hR j
  have hc₁ : 0 ≤ max C₁ 0 := le_max_right _ _
  induction j with
  | zero => exact ⟨v₀, K₀, h_loc_4802, by simpa using h_loc_8261, h_loc_14628, h_loc_12482, rfl, by simp, by simp⟩
  | succ j ih =>
    obtain ⟨v, K, h_loc_12629, h_loc_5876, h_loc_6697, h_loc_22464, height_cons_one_le_sum, h_loc_21870, h_mem_40⟩ := ih
    have h_le_2117 : δ = ((2 ^ j : ℕ) : ℝ) * (δ / 2 ^ j) := by
      push_cast
      field_simp
    obtain ⟨v', K', hF', hM', hL', hD', h_loc_23187, hn', h_le_7456⟩ :=
      hC₁ Adj_101 v (R + 1) R δ (δ / 2 ^ j) (2 ^ j) J' K I' h_arg_14486 h_arg_4089 h_arg_4660 h_loc_12629 h_loc_5876 h_loc_6697 h_loc_22464
        Nat.one_le_two_pow h_le_2117 (by positivity) hδ1 (by linarith) hR
    refine ⟨v', K', hF', by rw [pow_succ, ← div_div]; exact hM', hL', hD', h_loc_23187.trans height_cons_one_le_sum, ?_, ?_⟩
    · have e : isi_100 v ^ 2 = isi_100 (PrimeLocalAnalysis.exi_148 v₀) ^ 2 +
          (isi_100 v₀ ^ 2 - isi_100 (PrimeLocalAnalysis.exi_148 v₀) ^ 2) / 2 ^ j := by linarith
      rw [hn', height_cons_one_le_sum, e, pow_succ]
      ring
    · have h_loc_9650 : 2 * (R + 1 + R) / (δ / 2 ^ j) = 2 * (2 * R + 1) * 2 ^ j / δ := by
        rw [div_div_eq_mul_div]
        ring
      rw [h_loc_9650] at h_le_7456
      have hpos : 0 < 2 * (2 * R + 1) * 2 ^ j / δ := by positivity
      have h_lt_325 : 0 ≤ Real.log (2 * (2 * R + 1) * 2 ^ j / δ) := by
        apply Real.log_nonneg
        rw [le_div_iff₀ hδ]
        have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
        nlinarith
      have h_loc_4295 : Real.log (2 * (2 * R + 1) * 2 ^ j / δ) ≤
          Real.log (2 * (2 * R + 1) * 2 ^ (j + 1) / δ) := by
        apply Real.log_le_log hpos
        gcongr
        · norm_num
        · omega
      have hP : 0 ≤ max C₁ 0 * (2 * R + 1) := mul_nonneg hc₁ (by linarith)
      have hC : C₁ * (R + 1 + R) * Real.log (2 * (2 * R + 1) * 2 ^ j / δ) ≤
          max C₁ 0 * (2 * R + 1) * Real.log (2 * (2 * R + 1) * 2 ^ j / δ) := by
        have e : R + 1 + R = 2 * R + 1 := by ring
        rw [e]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) h_lt_325
      have h1 := mul_le_mul_of_nonneg_left h_loc_4295 hP
      have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
      push_cast
      linarith

theorem log_product_le_sq {R δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) (h_le_1512 : δ ≤ 1 / 3) : ∃ k : ℕ,
    (R / δ) ^ 2 ≤ 2 ^ k ∧ 0 ≤ Real.log (2 * (2 * R + 1) * 2 ^ k / δ) ∧
    (k : ℝ) * Real.log (2 * (2 * R + 1) * 2 ^ k / δ) ≤ 20 * Real.log (2 * R / δ) ^ 2 := by
  have h_lt_341 : 6 ≤ 2 * R / δ := by
    rw [le_div_iff₀ hδ]
    linarith
  have h_le_7570 : 1 ≤ Real.log (2 * R / δ) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (2 * R / δ) := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  generalize hℓ : Real.log (2 * R / δ) = ℓ at h_le_7570
  have exc_100 := Real.log_two_gt_d9
  have h_loc_11107 := Real.log_two_lt_d9
  refine ⟨⌈2 * ℓ / Real.log 2⌉₊, ?_⟩
  generalize hk : ⌈2 * ℓ / Real.log 2⌉₊ = k
  have val_151 : 2 * ℓ ≤ k * Real.log 2 := by
    have := Nat.le_ceil (2 * ℓ / Real.log 2)
    rw [hk, div_le_iff₀ (by linarith)] at this
    exact this
  have valuation_condition_of_analytic_hypotheses : (k : ℝ) ≤ 4 * ℓ := by
    have e := Nat.ceil_lt_add_one (show 0 ≤ 2 * ℓ / Real.log 2 by positivity)
    rw [hk] at e
    have e2 : 2 * ℓ / Real.log 2 ≤ 3 * ℓ := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_lt_304 : 0 < R / δ := by positivity
  have h_loc_4741 : (R / δ) ^ 2 ≤ 2 ^ k := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have : Real.log (R / δ) ≤ ℓ := by
      rw [← hℓ]
      exact Real.log_le_log h_lt_304 (by rw [mul_div_assoc]; linarith)
    push_cast
    linarith
  have hpos : 0 < 2 * (2 * R + 1) * 2 ^ k / δ := by positivity
  have h_le_3725 : 0 ≤ Real.log (2 * (2 * R + 1) * 2 ^ k / δ) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hδ]
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    nlinarith
  have h_loc_21788 : Real.log (2 * (2 * R + 1) * 2 ^ k / δ) ≤ 5 * ℓ := by
    have e : 2 * (2 * R + 1) * 2 ^ k / δ ≤ 3 * 2 ^ k * (2 * R / δ) := by
      rw [div_le_iff₀ hδ]
      have spe_100 : 3 * 2 ^ k * (2 * R / δ) * δ = 6 * R * 2 ^ k := by
        rw [mul_assoc, div_mul_cancel₀ _ hδ.ne']
        ring
      rw [spe_100]
      have : (0 : ℝ) < 2 ^ k := by positivity
      nlinarith
    have e2 := Real.log_le_log hpos e
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, hℓ] at e2
    have h3 : Real.log 3 ≤ ℓ := by
      rw [← hℓ]
      exact Real.log_le_log (by norm_num) (by linarith)
    have exists_compatible_local_transform : (k : ℝ) * Real.log 2 ≤ 3 * ℓ := by nlinarith
    linarith
  refine ⟨h_loc_4741, h_le_3725, ?_⟩
  have := mul_le_mul valuation_condition_of_analytic_hypotheses h_loc_21788 h_le_3725 (by linarith)
  linarith

theorem dyadic_square_estimate {s p δ n₀ n R : ℝ} {k : ℕ} (hs : 0 < s) (hp : 0 ≤ p) (hps : p * s ≤ 1) (hδ : 0 < δ)
    (h_mem_15 : δ * s ≤ 1) (hn₀ : 0 ≤ n₀) (h_loc_10421 : n₀ ≤ R) (hn : 0 ≤ n) (hR : R ^ 2 ≤ 2 ^ k * δ ^ 2)
    (he : n ^ 2 - p ^ 2 = (n₀ ^ 2 - p ^ 2) / 2 ^ k) : s * n ≤ 3 / 2 := by
  have hX : (n₀ ^ 2 - p ^ 2) / 2 ^ k ≤ δ ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h_le_7319 : s ^ 2 * p ^ 2 ≤ 1 := by
    calc s ^ 2 * p ^ 2 = (p * s) ^ 2 := by ring
      _ ≤ 1 := pow_le_one₀ (mul_nonneg hp hs.le) hps
  have h_le_5389 : s ^ 2 * δ ^ 2 ≤ 1 := by
    calc s ^ 2 * δ ^ 2 = (δ * s) ^ 2 := by ring
      _ ≤ 1 := pow_le_one₀ (mul_nonneg hδ.le hs.le) h_mem_15
  have e : n ^ 2 ≤ p ^ 2 + δ ^ 2 := by linarith
  have e2 := mul_le_mul_of_nonneg_left e (sq_nonneg s)
  by_contra hc
  push_neg at hc
  have := mul_lt_mul'' hc hc (by norm_num) (by norm_num)
  nlinarith

end GaloisOrbit_3

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

set_option maxHeartbeats 800000 in
theorem exists_disjoint_prime_bound : ∃ C : ℝ, ∀ (Adj_101 : h.W.M.F) (R s δ : ℝ) (J' I' : Finset prime_measure_index), h.type_a_weight_parity_condition Adj_101 →
    scale_radius_condition_1 Adj_101 δ (R + 1) → PrimeLocalAnalysis.supported_on_variables J' Adj_101 → Disjoint J' I' → 1 ≤ R → 3 ≤ s → 0 < δ → δ ≤ 1 / s →
    (∀ u : h.W.M.F, h.type_a_weight_parity_condition u → scale_radius_condition_1 u δ (R + 1) → (∃ K : Finset prime_measure_index, PrimeLocalAnalysis.supported_on_variables K u ∧ Disjoint K I') →
      h.height_1 Adj_101 - 1 - s * dist u Adj_101 ≤ h.height_1 u) →
    ∀ x : h.W.M.F, h.type_a_weight_parity_condition x → scale_radius_condition_1 x δ R → PrimeLocalAnalysis.supported_on_variables I' x → isi_100 (PrimeLocalAnalysis.exi_148 x) ≤ 1 / s →
      h.height_1 Adj_101 - C - C * R * Real.log (2 * R / δ) ^ 2 ≤ h.height_1 (Adj_101 ⊞₂ x) := by
  obtain ⟨c₁, hc₁, hC₁⟩ := GaloisOrbit_3.local_bound_of_parity_and_scale h
  refine ⟨5 + 60 * c₁, ?_⟩
  intro Adj_101 R s δ J' I' h_arg_14486 h_arg_4089 h_arg_4660 hJI hR hs hδ h_mem_15 stable_subspace_of_commuting_span x hxF h_loc_19113 hxI hx0
  have hm := GaloisOrbit_3.pairing_singleton_eq_integral h.toExt
  have hs0 : 0 < s := by linarith
  have h_le_7298 : δ * s ≤ 1 := (le_div_iff₀ hs0).1 h_mem_15
  have h_le_1512 : δ ≤ 1 / 3 := h_mem_15.trans (one_div_le_one_div_of_le (by norm_num) hs)
  have hδ1 : δ ≤ 1 := by linarith
  obtain ⟨σ, local_section_transform, hc, h_loc_16021⟩ := PrimeLocalAnalysis.exists_flat_measure_of_even_prime_power (I := ∅) (I₁ := I') (Finset.disjoint_empty_left _) J'
  have hex := hc.exists_coordinate_basis_extension 0
  have h_le_396 : σ 0 • Adj_101 = Adj_101 := h_arg_4660 (σ 0) (I' ∪ local_section_transform 0) (PrimeLocalAnalysis.residue_index_sets_compatible.renaming hex).1
    (Finset.disjoint_union_right.mpr ⟨hJI, (h_loc_16021 0).symm⟩)
  have h_loc_11638 : h.W.aeval_preserves_congruence (σ 0) Adj_101 = Adj_101 := by rw [← NormalizedMeasureAction.smul_eq_left_mul_matrix]; exact h_le_396
  have h_loc_4802 : h.type_a_weight_parity_condition (h.W.aeval_preserves_congruence (σ 0) x) := h.finite_chart_images (σ 0) hxF
  have h_loc_8261 : scale_radius_condition_1 (h.W.aeval_preserves_congruence (σ 0) x) δ R := GaloisOrbit_3.scale_radius_preserved h.toExt (σ 0) h_loc_19113
  have h_loc_14628 : PrimeLocalAnalysis.supported_on_variables (local_section_transform 0) (h.W.aeval_preserves_congruence (σ 0) x) := by
    have e := PrimeLocalAnalysis.supported_on_variables.exists_coordinate_basis_extension (I := ∅) (by simpa using hxI) hex (Finset.disjoint_empty_left _)
    rw [Finset.empty_union, NormalizedMeasureAction.smul_eq_left_mul_matrix] at e
    exact e
  have h_loc_12482 : Disjoint (local_section_transform 0) (J' ∪ I') :=
    Finset.disjoint_union_right.mpr ⟨h_loc_16021 0, by simpa using hc.scaled_box_comparison 0⟩
  have h_loc_107 : h.height_1 (Adj_101 ⊞₂ h.W.aeval_preserves_congruence (σ 0) x) = h.height_1 (Adj_101 ⊞₂ x) := by
    conv_lhs => rw [← h_loc_11638, ← NormalizedMeasureAction.action_map_add]
    exact h.height_invariant_of_parity (σ 0) (h.estimate_add_pairing_le h_arg_14486 hxF)
  have hp0 : PrimeLocalAnalysis.exi_148 (h.W.aeval_preserves_congruence (σ 0) x) = PrimeLocalAnalysis.exi_148 x := by
    rw [← NormalizedMeasureAction.smul_eq_left_mul_matrix]
    exact (PrimeLocalAnalysis.kernel_projector_smul (σ 0) x).1
  have h_le_5415 : isi_100 (h.W.aeval_preserves_congruence (σ 0) x) ≤ R := (PrimeLocalAnalysis.filtration_level_condition.exists_uniform_weight_power_bound ⟨h_loc_8261.2.1, h_loc_8261.2.2⟩ hm).1
  have hp : isi_100 (PrimeLocalAnalysis.exi_148 (h.W.aeval_preserves_congruence (σ 0) x)) ≤ 1 / s := by rw [hp0]; exact hx0
  generalize h.W.aeval_preserves_congruence (σ 0) x = v₀ at h_loc_4802 h_loc_8261 h_loc_14628 h_loc_12482 h_loc_107 h_le_5415 hp
  obtain ⟨k, h_loc_4741, h_le_3725, height_bound_prod⟩ := GaloisOrbit_3.log_product_le_sq hR hδ h_le_1512
  obtain ⟨coordinate_condition_of_hypersurfaces, coordinate_bilinear_form, h_loc_4649, h_le_3868, h_le_3510, h_ne_93, -, analytic_bound_of_normalizer_reduction, h_loc_3057⟩ :=
    hC₁ Adj_101 v₀ R δ J' (local_section_transform 0) I' h_arg_14486 h_arg_4089 h_arg_4660 h_loc_4802 h_loc_8261 h_loc_14628 h_loc_12482 hδ hδ1 hR k
  have h_le_389 : R ^ 2 ≤ 2 ^ k * δ ^ 2 := by
    rw [div_pow, div_le_iff₀ (by positivity)] at h_loc_4741
    exact h_loc_4741
  have h_le_7063 : s * isi_100 coordinate_condition_of_hypersurfaces ≤ 3 / 2 :=
    GaloisOrbit_3.dyadic_square_estimate hs0 (matrix_norm_nonneg _) ((le_div_iff₀ hs0).1 hp) hδ h_le_7298 (matrix_norm_nonneg _) h_le_5415
      (matrix_norm_nonneg _) h_le_389 analytic_bound_of_normalizer_reduction
  obtain ⟨w, h_loc_15996, h_mem_1975, h_le_1649, hwH, h_loc_18223⟩ :=
    GaloisSubobject.exists_supported_height_approximation h.toExt (R' := R + 1 + R + 2 * δ) hδ (h.estimate_add_pairing_le h_arg_14486 h_loc_4649)
      (PrimeLocalAnalysis.filtration_level_condition.box ⟨h_arg_4089.2.1, h_arg_4089.2.2⟩ ⟨h_le_3868.2.1, h_le_3868.2.2⟩) le_rfl (GaloisOrbit_3.supported_on_union h_arg_4660 h_le_3510)
  have form_nonneg_of_mem : (0 : ℝ) ≤ (⌊(R + 1) / δ⌋ : ℤ) := by
    exact_mod_cast Int.floor_nonneg.mpr (by positivity)
  obtain ⟨A, hA⟩ : ∃ A : ℝ≥0, (A : ℝ) = δ * (⌊(R + 1) / δ⌋ : ℤ) :=
    ⟨⟨δ * (⌊(R + 1) / δ⌋ : ℤ), mul_nonneg hδ.le form_nonneg_of_mem⟩, rfl⟩
  have h_le_1577 : (A : ℝ) ≤ R + 1 := by
    rw [hA]
    have := Int.floor_le ((R + 1) / δ)
    calc δ * (⌊(R + 1) / δ⌋ : ℝ) ≤ δ * ((R + 1) / δ) := mul_le_mul_of_nonneg_left this hδ.le
      _ = R + 1 := by field_simp
  have h_loc_23061 : Disjoint (J' ∪ coordinate_bilinear_form) I' :=
    Finset.disjoint_union_left.mpr ⟨hJI, (Finset.disjoint_union_right.mp h_ne_93).2⟩
  have h_loc_21585 := stable_subspace_of_commuting_span (w.prime_weight_bound_of_uniform_estimate A) (h.weight_parity A h_loc_15996) (GaloisOrbit_3.scale_radius_truncate hδ h_mem_1975 _ A hA h_le_1577)
    ⟨J' ∪ coordinate_bilinear_form, GaloisOrbit_3.supported_on_variables_weight_bound h_le_1649 A, h_loc_23061⟩
  have huH : h.height_1 (w.prime_weight_bound_of_uniform_estimate A) ≤ h.height_1 (Adj_101 ⊞₂ coordinate_condition_of_hypersurfaces) := (h.height_weight_transform_le h_loc_15996 A).trans hwH
  have hud : dist (w.prime_weight_bound_of_uniform_estimate A) Adj_101 ≤ 2 * δ + isi_100 coordinate_condition_of_hypersurfaces := by
    have e1 : dist (w.prime_weight_bound_of_uniform_estimate A) (Adj_101.prime_weight_bound_of_uniform_estimate A) ≤ dist w Adj_101 := by
      have := (Mri_100.lipschitz_scaled_projection A).dist_le_mul w Adj_101
      simpa using this
    rw [GaloisOrbit_3.truncate_eq_self hδ h_arg_4089 A hA] at e1
    have e2 : dist (Adj_101 ⊞₂ coordinate_condition_of_hypersurfaces) Adj_101 = isi_100 coordinate_condition_of_hypersurfaces := by rw [dist_comm]; exact dist_add_right_1 Adj_101 coordinate_condition_of_hypersurfaces
    calc dist (w.prime_weight_bound_of_uniform_estimate A) Adj_101 ≤ dist w Adj_101 := e1
      _ ≤ dist w (Adj_101 ⊞₂ coordinate_condition_of_hypersurfaces) + dist (Adj_101 ⊞₂ coordinate_condition_of_hypersurfaces) Adj_101 := dist_triangle _ _ _
      _ ≤ 2 * δ + isi_100 coordinate_condition_of_hypersurfaces := add_le_add h_loc_18223 e2.le
  generalize dist (w.prime_weight_bound_of_uniform_estimate A) Adj_101 = d at hud h_loc_21585
  generalize h.height_1 (w.prime_weight_bound_of_uniform_estimate A) = HomogeneousPowerLift at h_loc_21585 huH
  generalize isi_100 coordinate_condition_of_hypersurfaces = local_test_mul_left at hud h_le_7063
  generalize Real.log (2 * (2 * R + 1) * 2 ^ k / δ) = ProjectiveBoxChart at h_le_3725 height_bound_prod h_loc_3057
  generalize Real.log (2 * R / δ) = ℓ at height_bound_prod ⊢
  have module_condition_of_valuation_and_aut : s * d ≤ 7 / 2 := by
    have := mul_le_mul_of_nonneg_left hud hs0.le
    have e : s * (2 * δ + local_test_mul_left) = 2 * (δ * s) + s * local_test_mul_left := by ring
    linarith
  have hP : c₁ * (2 * R + 1) ≤ c₁ * (3 * R) := mul_le_mul_of_nonneg_left (by linarith) hc₁
  have e2 := mul_le_mul_of_nonneg_left height_bound_prod (mul_nonneg hc₁ (by linarith : (0 : ℝ) ≤ 2 * R + 1))
  have spe_100 := mul_le_mul_of_nonneg_right hP (by positivity : (0 : ℝ) ≤ 20 * ℓ ^ 2)
  have finite_prime_condition_of_max_valuation_diff : (k : ℝ) * (c₁ * (2 * R + 1) * ProjectiveBoxChart) = c₁ * (2 * R + 1) * ((k : ℝ) * ProjectiveBoxChart) := by ring
  have h_loc_10868 : 0 ≤ R * ℓ ^ 2 := by positivity
  linarith

end com_125.Field.GaloisAction_3

