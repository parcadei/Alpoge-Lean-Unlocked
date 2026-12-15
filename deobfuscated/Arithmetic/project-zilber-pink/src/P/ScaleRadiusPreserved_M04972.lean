module
public import P.ExistsMaximalIdealOfValuation_M25131
public import P.ExistsThresholdForLogBound_M24021
public import P.ExistsFiniteCongruenceRepresentatives_M49982
public import P.EmbeddingComparisonOfLocalBounds_M73990
import P.ScaleRadiusOneIff_M73340
import P.DisjointAverageNormDistBounds_M28661
import P.ExistsLipschitzRemainder_M12605
import P.MatrixFamilyPairingComm_M10674

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal

namespace com_125.Field.NumberFieldGalois_2
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def local_divisor_spaces (h : MaskedCoefficientBounds L) : h.LocalDivisorSpaces := ⟨∅, fun _ => ProjectiveKobayashiChain.o, fun p => (h.exists_alg_closed_valuation_extension p).map_origin_eq_zero⟩

theorem local_divisor_weight_eq_height (h : MaskedCoefficientBounds L) (y : h.W.M.F) : h.local_divisor_weight (local_divisor_spaces h) y = h.height_1 y := by
  simp [MaskedCoefficientBounds.local_divisor_weight, local_divisor_spaces]

theorem radius_of_nat_mul {M : Type} [CompleteValuedLattice M] {y : Mri_100 M} {δ R : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 1 ≤ n)
    (h : scale_radius_condition_1 y (n * δ) R) : scale_radius_condition_1 y δ R := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun a => ?_, h2, h3⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnd : 0 < (n : ℝ) * δ := mul_pos hn' hδ
  have diagonal_exponent_le_add_one : a ≤ δ * ⌈a / δ⌉ := by
    have := Int.le_ceil (a / δ)
    rwa [div_le_iff₀ hδ, mul_comm] at this
  have term_le_of_neg_translate : δ * ⌈a / δ⌉ ≤ (n * δ) * ⌈a / (n * δ)⌉ := by
    have hc : a / (n * δ) ≤ ⌈a / (n * δ)⌉ := Int.le_ceil _
    have hc' : a / δ ≤ ((n * ⌈a / (n * δ)⌉ : ℤ) : ℝ) := by
      push_cast
      rw [div_le_iff₀ hnd] at hc
      rw [div_le_iff₀ hδ]
      nlinarith
    have := Int.ceil_le.2 hc'
    have h' : ((⌈a / δ⌉ : ℤ) : ℝ) ≤ ((n * ⌈a / (n * δ)⌉ : ℤ) : ℝ) := by exact_mod_cast this
    push_cast at h'
    nlinarith
  apply le_antisymm
  · rw [h1 a]
    exact y.anti term_le_of_neg_translate
  · exact y.anti diagonal_exponent_le_add_one

theorem scale_radius_smul {M : Type} [CompleteValuedLattice M] {y : Mri_100 M} {δ R : ℝ} (h : scale_radius_condition_1 y δ R) {t : ℝ≥0} (ht : 0 < t) :
    scale_radius_condition_1 (t • y) (t * δ) (t * R) := by
  obtain ⟨h1, h2, h3⟩ := h
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  have exc_101 : t ≠ 0 := ht.ne'
  have htp : (0 : ℝ) < t := by exact_mod_cast ht
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [Mri_100.smul_step_bounds exc_101, Mri_100.smul_step_bounds exc_101, h1 (a / t), div_div, mul_assoc, mul_div_cancel_left₀ _ ht']
  · rw [Mri_100.smul_step_bounds exc_101, neg_div, mul_div_cancel_left₀ _ ht', h2]
  · rw [Mri_100.smul_step_bounds exc_101]
    apply h3
    rw [gt_iff_lt, lt_div_iff₀ htp, mul_comm]
    exact ha

theorem scale_radius_preserved (h : Ext L) (g : configuration_permutation_subgroup prime_measure_index) {y : h.W.M.F} {δ R : ℝ} (hy : scale_radius_condition_1 y δ R) :
    scale_radius_condition_1 (h.W.aeval_preserves_congruence g y) δ R := by
  obtain ⟨h1, h2, h3⟩ := hy
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [NormalizedMeasureAction.action_step, NormalizedMeasureAction.action_step, ← h1 a]
  · rw [NormalizedMeasureAction.action_step, h2]; simp
  · rw [NormalizedMeasureAction.action_step, h3 a ha]; simp

theorem supported_add_union {h : Ext L} {K K' : Finset prime_measure_index} {x x' : h.W.M.F} (hx : supported_on_variables K x)
    (hx' : supported_on_variables K' x') : supported_on_variables (K ∪ K') (x ⊞₂ x') := by
  intro g I' hg hd
  have e := hx.mono Finset.subset_union_left g I' hg hd
  have e' := hx'.mono Finset.subset_union_right g I' hg hd
  rw [NormalizedMeasureAction.smul_eq_left_mul_matrix] at e e' ⊢
  rw [NormalizedMeasureAction.action_map_add, e, e']

theorem supported_smul_and_projection_eq_zero {h : Ext L} {K : Finset prime_measure_index} {x : h.W.M.F} (hx : supported_on_variables K x) (c : ℝ≥0) :
    supported_on_variables K (c • x) := by
  intro g I' hg hd
  have e := hx g I' hg hd
  rw [NormalizedMeasureAction.smul_eq_left_mul_matrix] at e ⊢
  rw [NormalizedMeasureAction.permutation_smul, e]

theorem half_smul_double {h : Ext L} (x : h.W.M.F) : (1 / 2 : ℝ≥0) • (x ⊞₂ x) = x := by
  rw [smul_metric_cone_box, smul_add_smul_same]
  norm_num

theorem two_smul_half_smul_1 {h : Ext L} (x : h.W.M.F) : (2 : ℝ≥0) • ((1 / 2 : ℝ≥0) • x) = x := by
  rw [smul_smul]
  norm_num

theorem add_self_eq_two_smul {h : Ext L} (x : h.W.M.F) : x ⊞₂ x = (2 : ℝ≥0) • x := by
  have e := smul_add_smul_same (1 : ℝ≥0) 1 x
  rw [one_smul] at e
  rw [e]
  norm_num

end com_125.Field.NumberFieldGalois_2

namespace com_125.Field.GaloisAction_3
open Ari_102 MetricCone Had_100

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

theorem permutation_cycle_constraint : ∃ C : ℝ, ∀ (Adj_101 v : h.W.M.F) (R₁ R₂ δ δ' : ℝ) (m : ℕ) (J' K I' : Finset prime_measure_index),
    h.type_a_weight_parity_condition Adj_101 → scale_radius_condition_1 Adj_101 δ R₁ → PrimeLocalAnalysis.supported_on_variables J' Adj_101 → h.type_a_weight_parity_condition v → scale_radius_condition_1 v δ' R₂ →
    PrimeLocalAnalysis.supported_on_variables K v → Disjoint K (J' ∪ I') → 1 ≤ m → δ = m * δ' → 0 < δ' → δ ≤ 1 → 1 ≤ R₁ → 1 ≤ R₂ →
    ∃ (v' : h.W.M.F) (K' : Finset prime_measure_index), h.type_a_weight_parity_condition v' ∧ scale_radius_condition_1 v' (δ' / 2) R₂ ∧ PrimeLocalAnalysis.supported_on_variables K' v' ∧
      Disjoint K' (J' ∪ I') ∧ PrimeLocalAnalysis.exi_148 v' = PrimeLocalAnalysis.exi_148 v ∧
      isi_100 v' ^ 2 = (isi_100 v ^ 2 + isi_100 (PrimeLocalAnalysis.exi_148 v) ^ 2) / 2 ∧
      h.height_1 (Adj_101 ⊞₂ v') ≤ h.height_1 (Adj_101 ⊞₂ v) + C * (R₁ + R₂) * Real.log (2 * (R₁ + R₂) / δ') := by
  classical
  obtain ⟨coordinate_transform, h_loc_13642⟩ := h.exists_threshold_for_log_bound
  set exi_122 := max coordinate_transform 0 with h_arg_8790
  have hB0 : h.measure_bound_condition exi_122 := h_loc_13642 exi_122 (le_max_left _ _)
  refine ⟨exi_122 / 2, ?_⟩
  intro Adj_101 v R₁ R₂ δ δ' m J' K I' h_arg_14486 h_arg_4089 h_arg_4660 h_loc_12629 h_loc_5876 h_loc_2970 hdisj hm hδ prime_measure_eq_3 hδ1 hR₁ hR₂
  obtain ⟨g, K₂, hK₂, hex⟩ := PrimeLocalAnalysis.exists_disjoint_translate K (J' ∪ I')
  have h_loc_25116 := (PrimeLocalAnalysis.residue_index_sets_compatible.renaming hex).1
  set w := g • v with h_arg_5646
  have h_loc_16839 : w = h.W.aeval_preserves_congruence g v := NormalizedMeasureAction.smul_eq_left_mul_matrix h.W g v
  have h_loc_15996 : h.type_a_weight_parity_condition w := h_loc_16839 ▸ h.finite_chart_images g h_loc_12629
  have h_mem_1975 : scale_radius_condition_1 w δ' R₂ := h_loc_16839 ▸ NumberFieldGalois_2.scale_radius_preserved h.toExt g h_loc_5876
  have hwK : PrimeLocalAnalysis.supported_on_variables K₂ w := by
    have e := PrimeLocalAnalysis.supported_on_variables.exists_coordinate_basis_extension (I := ∅) (by simpa using h_loc_2970) hex (by simp)
    simpa using e
  have h_loc_24756 : Disjoint K K₂ := (hK₂.mono_right Finset.subset_union_left).symm
  have h_loc_5449 : Disjoint J' (K ∪ K₂) := by
    refine Finset.disjoint_union_right.2 ⟨?_, ?_⟩
    · exact (hdisj.mono_right Finset.subset_union_left).symm
    · exact (hK₂.mono_right (fun x hx => Finset.mem_union_right _ (Finset.mem_union_left _ hx))).symm
  set v' := (1 / 2 : ℝ≥0) • (v ⊞₂ w) with h_arg_7570
  have hvw : v ⊞₂ w = (2 : ℝ≥0) • v' := (NumberFieldGalois_2.two_smul_half_smul_1 (v ⊞₂ w)).symm
  have h_loc_2012 : h.type_a_weight_parity_condition v' := by
    have e := h.weight_parity_smul (1 / 2 : ℝ≥0) 0 (h.estimate_add_pairing_le h_loc_12629 h_loc_15996)
    simp only [Mri_100.scalar_action_zero] at e
    exact e
  have h_loc_841 : PrimeLocalAnalysis.supported_on_variables (K ∪ K₂) v' := NumberFieldGalois_2.supported_smul_and_projection_eq_zero (NumberFieldGalois_2.supported_add_union h_loc_2970 hwK) _
  have hp := h.toExt.kernel_projector_properties v w (1 / 2) g
  have hlo_148 : PrimeLocalAnalysis.exi_148 w = PrimeLocalAnalysis.exi_148 v := (h.toExt.kernel_projector_properties v v 0 g).2.2.2
  have h_loc_13843 : PrimeLocalAnalysis.exi_148 v' = PrimeLocalAnalysis.exi_148 v := by
    rw [h_arg_7570, (h.toExt.kernel_projector_properties (v ⊞₂ w) v (1 / 2) g).2.2.1, (h.toExt.kernel_projector_properties v w 0 g).2.1, hlo_148,
      NumberFieldGalois_2.half_smul_double]
  have height_bound_prod := h.toExt.embedding_comparison_of_local_bounds K K₂ h_loc_24756 v v w w h_loc_2970 h_loc_2970 hwK hwK
  have h_loc_16518 : isi_100 w ^ 2 = isi_100 v ^ 2 := by
    rw [← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, h_loc_16839, NormalizedMeasureAction.pairing_permutation_invariant]
  have hip : matrix_family_bilinear_form v w = isi_100 (PrimeLocalAnalysis.exi_148 v) ^ 2 := by
    rw [height_bound_prod.2.1, hlo_148, pairing_self_eq_norm_sq]
  refine ⟨v', K ∪ K₂, h_loc_2012, ?_, h_loc_841, ?_, h_loc_13843, ?_, ?_⟩
  ·
    have e := NumberFieldGalois_2.scale_radius_smul (scale_radius_condition_1.box prime_measure_eq_3 h_loc_5876 h_mem_1975) (t := (1 / 2 : ℝ≥0)) (by norm_num)
    convert e using 2
    · push_cast; ring
    · push_cast; ring
  · exact Finset.disjoint_union_left.2 ⟨hdisj, hK₂.mono_right Finset.subset_union_right⟩
  ·
    rw [h_arg_7570, gauss_valuation_smul, mul_pow, norm_add_sq_1, h_loc_16518, hip]
    push_cast
    ring
  ·
    have h_le_396 : g • Adj_101 = Adj_101 := h_arg_4660 g (K ∪ K₂) h_loc_25116 h_loc_5449
    set a := Adj_101 ⊞₂ v with h_loc_17518
    have haF : h.type_a_weight_parity_condition a := h.estimate_add_pairing_le h_arg_14486 h_loc_12629
    have hga : g • a = Adj_101 ⊞₂ w := by
      rw [h_loc_17518, NormalizedMeasureAction.smul_eq_left_mul_matrix, NormalizedMeasureAction.action_map_add, ← NormalizedMeasureAction.smul_eq_left_mul_matrix, ← NormalizedMeasureAction.smul_eq_left_mul_matrix, h_le_396]
    have h_loc_7716 : h.type_a_weight_parity_condition (g • a) := by rw [NormalizedMeasureAction.smul_eq_left_mul_matrix]; exact h.finite_chart_images g haF
    have h_loc_22337 : δ' ≤ δ := by
      rw [hδ]; have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
    have h_loc_24955 : scale_radius_condition_1 Adj_101 δ' R₁ := NumberFieldGalois_2.radius_of_nat_mul prime_measure_eq_3 hm (hδ ▸ h_arg_4089)
    have haM : scale_radius_condition_1 a δ' (R₁ + R₂) := scale_radius_condition_1.box prime_measure_eq_3 h_loc_24955 h_loc_5876
    have h_loc_12847 : scale_radius_condition_1 (g • a) δ' (R₁ + R₂) := by
      rw [NormalizedMeasureAction.smul_eq_left_mul_matrix]; exact NumberFieldGalois_2.scale_radius_preserved h.toExt g haM
    have height_bound_scaled_monomial := hB0 a (g • a) δ' (R₁ + R₂) prime_measure_eq_3 (by linarith) haF h_loc_7716 haM h_loc_12847 (NumberFieldGalois_2.local_divisor_spaces h) ∅
      (by simp)
    simp only [Finset.sum_empty, add_zero, NumberFieldGalois_2.local_divisor_weight_eq_height] at height_bound_scaled_monomial
    have h_loc_3783 : h.height_1 (g • a) = h.height_1 a := by rw [NormalizedMeasureAction.smul_eq_left_mul_matrix]; exact h.height_invariant_of_parity g haF
    have hvw' : PrimeLocalAnalysis.supported_on_variables (K ∪ K₂) v := h_loc_2970.mono Finset.subset_union_left
    have hww' : PrimeLocalAnalysis.supported_on_variables (K ∪ K₂) w := hwK.mono Finset.subset_union_right
    have twisted_real_part_cosine_bound : a ⊞₂ g • a = (2 : ℝ≥0) • (Adj_101 ⊞₂ v') := by
      rw [hga, h_loc_17518, (h.toExt.embedding_comparison_of_local_bounds J' (K ∪ K₂) h_loc_5449 Adj_101 Adj_101 v w h_arg_4660 h_arg_4660 hvw' hww').1, hvw,
        NumberFieldGalois_2.add_self_eq_two_smul, ← smul_metric_cone_box]
    have h2 : h.height_1 (a ⊞₂ g • a) = 2 * h.height_1 (Adj_101 ⊞₂ v') := by
      rw [twisted_real_part_cosine_bound]
      have e := h.height_smul_translate (2 : ℝ≥0) 0 (Adj_101 ⊞₂ v')
      simp only [Mri_100.scalar_action_zero] at e
      exact_mod_cast e
    rw [h2, h_loc_3783] at height_bound_scaled_monomial
    have e : exi_122 / 2 * (R₁ + R₂) * Real.log (2 * (R₁ + R₂) / δ') =
        exi_122 * (R₁ + R₂) * Real.log (2 * (R₁ + R₂) / δ') / 2 := by ring
    rw [e]
    linarith

end com_125.Field.GaloisAction_3
