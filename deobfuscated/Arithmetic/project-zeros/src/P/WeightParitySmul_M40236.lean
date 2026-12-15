module

public import P.DistLeOfRareResidueError_M97387
import P.ExistsMaximalIdealOfValuation_M25131
import P.ParameterConditionOfLoc_M13953

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantResidueModel
open Ari_102 MetricCone Had_100 PrimeLocalAnalysis com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : MaskedCoefficientBounds L} {c : LocallyPermutationInducedMap h.toExt}

namespace GaloisOrbits_4

theorem supported_on_union {I : Finset prime_measure_index} {y z : h.W.M.F} (hy : supported_on_variables I y) (hz : supported_on_variables I z) :
    supported_on_variables I (y ⊞₂ z) := by
  intro g I' hg hd
  have e := hy g I' hg hd
  have e' := hz g I' hg hd
  rw [NormalizedMeasureAction.smul_eq_left_mul_matrix] at e e' ⊢
  rw [NormalizedMeasureAction.action_map_add, e, e']

theorem scale_radius_smul (g : configuration_permutation_subgroup prime_measure_index) {y : h.W.M.F} {δ R : ℝ} (hy : scale_radius_condition_1 y δ R) : scale_radius_condition_1 (g • y) δ R := by
  obtain ⟨h1, h2, h3⟩ := hy
  rw [NormalizedMeasureAction.smul_eq_left_mul_matrix]
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [NormalizedMeasureAction.action_step, NormalizedMeasureAction.action_step, h1 a]
  · rw [NormalizedMeasureAction.action_step, h2, map_top]
  · rw [NormalizedMeasureAction.action_step, h3 a ha, map_bot]

theorem weight_parity_smul (g : configuration_permutation_subgroup prime_measure_index) {y : h.W.M.F} (hy : h.type_a_weight_parity_condition y) : h.type_a_weight_parity_condition (g • y) := by
  rw [NormalizedMeasureAction.smul_eq_left_mul_matrix]
  exact Ext.finite_chart_images h.toExt g hy

end GaloisOrbits_4

theorem section_radius_estimate {S : ∀ p : PadicComplexValuation L, EquivariantResidueModel h c p} (ν : ResidueModelSection S) {extension_set_of_finset : ℝ} (hB : h.measure_bound_condition extension_set_of_finset) {y z : h.W.M.F}
    {δ R : ℝ} (hδ : 0 < δ) (h_le_8008 : δ ≤ R) (hy : h.type_a_weight_parity_condition y) (hz : h.type_a_weight_parity_condition z) (h_mem_436 : scale_radius_condition_1 y δ R)
    (h_le_8236 : scale_radius_condition_1 z δ R) : ν.LieDirectSumDecomposition (y ⊞₂ z) ≤ ν.LieDirectSumDecomposition y + ν.LieDirectSumDecomposition z + extension_set_of_finset * R * Real.log (2 * R / δ) := by
  obtain ⟨I, hI⟩ := Ext.type_a_weight_parity_condition.parameter_condition_of_loc hy
  obtain ⟨J, blo_104⟩ := Ext.type_a_weight_parity_condition.parameter_condition_of_loc hz
  obtain ⟨g, hg⟩ := c.spec (I ∪ J)
  have hyI : supported_on_variables (I ∪ J) y := hI.mono Finset.subset_union_left
  have hzI : supported_on_variables (I ∪ J) z := blo_104.mono Finset.subset_union_right
  choose n form_nonneg_of_mem hnb using fun p => (S p).link (ν.n p) (ν.compact_chart_density_gluing p)
  let τ : h.LocalDivisorSpaces := ⟨ν.supp, n, form_nonneg_of_mem⟩
  have key : ∀ w : h.W.M.F, h.type_a_weight_parity_condition w → supported_on_variables (I ∪ J) w → h.local_divisor_weight τ (g • w) = ν.LieDirectSumDecomposition w := by
    intro w hw hwI
    have hh : h.height_1 (g • w) = h.height_1 w := by
      rw [NormalizedMeasureAction.smul_eq_left_mul_matrix]; exact Ext.height_invariant_of_parity h.toExt g hw
    have hφ : c.φ w = g • w := hg w hwI
    unfold com_125.Field.MaskedCoefficientBounds.local_divisor_weight ResidueModelSection.LieDirectSumDecomposition
    rw [hh]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    show h.log_place_weight p * (h.exists_alg_closed_valuation_extension p).b (g • w) (n p) = _
    rw [← hφ]
    exact congrArg (h.log_place_weight p * ·) (hnb p w)
  have hB' := hB (g • y) (g • z) δ R hδ h_le_8008 (GaloisOrbits_4.weight_parity_smul g hy) (GaloisOrbits_4.weight_parity_smul g hz)
    (GaloisOrbits_4.scale_radius_smul g h_mem_436) (GaloisOrbits_4.scale_radius_smul g h_le_8236) τ ∅ (by simp)
  rw [Finset.sum_empty, add_zero] at hB'
  have height_bound_scaled_monomial : g • y ⊞₂ g • z = g • (y ⊞₂ z) := by
    simp only [NormalizedMeasureAction.smul_eq_left_mul_matrix, NormalizedMeasureAction.action_map_add]
  rw [height_bound_scaled_monomial, key _ (Ext.estimate_add_pairing_le h.toExt hy hz) (GaloisOrbits_4.supported_on_union hyI hzI), key y hy hyI,
    key z hz hzI] at hB'
  exact hB'

end ExtendedRiemannHypothesis_1.EquivariantResidueModel
