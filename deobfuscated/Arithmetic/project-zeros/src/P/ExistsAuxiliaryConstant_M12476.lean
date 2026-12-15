module

public import P.WeightParitySmul_M40236
import P.ExistsMaximalIdealOfValuation_M25131
import P.EmbeddingComparisonOfLocalBounds_M73990
import P.PolarConeSmulAdd_M19620
import P.ScaleRadiusOneIff_M73340
import P.DisjointAverageNormDistBounds_M28661
import P.ExistsLipschitzRemainder_M12605
import P.MatrixFamilyPairingComm_M10674

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantResidueModel.ArchimedeanPlace
open Ari_102 MetricCone Had_100 PrimeLocalAnalysis com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ExtensionFamilies

theorem scale_radius_preserved (h : Ext L) (g : configuration_permutation_subgroup prime_measure_index) {y : h.W.M.F} {δ R : ℝ} (hy : scale_radius_condition_1 y δ R) :
    scale_radius_condition_1 (h.W.aeval_preserves_congruence g y) δ R := by
  obtain ⟨h1, h2, h3⟩ := hy
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [NormalizedMeasureAction.action_step, NormalizedMeasureAction.action_step, ← h1 a]
  · rw [NormalizedMeasureAction.action_step, h2]; simp
  · rw [NormalizedMeasureAction.action_step, h3 a ha]; simp

theorem supported_on_union {h : Ext L} {I : Finset prime_measure_index} {y z : h.W.M.F} (hy : supported_on_variables I y) (hz : supported_on_variables I z) :
    supported_on_variables I (y ⊞₂ z) := by
  intro g I' hg hd
  have e := hy g I' hg hd
  have e' := hz g I' hg hd
  rw [NormalizedMeasureAction.smul_eq_left_mul_matrix] at e e' ⊢
  rw [NormalizedMeasureAction.action_map_add, e, e']

def finite_place_section {h : MaskedCoefficientBounds L} {c : LocallyPermutationInducedMap h.toExt} (S : ∀ p : PadicComplexValuation L, EquivariantResidueModel h c p) (s : Finset (PadicComplexValuation L)) : ResidueModelSection S :=
  ⟨s, fun _ => ProjectiveKobayashiChain.o, fun p => (S p).exists_alg_closed_valuation_extension.map_origin_eq_zero⟩

theorem finite_place_section_apply {h : MaskedCoefficientBounds L} {c : LocallyPermutationInducedMap h.toExt} (S : ∀ p : PadicComplexValuation L, EquivariantResidueModel h c p) (s : Finset (PadicComplexValuation L))
    (y : h.W.M.F) : (finite_place_section S s).LieDirectSumDecomposition y = finite_place_sum S s y := by
  simp only [ResidueModelSection.LieDirectSumDecomposition, finite_place_sum, finite_place_section]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  have e : (S p).b y ProjectiveKobayashiChain.o = 0 := (S p).exists_alg_closed_valuation_extension.base_value_eq_zero y
  rw [e, add_zero]

end ExtensionFamilies

theorem exists_auxiliary_constant {h : MaskedCoefficientBounds L} {extension_set_of_finset : ℝ} (hB : h.measure_bound_condition extension_set_of_finset) {c : LocallyPermutationInducedMap h.toExt} (S : ∀ p : PadicComplexValuation L, EquivariantResidueModel h c p)
    (s : Finset (PadicComplexValuation L)) {w : h.W.M.F} {I : Finset prime_measure_index} {δ r : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r)
    (hw : h.type_a_weight_parity_condition w) (hI : supported_on_variables I w) (hM : scale_radius_condition_1 w δ r) :
    ∃ (w' : h.W.M.F) (I' : Finset prime_measure_index), h.type_a_weight_parity_condition w' ∧ supported_on_variables I' w' ∧ scale_radius_condition_1 w' δ (2 * r) ∧
      finite_place_sum S s w' ≤ 2 * finite_place_sum S s w + extension_set_of_finset * r * Real.log (2 * r / δ) ∧
      isi_100 (exi_148 w') ≤ 2 * isi_100 (exi_148 w) ∧ isi_100 w' ^ 2 ≤ 2 * isi_100 w ^ 2 + 2 * isi_100 (exi_148 w) ^ 2 := by
  classical
  obtain ⟨g, I₂, hI₂, hex⟩ := exists_disjoint_translate I I
  have hud : g • w = h.W.aeval_preserves_congruence g w := NormalizedMeasureAction.smul_eq_left_mul_matrix h.W g w
  have huF : h.type_a_weight_parity_condition (g • w) := hud ▸ h.toExt.finite_chart_images g hw
  have h_mem_1160 : scale_radius_condition_1 (g • w) δ r := hud ▸ ExtensionFamilies.scale_radius_preserved h.toExt g hM
  have h_mem_1432 : supported_on_variables I₂ (g • w) := by
    have e := supported_on_variables.exists_coordinate_basis_extension (I := ∅) (by simpa using hI) hex (by simp)
    simpa using e
  have h_loc_2131 : Disjoint I I₂ := (hI₂.mono_right Finset.subset_union_left).symm
  have hpu : exi_148 (g • w) = exi_148 w := (h.toExt.kernel_projector_properties w w 0 g).2.2.2
  refine ⟨w ⊞₂ g • w, I ∪ I₂, h.toExt.estimate_add_pairing_le hw huF, ?_, ?_, ?_, ?_, ?_⟩
  · exact ExtensionFamilies.supported_on_union (hI.mono Finset.subset_union_left) (h_mem_1432.mono Finset.subset_union_right)
  · rw [two_mul]
    exact scale_radius_condition_1.box hδ hM h_mem_1160
  · have height_bound_scaled_monomial := EquivariantResidueModel.section_radius_estimate (ExtensionFamilies.finite_place_section S s) hB hδ hδr hw huF hM h_mem_1160
    rw [ExtensionFamilies.finite_place_section_apply, ExtensionFamilies.finite_place_section_apply, ExtensionFamilies.finite_place_section_apply] at height_bound_scaled_monomial
    have hh : h.height_1 (g • w) = h.height_1 w := by rw [hud]; exact h.toExt.height_invariant_of_parity g hw
    have hu : finite_place_sum S s (g • w) = finite_place_sum S s w := by
      simp only [finite_place_sum, hh, (S _).exceptional_integer_smul]
    linarith
  · rw [(h.toExt.kernel_projector_properties w (g • w) 1 g).2.1, hpu]
    have e := norm_add_sq_1 (exi_148 w) (exi_148 w)
    rw [pairing_self_eq_norm_sq] at e
    nlinarith [matrix_norm_nonneg (exi_148 w ⊞₂ exi_148 w), matrix_norm_nonneg (exi_148 w)]
  · have height_bound_prod := h.toExt.embedding_comparison_of_local_bounds I I₂ h_loc_2131 w w (g • w) (g • w) hI hI h_mem_1432 h_mem_1432
    have h_loc_6260 : isi_100 (g • w) ^ 2 = isi_100 w ^ 2 := by
      rw [← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, hud, NormalizedMeasureAction.pairing_permutation_invariant]
    have hip : matrix_family_bilinear_form w (g • w) = isi_100 (exi_148 w) ^ 2 := by rw [height_bound_prod.2.1, hpu, pairing_self_eq_norm_sq]
    rw [norm_add_sq_1, h_loc_6260, hip]
    linarith

end ExtendedRiemannHypothesis_1.EquivariantResidueModel.ArchimedeanPlace
