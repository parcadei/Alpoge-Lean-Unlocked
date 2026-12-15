module

public import P.ResidueDerivationData_M44821
public import P.MatrixFamilyPairingComm_M10674
public import P.DisjointAverageNormDistBounds_M28661
public import P.PairingSingletonEqIntegral_M94734
public import P.EmbeddingComparisonOfLocalBounds_M73990

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100.valuation_extension_property_5

open Ari_102 Ari_102.MetricCone Ari_102.PrimeLocalAnalysis com_125.Field ExtendedRiemannHypothesis_1.Sub_100 ExtendedRiemannHypothesis_1.Sub_100.Closed_1
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem abs_pairing_le_projector_mul (h : Ext L) {I J : Finset prime_measure_index} {y z : h.W.M.F} (hy : supported_on_variables I y)
    (blo_104 : uniform_number_field_property_2 J) (hz : supported_on_variables J z) : |matrix_family_bilinear_form ((sum_index_at h).φ y) z| ≤ isi_100 (exi_148 y) * isi_100 z := by
  haveI := h.is_dense_of_hypotheses
  obtain ⟨g, hg⟩ := exists_action_on_supported_elements (extension_finite_condition h) I
  have hc : (sum_index_at h).φ y = g • y := hg y hy
  have h_loc_9472 : supported_on_variables (I.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff 0)) ((sum_index_at h).φ y) := supported_on_initial_variables (extension_finite_condition h) hy
  have hd : Disjoint (I.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff 0)) J := by
    rw [Finset.disjoint_left]
    intro n hn hn'
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
    exact blo_104 _ hn' m rfl
  have hip := (h.embedding_comparison_of_local_bounds _ _ hd _ _ _ _ h_loc_9472 h_loc_9472 hz hz).2.1
  rw [hip, hc, (kernel_projector_smul g y).1]
  calc |matrix_family_bilinear_form (exi_148 y) (exi_148 z)| ≤ isi_100 (exi_148 y) * isi_100 (exi_148 z) := MetricCone.abs_bilinear_form_le_1 _ _
    _ ≤ isi_100 (exi_148 y) * isi_100 z :=
      mul_le_mul_of_nonneg_left (SiegelGeneratorStep.projection_norm_mono (isc_100 (X := h.W.M.F)).1 (isc_100 (X := h.W.M.F)).2 z)
        dist_nonneg

theorem kernel_projector_zero_integral (h : Ext L) : isi_100 (exi_148 (0 : h.W.M.F)) = 0 :=
  le_antisymm ((SiegelGeneratorStep.projection_norm_mono (isc_100 (X := h.W.M.F)).1 (isc_100 (X := h.W.M.F)).2 0).trans
    (le_of_eq (dist_self _))) dist_nonneg

end ExtendedRiemannHypothesis_1.Sub_100.valuation_extension_property_5
