module

public import P.ExtensionFiniteCondition_M04222
public import P.ExistsMapOfAevalEqZeroIff_M02714
public import P.EmbeddingComparisonOfLocalBounds_M73990
public import P.GeneratedSublatticeMono_M12969

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100.SubmoduleTransport

open Ari_102 Ari_102.MetricCone Ari_102.PrimeLocalAnalysis com_125.Field ExtendedRiemannHypothesis_1.Sub_100

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem projector_value_le_add_dist (h : Ext L) (z : h.W.M.F) : isi_100 (exi_148 z) ≤ isi_100 z := by
  obtain ⟨-, hip, -⟩ := closed_cone_projection_spec (isc_100 (X := h.W.M.F)).1 (isc_100 (X := h.W.M.F)).2 z
  have h_loc_20412 : matrix_family_bilinear_form z (exi_148 z) = isi_100 (exi_148 z) ^ 2 := hip
  have h1 := (abs_le.1 (abs_bilinear_form_le_1 z (exi_148 z))).2
  have ha : 0 ≤ isi_100 (exi_148 z) := dist_nonneg
  have hb : 0 ≤ isi_100 z := dist_nonneg
  nlinarith

theorem disjoint_initial_term_images {I J : Finset prime_measure_index} (blo_104 : uniform_number_field_property_2 J) : Disjoint (I.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff 0)) J := by
  rw [Finset.disjoint_left]
  intro n hn h_mem_733
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
  exact blo_104 _ h_mem_733 m rfl

theorem kernel_projector_pairing (h : Ext L) {I J : Finset prime_measure_index} (blo_104 : uniform_number_field_property_2 J) {y z : h.W.M.F}
    (hy : supported_on_variables I y) (hz : supported_on_variables J z) :
    matrix_family_bilinear_form ((sum_index_at h).φ y) z = matrix_family_bilinear_form (exi_148 y) (exi_148 z) := by
  obtain ⟨g, hg⟩ := (sum_index_at h).spec I
  have hc : supported_on_variables (I.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff 0)) ((sum_index_at h).φ y) := supported_on_initial_variables (extension_finite_condition h) hy
  rw [(h.embedding_comparison_of_local_bounds _ J (disjoint_initial_term_images blo_104) _ _ z z hc hc hz hz).2.1, hg y hy, (kernel_projector_smul g y).1]

theorem mem_closure_admissible (h : Ext L) (y : h.W.M.F) : y ∈ closure {y : h.W.M.F | is_admissible_point y} := by
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨I, y', hd, -, hw⟩ := ContinuousGaloisActions.step_mem_configuration_lattice h y hε
  exact ⟨y', ⟨I, residue_model_supported_on_variables fun t => Fin_101.mem_divisor_data_of_generated (hw t)⟩, hd⟩

theorem indexed_pairing_lower_bound (h : Ext L) {z : h.W.M.F} {J : Finset prime_measure_index} (blo_104 : uniform_number_field_property_2 J) (hzJ : supported_on_variables J z)
    (y : h.W.M.F) : -(isi_100 (exi_148 y) * isi_100 z) ≤ matrix_family_bilinear_form ((sum_index_at h).φ y) z := by
  have h1 : Continuous (sum_index_at h).φ := (Fin_101.isometry_cone_map (exists_computable_bound (extension_finite_condition h))
    (fun A => computable_bound_measure_preserving (extension_finite_condition h) Unit A)).continuous
  have h2 : Continuous (exi_148 : h.W.M.F → h.W.M.F) :=
    (Had_100.lipschitz_with_proj ((isc_100 (X := h.W.M.F)).1.clo_100 (isc_100 (X := h.W.M.F)).2)).continuous
  have hcont : Continuous fun y : h.W.M.F => matrix_family_bilinear_form ((sum_index_at h).φ y) z + isi_100 (exi_148 y) * isi_100 z :=
    (continuous_bilinear_form_1.comp (h1.prodMk continuous_const)).add
      ((continuous_dist.comp (h2.prodMk continuous_const)).mul continuous_const)
  have hclosed : IsClosed {y : h.W.M.F | 0 ≤ matrix_family_bilinear_form ((sum_index_at h).φ y) z + isi_100 (exi_148 y) * isi_100 z} :=
    isClosed_le continuous_const hcont
  have hsub : {y : h.W.M.F | is_admissible_point y} ⊆
      {y : h.W.M.F | 0 ≤ matrix_family_bilinear_form ((sum_index_at h).φ y) z + isi_100 (exi_148 y) * isi_100 z} := by
    rintro y ⟨I, hI⟩
    simp only [Set.mem_ofPred_eq]
    rw [kernel_projector_pairing h blo_104 hI hzJ]
    have e1 := (abs_le.1 (abs_bilinear_form_le_1 (exi_148 y) (exi_148 z))).1
    have e2 := projector_value_le_add_dist h z
    have spe_100 : 0 ≤ isi_100 (exi_148 y) := dist_nonneg
    nlinarith
  have := closure_minimal hsub hclosed (mem_closure_admissible h y)
  simp only [Set.mem_ofPred_eq] at this
  linarith

end ExtendedRiemannHypothesis_1.Sub_100.SubmoduleTransport
