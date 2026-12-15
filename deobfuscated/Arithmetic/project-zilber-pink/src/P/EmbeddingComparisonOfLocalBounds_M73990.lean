module
public import P.PolarConeSmulAdd_M19620
public import P.WeightedFiberEstimate_M51880
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace com_125.Field
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem weighted_indices_prime_criterion {p : h.W.M.F} (hp : admissible_point p) (I : Finset prime_measure_index) : (FilteredNilpotentGenerators.extract_weighted_indices I).uniform_polynomial_criterion h.W p := by
  haveI := h.is_dense_of_hypotheses
  have h0 : supported_on_variables (∅ : Finset prime_measure_index) p := fun g _ _ _ => hp g
  have := h0.exists_common_exceptional_integer (W := h.W) (Finset.disjoint_empty_right I)
  simpa [FilteredNilpotentGenerators.uniform_polynomial_criterion, FilteredNilpotentGenerators.extract_weighted_indices] using this

theorem weighted_indices_uniform_criterion {I J : Finset prime_measure_index} (hIJ : Disjoint I J) {u : h.W.M.F} (hu : supported_on_variables J u) :
    (FilteredNilpotentGenerators.extract_weighted_indices I).uniform_polynomial_criterion h.W u := by
  haveI := h.is_dense_of_hypotheses
  have := hu.exists_common_exceptional_integer (W := h.W) hIJ
  simpa [FilteredNilpotentGenerators.uniform_polynomial_criterion, FilteredNilpotentGenerators.extract_weighted_indices] using this

theorem evaluation_of_supported_variables {I : Finset prime_measure_index} {u : h.W.M.F} (hu : supported_on_variables I u) : (FilteredNilpotentGenerators.extract_weighted_indices I).power_series_evaluation_condition u := by
  simpa [FilteredNilpotentGenerators.power_series_evaluation_condition, FilteredNilpotentGenerators.extract_weighted_indices] using hu

theorem weighted_indices_evaluation_locus (I : Finset prime_measure_index) :
    BoxCone {y : h.W.M.F | mem_polar_cone_1 y ∧ (FilteredNilpotentGenerators.extract_weighted_indices I).power_series_evaluation_condition y} := by
  have hc := (box_cone_and_is_closed (X := h.W.M.F) (FilteredNilpotentGenerators.extract_weighted_indices I)).1
  obtain ⟨_, hb, hs⟩ := h.polar_cone_smul_add
  refine ⟨?_, ?_, ?_⟩
  · simp only [Set.mem_setOf_eq]
    exact ⟨fun p _ => by simp, hc.zero⟩
  · intro c x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    exact ⟨hs c x hx.1, hc.smul c x hx.2⟩
  · intro x hx y hy
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    exact ⟨hb x y hx.1 hy.1, hc.box x hx.2 y hy.2⟩

theorem admissible_points_pairing_cone : AdditivePairingCone {y : h.W.M.F | admissible_point y} := by
  have hc := (isc_100 (X := h.W.M.F)).1
  refine ⟨hc.zero, hc.smul, hc.box, fun x _ y _ z hz => ?_⟩
  rw [matrix_family_pairing_comm, (h.admissible_translation_isometry z hz x y).1, matrix_family_pairing_comm x z, matrix_family_pairing_comm y z]

theorem kernel_projector_decomposition {I : Finset prime_measure_index} {x : h.W.M.F} (hx : supported_on_variables I x) :
    h.exists_nonzero_twisted_power_sum x ∈ {y : h.W.M.F | mem_polar_cone_1 y ∧ (FilteredNilpotentGenerators.extract_weighted_indices I).power_series_evaluation_condition y} ∧ admissible_point (exi_148 x) ∧ x = h.exists_nonzero_twisted_power_sum x ⊞₂ exi_148 x :=
  ⟨⟨(h.polar_projection_spec x).1, h.evaluation_of_supported_variables ((h.bounded_parameter_image x I (fun _ => (0 : ℕ))).1 hx)⟩,
    (h.kernel_projector_properties x x 0 1).1, (h.polar_projection_spec x).2.1⟩

theorem embedding_comparison_of_local_bounds (I J : Finset prime_measure_index) (hIJ : Disjoint I J) (x x' u u' : h.W.M.F) (hx : supported_on_variables I x)
    (hx' : supported_on_variables I x') (hu : supported_on_variables J u) (hu' : supported_on_variables J u') :
    (x ⊞₂ u) ⊞₂ (x' ⊞₂ u') = (x ⊞₂ x') ⊞₂ (u ⊞₂ u') ∧ matrix_family_bilinear_form x u = matrix_family_bilinear_form (exi_148 x) (exi_148 u) ∧
      matrix_family_bilinear_form (x ⊞₂ u) (x' ⊞₂ u') = matrix_family_bilinear_form x x' + matrix_family_bilinear_form u u' + matrix_family_bilinear_form (exi_148 x) (exi_148 u') + matrix_family_bilinear_form (exi_148 x') (exi_148 u) := by
  haveI := h.is_dense_of_hypotheses
  have hJI : Disjoint J I := hIJ.symm
  set integer_window := {y : h.W.M.F | mem_polar_cone_1 y ∧ (FilteredNilpotentGenerators.extract_weighted_indices I).power_series_evaluation_condition y}
  set h_le_4659 := {y : h.W.M.F | mem_polar_cone_1 y ∧ (FilteredNilpotentGenerators.extract_weighted_indices J).power_series_evaluation_condition y}
  have pre_100 : BoxCone integer_window := h.weighted_indices_evaluation_locus I
  have relation_idempotent_presentation : BoxCone h_le_4659 := h.weighted_indices_evaluation_locus J
  have local_polynomial : ∀ y ∈ integer_window, mem_polar_cone_1 y ∧ (FilteredNilpotentGenerators.extract_weighted_indices I).power_series_evaluation_condition y := fun y hy => hy
  have polynomial_expression_bound_neg_j : ∀ y ∈ h_le_4659, mem_polar_cone_1 y ∧ (FilteredNilpotentGenerators.extract_weighted_indices J).power_series_evaluation_condition y := fun y hy => hy
  obtain ⟨h_arg_11390, h_arg_10800, ex⟩ := h.kernel_projector_decomposition hx
  obtain ⟨h_arg_7390, h_arg_3985, ex'⟩ := h.kernel_projector_decomposition hx'
  obtain ⟨h_arg_8185, h_arg_113, map_partial_sum⟩ := h.kernel_projector_decomposition hu
  obtain ⟨h_arg_2974, h_arg_7572, h_loc_10464⟩ := h.kernel_projector_decomposition hu'
  set reindex_sum_matrix := h.exists_nonzero_twisted_power_sum x
  set h_loc_16218 := h.exists_nonzero_twisted_power_sum x'
  set exists_uniform_power_eq := h.exists_nonzero_twisted_power_sum u
  set h_loc_2625 := h.exists_nonzero_twisted_power_sum u'
  set base_bound_of_witness := exi_148 x
  set h_loc_6442 := exi_148 x'
  set pu := exi_148 u
  set pu' := exi_148 u'
  have h_loc_3268 := fun {p : h.W.M.F} (hp : admissible_point p) => h.weighted_indices_prime_criterion hp I
  have number_field_measure_constant := fun {p : h.W.M.F} (hp : admissible_point p) => h.weighted_indices_prime_criterion hp J
  have h_loc_1087 := (prime_support_closed_box_cone (W := h.W) (FilteredNilpotentGenerators.extract_weighted_indices I).I).1
  have h_loc_8451 := (prime_support_closed_box_cone (W := h.W) (FilteredNilpotentGenerators.extract_weighted_indices J).I).1
  have h_loc_18147 : ∀ y y' : h.W.M.F, (FilteredNilpotentGenerators.extract_weighted_indices I).uniform_polynomial_criterion h.W y → (FilteredNilpotentGenerators.extract_weighted_indices I).uniform_polynomial_criterion h.W y' →
      (FilteredNilpotentGenerators.extract_weighted_indices I).uniform_polynomial_criterion h.W (y ⊞₂ y') := by
    intro y y' hy hy'
    simp only [FilteredNilpotentGenerators.uniform_polynomial_criterion, FilteredNilpotentGenerators.extract_weighted_indices, inv_one, one_smul] at hy hy' ⊢
    exact h_loc_1087.box y hy y' hy'
  have h_loc_1080 : ∀ y y' : h.W.M.F, (FilteredNilpotentGenerators.extract_weighted_indices J).uniform_polynomial_criterion h.W y → (FilteredNilpotentGenerators.extract_weighted_indices J).uniform_polynomial_criterion h.W y' →
      (FilteredNilpotentGenerators.extract_weighted_indices J).uniform_polynomial_criterion h.W (y ⊞₂ y') := by
    intro y y' hy hy'
    simp only [FilteredNilpotentGenerators.uniform_polynomial_criterion, FilteredNilpotentGenerators.extract_weighted_indices, inv_one, one_smul] at hy hy' ⊢
    exact h_loc_8451.box y hy y' hy'
  have h_loc_11538 := h.weighted_indices_uniform_criterion hIJ hu
  have h_loc_24797 := h.weighted_indices_uniform_criterion hIJ hu'
  have F := h.admissible_points_pairing_cone
  have h_loc_1425 : ∀ a b : h.W.M.F, admissible_point a → admissible_point b → admissible_point (a ⊞₂ b) := fun a b ha hb =>
    (isc_100 (X := h.W.M.F)).1.box a ha b hb
  have A1 : x ⊞₂ u = reindex_sum_matrix ⊞₂ (base_bound_of_witness ⊞₂ u) := by
    rw [(dist_translate_and_assoc h_arg_11390.1 h_arg_11390.2 (h_loc_3268 h_arg_10800) h_loc_11538).2, ← ex]
  have A2 : x' ⊞₂ u' = h_loc_16218 ⊞₂ (h_loc_6442 ⊞₂ u') := by
    rw [(dist_translate_and_assoc h_arg_7390.1 h_arg_7390.2 (h_loc_3268 h_arg_3985) h_loc_24797).2, ← ex']
  have B := dist_sum_sq_eq_of_box_cone pre_100 local_polynomial h_arg_11390 h_arg_7390 (h_loc_18147 _ _ (h_loc_3268 h_arg_10800) h_loc_11538) (h_loc_18147 _ _ (h_loc_3268 h_arg_3985) h_loc_24797)
  rw [← A1, ← A2] at B
  have C := dist_sum_sq_eq_of_box_cone pre_100 local_polynomial h_arg_11390 h_arg_7390 (h_loc_3268 h_arg_10800) (h_loc_3268 h_arg_3985)
  rw [← ex, ← ex'] at C
  have D1 : base_bound_of_witness ⊞₂ u = exists_uniform_power_eq ⊞₂ (pu ⊞₂ base_bound_of_witness) := by
    rw [(dist_translate_and_assoc h_arg_8185.1 h_arg_8185.2 (number_field_measure_constant h_arg_113) (number_field_measure_constant h_arg_10800)).2, ← map_partial_sum, binary_sum_comm]
  have D2 : h_loc_6442 ⊞₂ u' = h_loc_2625 ⊞₂ (pu' ⊞₂ h_loc_6442) := by
    rw [(dist_translate_and_assoc h_arg_2974.1 h_arg_2974.2 (number_field_measure_constant h_arg_7572) (number_field_measure_constant h_arg_3985)).2, ← h_loc_10464, binary_sum_comm]
  have D := dist_sum_sq_eq_of_box_cone relation_idempotent_presentation polynomial_expression_bound_neg_j h_arg_8185 h_arg_2974 (number_field_measure_constant (h_loc_1425 _ _ h_arg_113 h_arg_10800)) (number_field_measure_constant (h_loc_1425 _ _ h_arg_7572 h_arg_3985))
  rw [← D1, ← D2] at D
  have E := dist_sum_sq_eq_of_box_cone relation_idempotent_presentation polynomial_expression_bound_neg_j h_arg_8185 h_arg_2974 (number_field_measure_constant h_arg_113) (number_field_measure_constant h_arg_7572)
  rw [← map_partial_sum, ← h_loc_10464] at E
  have h_loc_1983 : matrix_family_bilinear_form (pu ⊞₂ base_bound_of_witness) (pu' ⊞₂ h_loc_6442) = matrix_family_bilinear_form pu pu' + matrix_family_bilinear_form pu h_loc_6442 + (matrix_family_bilinear_form base_bound_of_witness pu' + matrix_family_bilinear_form base_bound_of_witness h_loc_6442) := by
    rw [F.add _ h_arg_7572 _ h_arg_3985 _ (h_loc_1425 _ _ h_arg_113 h_arg_10800), matrix_family_pairing_comm (pu ⊞₂ base_bound_of_witness) pu', matrix_family_pairing_comm (pu ⊞₂ base_bound_of_witness) h_loc_6442,
      F.add _ h_arg_113 _ h_arg_10800 _ h_arg_7572, F.add _ h_arg_113 _ h_arg_10800 _ h_arg_3985, matrix_family_pairing_comm pu' pu, matrix_family_pairing_comm pu' base_bound_of_witness,
      matrix_family_pairing_comm h_loc_6442 pu, matrix_family_pairing_comm h_loc_6442 base_bound_of_witness]
    ring
  have h_loc_8401 : (pu ⊞₂ base_bound_of_witness) ⊞₂ (pu' ⊞₂ h_loc_6442) = (pu ⊞₂ pu') ⊞₂ (base_bound_of_witness ⊞₂ h_loc_6442) := by
    rw [AdditivePairingCone.indep_pair_reassoc F h_arg_113 h_arg_10800 (h_loc_1425 _ _ h_arg_7572 h_arg_3985), ← AdditivePairingCone.indep_pair_reassoc F h_arg_10800 h_arg_7572 h_arg_3985,
      binary_sum_comm base_bound_of_witness pu', AdditivePairingCone.indep_pair_reassoc F h_arg_7572 h_arg_10800 h_arg_3985, ← AdditivePairingCone.indep_pair_reassoc F h_arg_113 h_arg_7572 (h_loc_1425 _ _ h_arg_10800 h_arg_3985)]
  refine ⟨?_, ?_, ?_⟩
  ·
    have h_loc_20376 := pre_100.box _ h_arg_11390 _ h_arg_7390
    have h_loc_17999 := relation_idempotent_presentation.box _ h_arg_8185 _ h_arg_2974
    rw [B.2.2, C.2.2, (dist_translate_and_assoc h_loc_20376.1 h_loc_20376.2 (h_loc_3268 (h_loc_1425 _ _ h_arg_10800 h_arg_3985))
        (h_loc_18147 _ _ h_loc_11538 h_loc_24797)).2.symm]
    congr 1
    rw [D.2.2, h_loc_8401, binary_sum_comm (base_bound_of_witness ⊞₂ h_loc_6442), E.2.2,
      (dist_translate_and_assoc h_loc_17999.1 h_loc_17999.2 (number_field_measure_constant (h_loc_1425 _ _ h_arg_113 h_arg_7572)) (number_field_measure_constant (h_loc_1425 _ _ h_arg_10800 h_arg_3985))).2]
  ·
    have evr_100 := (dist_sum_sq_eq_of_box_cone pre_100 local_polynomial h_arg_11390 pre_100.zero (h_loc_3268 h_arg_10800) h_loc_11538).2.1
    rw [← ex, zero_box_add_1, bilinear_form_zero_right, zero_add] at evr_100
    have blm_100 := (dist_sum_sq_eq_of_box_cone relation_idempotent_presentation polynomial_expression_bound_neg_j h_arg_8185 relation_idempotent_presentation.zero (number_field_measure_constant h_arg_113) (number_field_measure_constant h_arg_10800)).2.1
    rw [← map_partial_sum, zero_box_add_1, bilinear_form_zero_right, zero_add] at blm_100
    rw [evr_100, matrix_family_pairing_comm base_bound_of_witness u, blm_100, matrix_family_pairing_comm pu base_bound_of_witness]
  ·
    rw [B.2.1, D.2.1, h_loc_1983, C.2.1, E.2.1, matrix_family_pairing_comm h_loc_6442 pu]
    ring

end Ext

end com_125.Field
