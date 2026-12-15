module

public import P.SiegelUniformizationCompEquiv_M13429

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.FiniteAverages
open MetricCone Had_100
variable {K : Type} [Field K] {W : NormalizedMeasureAction K} [W.IsDense] {Γ : Type} [Fintype Γ] [AddCommGroup Γ]

theorem exists_complement_of_equivariant {a c : (characteristic_locus → Γ) → W.M.F} (ha : EquivariantFiltrationAssignment a) (hc : EquivariantFiltrationAssignment c) (flat : Le c c)
    (compl : ∀ E, siegel_uniformization_1 E → a E ⊞₂ c E = witt_lift_matrix_condition W E) {E E' : characteristic_locus → Γ} (hE : siegel_uniformization_1 (exi_114 E E')) :
    ∃ a', a E' ⊞₂ a' = 0 ∧ (∀ v, bou_100 E v → MetricCone.HomogeneousEliminationData (a E') a' v) ∧
      (∀ x, bou_100 E' x → mem_polar_cone_1 x → matrix_family_bilinear_form x (witt_lift_matrix_condition W E') ≤ matrix_family_bilinear_form x (a E') + matrix_family_bilinear_form x (c E') → MetricCone.HomogeneousEliminationData (a E') a' x) ∧
      ∀ b, bou_100 (fun ω => E ω + E' ω) b → mem_polar_cone_1 b →
        matrix_family_bilinear_form b (witt_lift_matrix_condition W fun ω => E ω + E' ω) ≤ matrix_family_bilinear_form b (c fun ω => E ω + E' ω) → MetricCone.HomogeneousEliminationData (a E') a' b := by
  obtain ⟨Z, -, int_109⟩ := exists_independent_subset_rank_bound Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.periodic_relation_of_coefficients int_109.symm
  have u₁ := siegel_uniformization_fst_of_prod_1 hE
  have finite_index_system_data := uniformization_right hE
  have ind := indep_of_joint_uniformization hE
  have h_loc_11677 := indep_of_joint_uniformization (uniformization_add_left hE)
  have ind₂ := indep_of_joint_uniformization (siegel_uniformization_sum_transfer hE)
  have u₃ := uniformization_right (uniformization_add_left hE)
  have h_loc_3098 : ∀ v : W.M.F, bou_100 E v → B.power_series_evaluation_condition v := fun v wed_100 =>
    (wed_100.mono (Z' := exi_114 E E') fun _ _ e => congrArg Prod.fst e).on hB.ge
  have h_loc_11235 : ∀ v : W.M.F, bou_100 E' v → B.power_series_evaluation_condition v := fun v wed_100 =>
    (wed_100.mono (Z' := exi_114 E E') fun _ _ e => congrArg Prod.snd e).on hB.ge
  have h_loc_22367 : ∀ v : W.M.F, bou_100 (fun ω => E ω + E' ω) v → B.power_series_evaluation_condition v := fun v wed_100 =>
    (wed_100.mono (Z' := exi_114 E E') fun _ _ e => congrArg (fun z : Γ × Γ => z.1 + z.2) e).on hB.ge
  have F₁ := bounded_parameter_set_of_loc (W := W) u₁.1
  have F₂ := bounded_parameter_set_of_loc (W := W) finite_index_system_data.1
  have top : B.top W = witt_lift_matrix_condition W E ⊞₂ witt_lift_matrix_condition W E' := hB.top.trans (independent_sum_and_orthogonality ind).1
  have sum : a E' ⊞₂ (witt_lift_matrix_condition W E ⊞₂ c E') = B.top W := by
    rw [binary_sum_comm (a E'), ← (indep_dist_and_assoc ind (mem_polar_cone_of_local u₁.1) F₁ (hc.eqv.exists_base_coordinates_of_galois_stable_line finite_index_system_data) (ha.eqv.exists_base_coordinates_of_galois_stable_line finite_index_system_data)).2,
      binary_sum_comm (c E'), compl E' finite_index_system_data, top]
  obtain ⟨adj_100, -, -, the_104⟩ := power_series_map_of_derivations ⟨ha.preserved_under_nonneg_shift _ finite_index_system_data, h_loc_11235 _ (ha.eqv.exists_base_coordinates_of_galois_stable_line finite_index_system_data)⟩
    ⟨(indep_sum_polar_properties ind (mem_polar_cone_of_local u₁.1) F₁ (hc.eqv.exists_base_coordinates_of_galois_stable_line finite_index_system_data)).2 (hc.preserved_under_nonneg_shift _ finite_index_system_data),
      (box_cone_and_is_closed B).1.box _ (h_loc_3098 _ F₁) _ (h_loc_11235 _ (hc.eqv.exists_base_coordinates_of_galois_stable_line finite_index_system_data))⟩ sum
  have par : ∀ u, B.power_series_evaluation_condition u → matrix_family_bilinear_form u (witt_lift_matrix_condition W E ⊞₂ witt_lift_matrix_condition W E') ≤ matrix_family_bilinear_form u (a E') + matrix_family_bilinear_form u (witt_lift_matrix_condition W E ⊞₂ c E') →
      MetricCone.HomogeneousEliminationData (a E') ((witt_lift_matrix_condition W E ⊞₂ c E') ⊞₂ B.exi_106 W) u := fun u hu h =>
    (adj_100.filtration_split_iff u).1 ((the_104 u hu).2 (top ▸ h))
  refine ⟨_, adj_100, fun v wed_100 => par v (h_loc_3098 v wed_100) ?_, fun x hx hN h => par x (h_loc_11235 x hx) ?_,
    fun b hb hN h => par b (h_loc_22367 b hb) ?_⟩
  · rw [binary_sum_comm (witt_lift_matrix_condition W E), binary_sum_comm (witt_lift_matrix_condition W E), matrix_family_pairing_comm v, matrix_family_pairing_comm v, matrix_family_pairing_comm v,
      bilinear_form_sum_eq_right ind.symm (mem_polar_cone_of_local finite_index_system_data.1) F₂ F₁ wed_100, bilinear_form_sum_eq_right ind.symm (hc.preserved_under_nonneg_shift _ finite_index_system_data) (hc.eqv.exists_base_coordinates_of_galois_stable_line finite_index_system_data) F₁ wed_100,
      bilinear_form_eq_zero_of_indep ind.symm (ha.preserved_under_nonneg_shift _ finite_index_system_data) (ha.eqv.exists_base_coordinates_of_galois_stable_line finite_index_system_data) wed_100, zero_add]
  · rwa [matrix_family_pairing_comm x (_ ⊞₂ _), matrix_family_pairing_comm x (_ ⊞₂ _), bilinear_form_sum_eq_right ind (mem_polar_cone_of_local u₁.1) F₁ F₂ hx,
      bilinear_form_sum_eq_right ind (mem_polar_cone_of_local u₁.1) F₁ (hc.eqv.exists_base_coordinates_of_galois_stable_line finite_index_system_data) hx, matrix_family_pairing_comm _ x, matrix_family_pairing_comm _ x]
  · have filtration_estimate_of_indep : witt_lift_matrix_condition W E ⊞₂ c E' = ((c fun ω => E ω + E' ω) ⊞₂ c E') ⊞₂ a E := by
      rw [flat E E' hE, ← compl E u₁, binary_sum_comm (a E), binary_sum_comm _ (c E'), binary_sum_comm _ (c E'),
        (indep_dist_and_assoc ind.symm (hc.preserved_under_nonneg_shift _ finite_index_system_data) (hc.eqv.exists_base_coordinates_of_galois_stable_line finite_index_system_data) (hc.eqv.exists_base_coordinates_of_galois_stable_line u₁) (ha.eqv.exists_base_coordinates_of_galois_stable_line u₁)).2]
    have h₁ := pairing_box_add_of_opposite b ((c fun ω => E ω + E' ω) ⊞₂ c E') (a E)
    have h₂ := pairing_box_add_of_opposite b (c fun ω => E ω + E' ω) (c E')
    rw [bilinear_form_eq_zero_of_indep h_loc_11677.symm hN hb (ha.eqv.exists_base_coordinates_of_galois_stable_line u₁)] at h₁
    rw [bilinear_form_eq_zero_of_indep ind₂.symm hN hb (hc.eqv.exists_base_coordinates_of_galois_stable_line finite_index_system_data)] at h₂
    rw [← valuation_matrix_le_self E E' hE, binary_sum_comm, matrix_family_pairing_comm, bilinear_form_sum_eq_right ind₂ (mem_polar_cone_of_local finite_index_system_data.1) F₂ (bounded_parameter_set_of_loc u₃.1) hb, matrix_family_pairing_comm, filtration_estimate_of_indep,
      bilinear_form_eq_zero_of_indep ind₂.symm hN hb (ha.eqv.exists_base_coordinates_of_galois_stable_line finite_index_system_data)]
    linarith

theorem equivariant_order_comparison {a c x b : (characteristic_locus → Γ) → W.M.F} (ha : EquivariantFiltrationAssignment a) (hc : EquivariantFiltrationAssignment c) (hx : EquivariantFiltrationAssignment x) (hb : EquivariantFiltrationAssignment b)
    (hxb : EquivariantFiltrationAssignment fun E => x E ⊞₂ b E) (flat : Le c c) (h_arg_13666 : Le x x) (le : Le x fun E => x E ⊞₂ b E)
    (neg : ∀ E, siegel_uniformization_1 E → x (fun ω => -E ω) = x E) (compl : ∀ E, siegel_uniformization_1 E → a E ⊞₂ c E = witt_lift_matrix_condition W E)
    (add : ∀ E, siegel_uniformization_1 E → matrix_family_bilinear_form (x E) (witt_lift_matrix_condition W E) ≤ matrix_family_bilinear_form (x E) (a E) + matrix_family_bilinear_form (x E) (c E))
    (disjoint_span_image_1 : ∀ E, siegel_uniformization_1 E → matrix_family_bilinear_form (b E) (witt_lift_matrix_condition W E) ≤ matrix_family_bilinear_form (b E) (c E)) (ϱ : ℝ≥0) {E E' : characteristic_locus → Γ} (hE : siegel_uniformization_1 (exi_114 E E')) :
    filtration_level_condition_bounded_filtration_map E ((x E' ⊞₂ ϱ • a E') ⊞₂ ((x fun ω => E ω + E' ω) ⊞₂ b fun ω => E ω + E' ω)) = x E := by
  obtain ⟨a', adj_100, h_arg_13132, h_arg_3402, h_arg_6129⟩ := exists_complement_of_equivariant ha hc flat compl hE
  have u₁ := siegel_uniformization_fst_of_prod_1 hE
  have finite_index_system_data := uniformization_right hE
  have h_loc_11677 := indep_of_joint_uniformization (uniformization_add_left hE)
  have ind₂ := indep_of_joint_uniformization (siegel_uniformization_sum_transfer hE)
  have u₃ := uniformization_right (uniformization_add_left hE)
  set S : characteristic_locus → Γ := fun ω => E ω + E' ω with hS
  have fixed_of_frobenius_valuation := (box_cone_and_is_closed_of_bounded_parameters (X := W.M.F) E').1.smul ϱ _ (ha.eqv.exists_base_coordinates_of_galois_stable_line finite_index_system_data)
  have split : (x E' ⊞₂ ϱ • a E') ⊞₂ (x S ⊞₂ b S) = (x E' ⊞₂ (x S ⊞₂ b S)) ⊞₂ ϱ • a E' := by
    rw [binary_sum_comm, (indep_dist_and_assoc ind₂.symm (hxb.preserved_under_nonneg_shift _ u₃) (hxb.eqv.exists_base_coordinates_of_galois_stable_line u₃) (hx.eqv.exists_base_coordinates_of_galois_stable_line finite_index_system_data) fixed_of_frobenius_valuation).2, binary_sum_comm _ (x E')]
  have local_derivation_defect_le : MetricCone.HomogeneousEliminationData (a E') a' (x E' ⊞₂ (x S ⊞₂ b S)) := by
    rw [(indep_dist_and_assoc ind₂ (hx.preserved_under_nonneg_shift _ finite_index_system_data) (hx.eqv.exists_base_coordinates_of_galois_stable_line finite_index_system_data) (hx.eqv.exists_base_coordinates_of_galois_stable_line u₃) (hb.eqv.exists_base_coordinates_of_galois_stable_line u₃)).2, binary_sum_comm (x E'),
      h_arg_13666 E E' hE]
    exact MetricCone.HomogeneousEliminationData.box adj_100
      (MetricCone.HomogeneousEliminationData.box adj_100 (h_arg_13132 _ (hx.eqv.exists_base_coordinates_of_galois_stable_line u₁)) (h_arg_3402 _ (hx.eqv.exists_base_coordinates_of_galois_stable_line finite_index_system_data) (hx.preserved_under_nonneg_shift _ finite_index_system_data) (add _ finite_index_system_data)))
      (h_arg_6129 _ (hb.eqv.exists_base_coordinates_of_galois_stable_line u₃) (hb.preserved_under_nonneg_shift _ u₃) (disjoint_span_image_1 _ u₃))
  have shift : x E' ⊞₂ (x S ⊞₂ b S) = x E ⊞₂ (x S ⊞₂ b S) := by
    have := le (fun ω => -E ω) S (siegel_uniformization_comp_equiv (uniformization_add_left hE) ((Equiv.neg Γ).prodCongr (Equiv.refl Γ)))
    simpa only [hS, neg_add_cancel_left, neg E u₁] using this
  have cone := box_cone_and_is_closed_of_bounded_parameters (X := W.M.F) E
  rw [filtration_level_condition_bounded_filtration_map, projection_eq_of_pairings_eq cone.1 cone.2 (z' := x E) fun v wed_100 => ?_]
  · exact pro_108 (cone.1.clo_100 cone.2) (hx.eqv.exists_base_coordinates_of_galois_stable_line u₁)
  · rw [split, matrix_family_pairing_comm, MetricCone.HomogeneousEliminationData.pairing_box_add_of_opposite (compatible_pair_smul_1 adj_100 ϱ) (local_derivation_defect_le.bilinear_rat_smul_left ϱ) ((h_arg_13132 v wed_100).bilinear_rat_smul_left ϱ), shift,
      matrix_family_pairing_comm v, matrix_family_pairing_comm v, bilinear_form_eq_zero_of_indep (indep_of_joint_uniformization hE).symm ((ha.preserved_under_nonneg_shift _ finite_index_system_data).smul ϱ) fixed_of_frobenius_valuation wed_100, add_zero, binary_sum_comm,
      bilinear_form_sum_eq_right h_loc_11677.symm (hxb.preserved_under_nonneg_shift _ u₃) (hxb.eqv.exists_base_coordinates_of_galois_stable_line u₃) (hx.eqv.exists_base_coordinates_of_galois_stable_line u₁) wed_100]

end Ari_102.PrimeLocalAnalysis.FiniteAverages
