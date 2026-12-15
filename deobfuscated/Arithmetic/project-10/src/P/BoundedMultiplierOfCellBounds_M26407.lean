module

public import P.DistLeOfObservableFamilyClose_M80661
import P.EventuallyNormSubFderivLeSecondVariabl_M36795
import P.FiniteCoordinateProjectionDependsOn_M61418

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
variable {K : Type} [Field K] (W : NormalizedMeasureAction K) {Γ Δ Θ : Type}

open Classical in
def mat_100 (θ : ℝ≥0) (u : W.M.F) : W.M.F :=
  if h : admissible_parameter u then filtration_level_condition_bounded_filtration_map (fin_110 h.choose) (u ⊞₂ θ • finite_coordinate_element W h.choose) else u
open Classical in
def bounded_multiplier_of_cell_bounds [Fintype Γ] [AddCommGroup Γ] (l : ℝ≥0) (y : (characteristic_locus → Γ) → W.M.F) (E : characteristic_locus → Γ) : W.M.F :=
  if h : ∃ E' : characteristic_locus → Γ, siegel_uniformization_1 (exi_114 E E') then filtration_level_condition_bounded_filtration_map E (y h.choose ⊞₂ l • witt_lift_matrix_condition W fun ω => E ω + h.choose ω) else 0

variable {W} [W.IsDense]
private theorem local_mean_eq_projected_sum {I : Finset prime_measure_index} {u : W.M.F} (hu : admissible_parameter u) (hI : supported_on_variables I u) (θ : ℝ≥0) :
    mat_100 W θ u = filtration_level_condition_bounded_filtration_map (fin_110 I) (u ⊞₂ θ • finite_coordinate_element W I) := by
  rw [mat_100, dite_eq_left hu]
  exact FiniteWeights_1.finite_projection_filtration_bound (hu.choose_spec.supported_on_of_depends_on (FiniteWeights_1.finite_coordinate_projection_depends_on _)) hI θ
omit [W.IsDense] in
private theorem admissible_parameter.g {u : W.M.F} (hu : admissible_parameter u) (g : residue_coordinate_space) : admissible_parameter (g • u) :=
  let ⟨I, hI⟩ := hu
  (hI.smul g).parameter_condition_of_local ((finite_projection_uniformization I).1.prime_power_lift_condition_reindex g)
omit [W.IsDense] in
private theorem mutual_observability_of_equal_kernels {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Setoid.ker Z = Setoid.ker Z') :
    observable_relation Z Z' ∧ observable_relation Z' Z := ⟨fun _ _ e => h.ge e, fun _ _ e => h.le e⟩

theorem smul_local_average (g : residue_coordinate_space) {u : W.M.F} (hu : admissible_parameter u) (θ : ℝ≥0) : g • mat_100 W θ u = mat_100 W θ (g • u) := by
  obtain ⟨J, blo_104⟩ := g.2
  obtain ⟨I, hI⟩ := id hu
  have hg := blo_104.mono (Finset.subset_union_right (s₁ := I))
  have on := (hI.supported_on_of_depends_on (FiniteWeights_1.finite_coordinate_projection_depends_on I)).mono (Finset.subset_union_left (s₂ := J))
  have sta_101 := mutual_observability_of_equal_kernels ((ker_reindex_eq_move g (fin_110 (I ∪ J))).trans (hg.move_prefix_image.1.trans (ker_finite_coordinate_projection _).symm))
  rw [local_mean_eq_projected_sum hu on, local_mean_eq_projected_sum (hu.g g) (on.renaming hg), smul_bounded_filtration_map, smul_box_add, smul_comm, FiniteWeights_1.renaming_smul_coordinate hg,
    filtration_map_eq_of_mutual_observability sta_101.1 sta_101.2]
theorem signed_indicator_eq_and_abs {B : FilteredNilpotentGenerators} {T : characteristic_locus → Γ} (hB : B.Is T) {u : W.M.F} (hu : bou_100 T u) (θ : ℝ≥0) :
    mat_100 W θ u = filtration_level_condition_bounded_filtration_map T (u ⊞₂ θ • B.exi_106 W) := by
  have plus := (hu.parameter_condition_of_local hB.exists_column_choice_for_det_product).g B.g⁻¹
  have sta_101 := mutual_observability_of_equal_kernels ((ker_reindex_eq_move B.g (fin_110 B.I)).trans hB.symm)
  rw [← smul_inv_smul B.g (mat_100 W θ u), smul_local_average _ (hu.parameter_condition_of_local hB.exists_column_choice_for_det_product), local_mean_eq_projected_sum plus (hu.on hB.ge), smul_bounded_filtration_map, smul_box_add,
    smul_inv_smul, smul_comm, filtration_map_eq_of_mutual_observability sta_101.1 sta_101.2, FilteredNilpotentGenerators.exi_106]
theorem dist_local_mean_le {u u' : W.M.F} (hu : admissible_parameter u) (hu' : admissible_parameter u') (θ : ℝ≥0) :
    dist (mat_100 W θ u) (mat_100 W θ u') ≤ dist u u' := by
  obtain ⟨I, hI⟩ := id hu
  obtain ⟨J, blo_104⟩ := id hu'
  rw [local_mean_eq_projected_sum hu ((hI.supported_on_of_depends_on (FiniteWeights_1.finite_coordinate_projection_depends_on I)).mono (Finset.subset_union_left (s₂ := J))),
    local_mean_eq_projected_sum hu' ((blo_104.supported_on_of_depends_on (FiniteWeights_1.finite_coordinate_projection_depends_on J)).mono (Finset.subset_union_right (s₁ := I)))]
  refine ((lipschitz_with_proj ((box_cone_and_is_closed_of_bounded_parameters _).1.clo_100 (box_cone_and_is_closed_of_bounded_parameters _).2)).dist_le_mul _ _).trans ?_
  simpa using dist_translate_scaled_sum u (θ • finite_coordinate_element W (I ∪ J)) u' (θ • finite_coordinate_element W (I ∪ J))
theorem bounded_parameter_transform {Z : characteristic_locus → Γ} (int_109 : Loc Z) {u : W.M.F} (hu : bou_100 Z u) (θ : ℝ≥0) : bou_100 Z (mat_100 W θ u) :=
  fun g hg => by rw [smul_local_average g (hu.parameter_condition_of_local int_109), hu g hg]

private theorem polar_cone_mean_square_comparison {B : FilteredNilpotentGenerators} {T₁ : characteristic_locus → Γ} {Z : characteristic_locus → Δ} (hB : B.Is T₁) (int_109 : B.filtered_generator_condition Z) {u₁ finite_index_system_data : W.M.F}
    (h₁ : bou_100 T₁ u₁) (h₂ : bou_100 Z finite_index_system_data) (θ : ℝ≥0) (n₁ : mem_polar_cone_1 u₁) (n₁' : mem_polar_cone_1 (mat_100 W θ u₁)) :
    dist (mat_100 W θ (u₁ ⊞₂ finite_index_system_data)) (mat_100 W θ u₁ ⊞₂ mat_100 W θ finite_index_system_data) ^ 2 ≤
      2 * dist (u₁ ⊞₂ θ • B.exi_106 W) (mat_100 W θ u₁) * isi_100 (exi_148 (mat_100 W θ finite_index_system_data)) := by
  obtain ⟨A, hA⟩ := (int_109.1.prime_power_lift_condition_reindex B.g⁻¹).polynomial_subalgebra_restriction
  have local_orbit_comparison : exists_common_exceptional_integer B.I ≤ Setoid.ker (prime_power_lift_condition_reindex B.g⁻¹ Z) := by
    rw [← RelationTerm.move_le_move_iff B.g.1, ker_reindex_eq_move, ← RelationTerm.move_mul, ← Subgroup.coe_mul, mul_inv_cancel]
    exact int_109.2
  have h_loc_3098 : supported_on_variables B.I (B.g⁻¹ • u₁) := h₁.on hB.ge
  have h_loc_11235 : supported_on_variables (A \ B.I) (B.g⁻¹ • finite_index_system_data) :=
    (h₂.smul B.g⁻¹).supported_on_of_depends_on (depends_on_iff_kernel_condition.2 ((integral_exceptional_join A B.I).le.trans (sup_le hA local_orbit_comparison)))
  have p₁ := h₁.parameter_condition_of_local hB.exists_column_choice_for_det_product
  have p₂ := h₂.parameter_condition_of_local int_109.1
  have p : admissible_parameter (u₁ ⊞₂ finite_index_system_data) := bou_100.parameter_condition_of_local ((box_cone_and_is_closed_of_bounded_parameters _).1.box _ (h₁.mono (FiniteWeights_9.observable_relation_prime_power_zero_one T₁ Z)) _
    (h₂.mono (FiniteWeights_9.coordinate_pair_relation T₁ Z))) (hB.exists_column_choice_for_det_product.exi_114 int_109.1)
  have on : supported_on_variables (B.I ∪ A \ B.I) (B.g⁻¹ • u₁ ⊞₂ B.g⁻¹ • finite_index_system_data) := (supported_box_cone_and_closed _).1.box
    _ (h_loc_3098.mono Finset.subset_union_left) _ (h_loc_11235.mono Finset.subset_union_right)
  have key := FiniteWeights_1.projection_filtration_dist_bound Finset.disjoint_sdiff h_loc_3098 h_loc_11235 θ (n₁.g _)
    (by rw [← local_mean_eq_projected_sum (p₁.g _) h_loc_3098, ← smul_local_average _ p₁]; exact n₁'.g _)
  have neg : θ • finite_coordinate_element W B.I = B.g⁻¹ • θ • B.exi_106 W := by rw [smul_comm, FilteredNilpotentGenerators.exi_106, inv_smul_smul]
  rwa [← local_mean_eq_projected_sum (smul_box_add B.g⁻¹ u₁ finite_index_system_data ▸ p.g B.g⁻¹) on, ← local_mean_eq_projected_sum (p₁.g _) h_loc_3098, ← local_mean_eq_projected_sum (p₂.g _) h_loc_11235, ← smul_box_add,
    ← smul_local_average _ p, ← smul_local_average _ p₁, ← smul_local_average _ p₂, neg, ← smul_box_add, ← smul_box_add, _root_.dist_smul, _root_.dist_smul,
    (kernel_projector_smul _ _).1] at key
theorem polar_transform_dist_bound [Fintype Γ] {T₁ : characteristic_locus → Γ} {Z : characteristic_locus → Δ} (hT : siegel_uniformization_1 T₁) (h : Indep T₁ Z) {u₁ finite_index_system_data : W.M.F}
    (h₁ : bou_100 T₁ u₁) (h₂ : bou_100 Z finite_index_system_data) (θ : ℝ≥0) (n₁ : mem_polar_cone_1 u₁) (n₁' : mem_polar_cone_1 (mat_100 W θ u₁)) :
    dist (mat_100 W θ (u₁ ⊞₂ finite_index_system_data)) (mat_100 W θ u₁ ⊞₂ mat_100 W θ finite_index_system_data) ^ 2 ≤
      2 * (isi_100 u₁ + θ * √(H T₁)) * isi_100 (exi_148 (mat_100 W θ finite_index_system_data)) := by
  obtain ⟨B, hB, int_109⟩ := hT.periodic_relation_of_coefficients h
  refine (polar_cone_mean_square_comparison hB int_109 h₁ h₂ θ n₁ n₁').trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le_two) (matrix_norm_nonneg _))
  have neg : isi_100 (B.exi_106 W) = √(H T₁) := by
    rw [(norm_pairing_dist_of_sum_eq_zero B.adj_100).1, hB.top, ← local_value_sq_eq (W := W) hT.1, Real.sqrt_sq (matrix_norm_nonneg _)]
  have exi_200 := dist_triangle_left (u₁ ⊞₂ θ • B.exi_106 W) 0 u₁
  rw [dist_add_right_1, gauss_valuation_smul, neg, add_comm] at exi_200
  rw [signed_indicator_eq_and_abs hB h₁]
  exact (dist_proj_le ((box_cone_and_is_closed_of_bounded_parameters T₁).1.clo_100 (box_cone_and_is_closed_of_bounded_parameters T₁).2) _ (box_cone_and_is_closed_of_bounded_parameters T₁).1.zero).trans exi_200
theorem scaled_projection_difference [Fintype Γ] {T₁ : characteristic_locus → Γ} {Z : characteristic_locus → Δ} (hT : siegel_uniformization_1 T₁) (h : Indep T₁ Z) {finite_index_system_data : W.M.F} (h₂ : bou_100 Z finite_index_system_data)
    {θ ϱ : ℝ≥0} (hθ : θ ≤ ϱ) : mat_100 W θ (ϱ • witt_lift_matrix_condition W T₁ ⊞₂ finite_index_system_data) = (ϱ - θ) • witt_lift_matrix_condition W T₁ ⊞₂ mat_100 W θ finite_index_system_data := by
  obtain ⟨B, hB, int_109⟩ := hT.periodic_relation_of_coefficients h
  have fix : ∀ c : ℝ≥0, bou_100 T₁ (c • witt_lift_matrix_condition W T₁) := fun c => (box_cone_and_is_closed_of_bounded_parameters T₁).1.smul c _ (bounded_parameter_set_of_loc hT.1)
  have level : ϱ • witt_lift_matrix_condition W T₁ ⊞₂ θ • B.exi_106 W = (ϱ - θ) • witt_lift_matrix_condition W T₁ := by
    have := ((vanishes_iff_of_homogeneous_elimination _ _).opposite_translations_cancel (B.adj_100 (W := W)) (ϱ - θ) θ).2
    rwa [tsub_add_cancel_of_le hθ, zero_box_add_1, zero_box_add_1, hB.top] at this
  have global_bound_of_projective_image : mat_100 W θ (ϱ • witt_lift_matrix_condition W T₁) = (ϱ - θ) • witt_lift_matrix_condition W T₁ := by
    rw [signed_indicator_eq_and_abs hB (fix ϱ), level]
    exact pro_108 ((box_cone_and_is_closed_of_bounded_parameters T₁).1.clo_100 (box_cone_and_is_closed_of_bounded_parameters T₁).2) (fix _)
  have key := polar_cone_mean_square_comparison hB int_109 (fix ϱ) h₂ θ ((mem_polar_cone_of_local hT.1).smul ϱ) (global_bound_of_projective_image ▸ (mem_polar_cone_of_local hT.1).smul _)
  rw [level, global_bound_of_projective_image, dist_self, mul_zero, zero_mul] at key
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm key (sq_nonneg _)))

variable [Fintype Γ] [AddCommGroup Γ]
omit [W.IsDense] in
private theorem filtration_map_reindex_sum {y : (characteristic_locus → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) {E E' : characteristic_locus → Γ} (h : siegel_uniformization_1 (exi_114 E E'))
    (g : residue_coordinate_space) : g • filtration_level_condition_bounded_filtration_map E (y E' ⊞₂ l • witt_lift_matrix_condition W fun ω => E ω + E' ω) =
      filtration_level_condition_bounded_filtration_map (prime_power_lift_condition_reindex g E) (y (prime_power_lift_condition_reindex g E') ⊞₂ l • witt_lift_matrix_condition W fun ω => prime_power_lift_condition_reindex g E ω + prime_power_lift_condition_reindex g E' ω) := by
  rw [smul_bounded_filtration_map, smul_box_add, hy g E' (uniform_pair_iff.1 h).2.1, smul_comm,
    smul_local_observable g (show Loc fun ω => E ω + E' ω from h.1.comp fun p => p.1 + p.2)]
  rfl
omit [W.IsDense] in
theorem equivariant_transport_eq {y : (characteristic_locus → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) {E E' : characteristic_locus → Γ} (h : siegel_uniformization_1 (exi_114 E E')) :
    bounded_multiplier_of_cell_bounds W l y E = filtration_level_condition_bounded_filtration_map E (y E' ⊞₂ l • witt_lift_matrix_condition W fun ω => E ω + E' ω) := by
  have ex : ∃ E' : characteristic_locus → Γ, siegel_uniformization_1 (exi_114 E E') := ⟨E', h⟩
  obtain ⟨-, u₀, i₀⟩ := uniform_pair_iff.1 ex.choose_spec
  obtain ⟨-, u, i⟩ := uniform_pair_iff.1 h
  obtain ⟨g, move, keep⟩ := FiniteWeights_9.exists_disjoint_reindexing u₀ u i₀.symm i.symm
  have := filtration_map_reindex_sum hy l ex.choose_spec g
  rw [move, keep] at this
  rw [bounded_multiplier_of_cell_bounds, dite_eq_left ex, ← this]
  exact ((closed_cone_projection_spec (box_cone_and_is_closed_of_bounded_parameters E).1 (box_cone_and_is_closed_of_bounded_parameters E).2 _).1 g keep).symm
omit [W.IsDense] in
theorem equiv_bounded_multiplier {y : (characteristic_locus → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) : Eqv (bounded_multiplier_of_cell_bounds W l y) := fun g E hE => by
  obtain ⟨E', hle_121, ind⟩ := exists_independent_subset_rank_bound Γ hE.1
  have h := uniform_pair_iff.2 ⟨hE, hle_121, ind.symm⟩
  rw [equivariant_transport_eq hy l h, filtration_map_reindex_sum hy l h, equivariant_transport_eq hy l (E := prime_power_lift_condition_reindex g E) (E' := prime_power_lift_condition_reindex g E') (h.prime_power_lift_condition_reindex g)]

private theorem bounded_filtration_map_shift {y : (characteristic_locus → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) {A D E' : characteristic_locus → Γ} (t : FiniteWeights_9.IndependentTriple A D E')
    (hle_121 : siegel_uniformization_1 E') : l • witt_lift_matrix_condition W D ⊞₂ bounded_multiplier_of_cell_bounds W l y A =
      filtration_level_condition_bounded_filtration_map (exi_114 D A) (y E' ⊞₂ l • witt_lift_matrix_condition W (exi_114 D fun ω => A ω + E' ω)) := by
  have sum : observable_relation (fun ω => A ω + E' ω) (exi_114 A E') := FiniteWeights_9.observable_relation_comp_1 (fun p : Γ × Γ => p.1 + p.2) (exi_114 A E')
  have n := (mem_polar_cone_of_local (W := W) t.siegel_uniformization_data.1).smul l
  have specialize_bivariate_coeffs_2 : bou_100 D (l • witt_lift_matrix_condition W D) := (box_cone_and_is_closed_of_bounded_parameters D).1.smul l _ (bounded_parameter_set_of_loc t.siegel_uniformization_data.1)
  have exists_map_of_commuting_action : bou_100 (exi_114 A E') (y E') := (hy.exists_base_coordinates_of_galois_stable_line hle_121).mono (FiniteWeights_9.coordinate_pair_relation A E')
  have arithmetic_parameter_bound_3 : bou_100 (exi_114 A E') (l • witt_lift_matrix_condition W fun ω => A ω + E' ω) :=
    (box_cone_and_is_closed_of_bounded_parameters _).1.smul l _ ((bounded_parameter_set_of_loc (t.indep_pair.2.1.smooth_curve_pair_function sum)).mono sum)
  rw [equivariant_transport_eq hy l (uniform_pair_iff.2 ⟨t.siegel_uniformization, hle_121, t.observable_independence⟩),
    ← filtration_map_independent_sum t.indep_pair (FiniteWeights_9.observable_relation_prime_power_zero_one A E') n specialize_bivariate_coeffs_2 ((box_cone_and_is_closed_of_bounded_parameters _).1.box _ exists_map_of_commuting_action _ arithmetic_parameter_bound_3), binary_sum_comm (y E'),
    (indep_dist_and_assoc t.indep_pair n specialize_bivariate_coeffs_2 arithmetic_parameter_bound_3 exists_map_of_commuting_action).2, ← smul_metric_cone_box, ← (independent_sum_and_orthogonality (t.indep_pair.mono (FiniteWeights_9.random_variable_relation_refl D) sum)).1, binary_sum_comm]
theorem relation_coordinate_estimate {y : (characteristic_locus → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) : Le (bounded_multiplier_of_cell_bounds W l y) fun E => l • witt_lift_matrix_condition W E := by
  intro E D h
  obtain ⟨hE, hD, ind⟩ := uniform_pair_iff.1 h
  obtain ⟨E', hle_121, bounded_decomposition_of_component_bounds⟩ := exists_independent_subset_rank_bound Γ h.1
  have t : FiniteWeights_9.IndependentTriple E D E' := ⟨hE, hD, (bounded_decomposition_of_component_bounds.indep_pair_reassoc ind).2.mono (FiniteWeights_9.random_variable_relation_refl E)
    (FiniteWeights_9.observable_relation_comp_1 Prod.swap (exi_114 E' D)), (FiniteWeights_9.indep_right_of_joint bounded_decomposition_of_component_bounds).symm⟩
  have finite_polynomial_system_estimate : ∀ A : characteristic_locus → Γ, observable_relation (exi_114 D fun ω => A ω + D ω) (exi_114 D A) ∧
      observable_relation (exi_114 D A) (exi_114 D fun ω => A ω + D ω) := fun A =>
    ⟨FiniteWeights_9.observable_relation_comp_1 (fun p : Γ × Γ => (p.1, p.2 + p.1)) (exi_114 D A), fun ω ω' e => by
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      exact Prod.ext e₁ (add_right_cancel (e₂.trans (congrArg _ e₁.symm)))⟩
  have sum : (fun ω => E ω + D ω + E' ω) = fun ω => E ω + E' ω + D ω := funext fun _ => add_right_comm _ _ _
  rw [binary_sum_comm, binary_sum_comm (bounded_multiplier_of_cell_bounds W l y E), bounded_filtration_map_shift hy l t hle_121, bounded_filtration_map_shift hy l (t.left Prod.fst) hle_121, sum,
    filtration_map_eq_of_mutual_observability (finite_polynomial_system_estimate E).1 (finite_polynomial_system_estimate E).2, valuation_matrix_eq_of_same_fibers (finite_polynomial_system_estimate fun ω => E ω + E' ω).1 (finite_polynomial_system_estimate _).2]

end Ari_102.PrimeLocalAnalysis
