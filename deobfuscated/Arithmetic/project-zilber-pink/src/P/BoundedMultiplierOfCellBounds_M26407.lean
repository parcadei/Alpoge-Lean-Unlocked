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
  if h : ∃ E' : characteristic_locus → Γ, siegel_uniformization_1 (exi_114 E E') then
    filtration_level_condition_bounded_filtration_map E (y h.choose ⊞₂ l • witt_lift_matrix_condition W fun ω => E ω + h.choose ω) else 0

variable {W}

private theorem bounded_parameter_iff {Γ' Δ' : Type} {Z : characteristic_locus → Γ'} {Z' : characteristic_locus → Δ'}
    (h : Setoid.ker Z = Setoid.ker Z') {y : W.M.F} : bou_100 Z y ↔ bou_100 Z' y :=
  ⟨fun hy => bou_100.mono hy fun _ _ e => Setoid.ker_def.1 (h.ge (Setoid.ker_def.2 e)),
    fun hy => bou_100.mono hy fun _ _ e => Setoid.ker_def.1 (h.le (Setoid.ker_def.2 e))⟩

private theorem filtration_map_eq_of_ker_eq {Γ' Δ' : Type} {Z : characteristic_locus → Γ'} {Z' : characteristic_locus → Δ'}
    (h : Setoid.ker Z = Setoid.ker Z') (v : W.M.F) : filtration_level_condition_bounded_filtration_map Z v = filtration_level_condition_bounded_filtration_map Z' v :=
  congrArg (Had_100.proj · v) (Set.ext fun _ => bounded_parameter_iff h)

private theorem invariant_value_smul (g : residue_coordinate_space) (x : W.M.F) : isi_100 (g • x) = isi_100 x := by
  have h0 := residue_smul_comm W g 0 (0 : W.M.F)
  simp only [MetricCone.zero_smul'] at h0
  simpa [isi_100, h0] using _root_.dist_smul g x (0 : W.M.F)

private theorem bounded_add_union_projection {I J : Finset prime_measure_index} {x y : W.M.F} (hx : bou_100 (fin_110 I) x)
    (hy : bou_100 (fin_110 J) y) : bou_100 (fin_110 (I ∪ J)) (x ⊞₂ y) := fun g hg => by
  rw [smul_box_add, bou_100.mono hx (FiniteWeights_1.trace_bound_observable_of_projection Finset.subset_union_left) g hg,
    bou_100.mono hy (FiniteWeights_1.trace_bound_observable_of_projection Finset.subset_union_right) g hg]

private theorem supported_of_bounded_projection {I : Finset prime_measure_index} {x : W.M.F} (hx : bou_100 (fin_110 I) x) : supported_on_variables I x :=
  bou_100.supported_on_of_depends_on hx (FiniteWeights_1.finite_coordinate_projection_depends_on I)

private theorem fixed_points_subgroup_nonempty_closed_convex {Γ' : Type} (Z : characteristic_locus → Γ') : NonemptyClosedConvexSet {y : W.M.F | bou_100 Z y} :=
  BoxCone.clo_100 (box_cone_and_is_closed_of_bounded_parameters (X := W.M.F) Z).1 (box_cone_and_is_closed_of_bounded_parameters (X := W.M.F) Z).2

private theorem bounded_parameter_smul_3 {Z : characteristic_locus → Δ} {x : W.M.F} (hx : bou_100 Z x) (c : ℝ≥0) : bou_100 Z (c • x) :=
  fun g hg => by rw [smul_comm, hx g hg]

private theorem exists_siegel_combination_matrix [Fintype Γ] {T₁ : characteristic_locus → Γ} {Z : characteristic_locus → Δ} (hT : siegel_uniformization_1 T₁)
    (h : Indep T₁ Z) : ∃ (g : residue_coordinate_space) (I J : Finset prime_measure_index), Disjoint I J ∧
      witt_lift_matrix_condition W T₁ = g • witt_lift_matrix_condition W (fin_110 I) ∧ (∀ u : W.M.F, bou_100 T₁ u → bou_100 (fin_110 I) (g⁻¹ • u)) ∧
      ∀ u : W.M.F, bou_100 Z u → bou_100 (fin_110 J) (g⁻¹ • u) := by
  obtain ⟨B, hB, int_109⟩ := siegel_uniformization_1.periodic_relation_of_coefficients hT h
  have hZ' : (FilteredNilpotentGenerators.extract_weighted_indices B.I).filtered_generator_condition (prime_power_lift_condition_reindex B.g⁻¹ Z) := by
    rw [← FiniteMeasureModels.move_inverse_eq_indices B]
    exact FiniteMeasureModels.filtered_generator_move int_109 _
  obtain ⟨J, blo_104⟩ := hZ'.1
  refine ⟨B.g, B.I, J \ B.I, Finset.disjoint_sdiff, by rw [← FilteredNilpotentGenerators.Is.top hB, FilteredNilpotentGenerators.residue_reindex_of_coordinate_agreement],
    fun u hu => bou_100.mono (bou_100.smul hu _)
      (FiniteWeights_1.observable_of_depends_on_coordinates (FiniteMeasureModels.depends_on_of_finite_support ?_)),
    fun u hu => bou_100.mono (bou_100.smul hu _) (FiniteWeights_1.observable_of_depends_on_coordinates (depends_on_iff_kernel_condition.2 ?_))⟩
  · rw [← FiniteMeasureModels.move_inverse_eq_indices B]
    exact FiniteMeasureModels.moved_realization hB _
  · show exists_integral_tuple_of_valuation_bound (J \ B.I) ≤ _
    rw [integral_exceptional_join]
    exact sup_le (depends_on_iff_kernel_condition.1 blo_104) hZ'.2

private theorem filtration_map_add_scaled [Fintype Γ] [AddCommGroup Γ] {y : (characteristic_locus → Γ) → W.M.F} (hy : Eqv y)
    (l : ℝ≥0) {E E' : characteristic_locus → Γ} (h : siegel_uniformization_1 (exi_114 E E')) (g : residue_coordinate_space) :
    g • filtration_level_condition_bounded_filtration_map E (y E' ⊞₂ l • witt_lift_matrix_condition W fun ω => E ω + E' ω) =
      filtration_level_condition_bounded_filtration_map (prime_power_lift_condition_reindex g E) (y (prime_power_lift_condition_reindex g E') ⊞₂ l • witt_lift_matrix_condition W fun ω => prime_power_lift_condition_reindex g E ω + prime_power_lift_condition_reindex g E' ω) := by
  have hloc : Loc (fun ω => E ω + E' ω) := Loc.comp h.1 fun p : Γ × Γ => p.1 + p.2
  rw [smul_bounded_filtration_map, smul_box_add, hy g E' (uniform_pair_iff.1 h).2.1, smul_comm g l, smul_local_observable g hloc]
  rfl

private theorem observable_relation_pair {Δ' Γ' Γ'' : Type} {D : characteristic_locus → Δ'} {f : characteristic_locus → Γ'} {f' : characteristic_locus → Γ''}
    (h : ∀ ω ω', D ω = D ω' → (f ω = f ω' ↔ f' ω = f' ω')) :
    observable_relation (exi_114 D f) (exi_114 D f') ∧ observable_relation (exi_114 D f') (exi_114 D f) := by
  constructor <;> intro ω ω' he <;> simp only [exi_114, Prod.mk.injEq] at he ⊢ <;>
    exact ⟨he.1, by simpa [h ω ω' he.1] using he.2⟩

variable [W.IsDense]

private theorem finite_projection_filtration {I : Finset prime_measure_index} {u : W.M.F} (hu : bou_100 (fin_110 I) u) (θ : ℝ≥0) :
    mat_100 W θ u = filtration_level_condition_bounded_filtration_map (fin_110 I) (u ⊞₂ θ • finite_coordinate_element W I) := by
  have h : admissible_parameter u := ⟨I, hu⟩
  simpa only [mat_100, h, ↓reduceDIte] using
    FiniteWeights_1.finite_projection_filtration_bound (supported_of_bounded_projection h.choose_spec) (supported_of_bounded_projection hu) θ

theorem smul_local_average (g : residue_coordinate_space) {u : W.M.F} (hu : admissible_parameter u) (θ : ℝ≥0) :
    g • mat_100 W θ u = mat_100 W θ (g • u) := by
  obtain ⟨I₀, h₀⟩ := hu
  obtain ⟨I₁, -, hg⟩ := FiniteMeasureModels.exists_common_number_field_extension (FiniteMeasureModels.loc_finite_coordinate_projection I₀) g
  have h_loc_14347 : Renaming (g : Equiv.Perm characteristic_locus) (I₀ ∪ I₁) := hg.mono Finset.subset_union_right
  have h_mem_1419 : bou_100 (fin_110 (I₀ ∪ I₁)) u := bou_100.mono h₀ (FiniteWeights_1.trace_bound_observable_of_projection Finset.subset_union_left)
  have exists_det_difference_representation : Setoid.ker (prime_power_lift_condition_reindex g (fin_110 (I₀ ∪ I₁))) = Setoid.ker (fin_110 (I₀ ∪ I₁)) :=
    (Renaming.move_prefix_image h_loc_14347).1
  rw [finite_projection_filtration h_mem_1419, finite_projection_filtration ((bounded_parameter_iff exists_det_difference_representation).1 (bou_100.smul h_mem_1419 g)),
    smul_bounded_filtration_map, smul_box_add, smul_comm g θ, FiniteWeights_1.renaming_smul_coordinate h_loc_14347, filtration_map_eq_of_ker_eq exists_det_difference_representation]

theorem signed_indicator_eq_and_abs {B : FilteredNilpotentGenerators} {T : characteristic_locus → Γ} (hB : B.Is T) {u : W.M.F} (hu : bou_100 T u) (θ : ℝ≥0) :
    mat_100 W θ u = filtration_level_condition_bounded_filtration_map T (u ⊞₂ θ • B.exi_106 W) := by
  have exists_det_difference_representation : Setoid.ker (prime_power_lift_condition_reindex B.g (fin_110 B.I)) = Setoid.ker T := hB.symm
  have wed_100 : bou_100 (fin_110 B.I) (B.g⁻¹ • u) := by
    simpa [prime_power_lift_condition_reindex, Equiv.Perm.inv_def, Function.comp_assoc] using
      bou_100.smul ((bounded_parameter_iff exists_det_difference_representation).2 hu) B.g⁻¹
  rw [← smul_inv_smul B.g u, ← smul_local_average B.g ⟨B.I, wed_100⟩ θ, finite_projection_filtration wed_100, smul_bounded_filtration_map, smul_box_add,
    smul_comm B.g θ, filtration_map_eq_of_ker_eq exists_det_difference_representation]
  rfl

theorem dist_local_mean_le {u u' : W.M.F} (hu : admissible_parameter u) (hu' : admissible_parameter u') (θ : ℝ≥0) :
    dist (mat_100 W θ u) (mat_100 W θ u') ≤ dist u u' := by
  obtain ⟨⟨I, hI⟩, ⟨I', hI'⟩⟩ := And.intro hu hu'
  rw [finite_projection_filtration (I := I ∪ I') (bou_100.mono hI (FiniteWeights_1.trace_bound_observable_of_projection Finset.subset_union_left)),
    finite_projection_filtration (I := I ∪ I') (bou_100.mono hI' (FiniteWeights_1.trace_bound_observable_of_projection Finset.subset_union_right))]
  refine ((lipschitz_with_proj (fixed_points_subgroup_nonempty_closed_convex (fin_110 (I ∪ I')))).dist_le_mul _ _).trans ?_
  simpa using dist_translate_scaled_sum u (θ • finite_coordinate_element W (I ∪ I')) u' (θ • finite_coordinate_element W (I ∪ I'))

theorem bounded_parameter_transform {Z : characteristic_locus → Γ} (int_109 : Loc Z) {u : W.M.F} (hu : bou_100 Z u) (θ : ℝ≥0) :
    bou_100 Z (mat_100 W θ u) := by
  intro g hg
  rw [smul_local_average g (bou_100.parameter_condition_of_local hu int_109) θ, hu g hg]

theorem polar_transform_dist_bound [Fintype Γ] {T₁ : characteristic_locus → Γ} {Z : characteristic_locus → Δ} (hT : siegel_uniformization_1 T₁) (h : Indep T₁ Z)
    {u₁ finite_index_system_data : W.M.F} (h₁ : bou_100 T₁ u₁) (h₂ : bou_100 Z finite_index_system_data) (θ : ℝ≥0) (n₁ : mem_polar_cone_1 u₁)
    (n₁' : mem_polar_cone_1 (mat_100 W θ u₁)) : dist (mat_100 W θ (u₁ ⊞₂ finite_index_system_data)) (mat_100 W θ u₁ ⊞₂ mat_100 W θ finite_index_system_data) ^ 2 ≤
      2 * (isi_100 u₁ + θ * √(H T₁)) * isi_100 (exi_148 (mat_100 W θ finite_index_system_data)) := by
  obtain ⟨g, I, J, hd, hF, hI, blo_104⟩ := exists_siegel_combination_matrix (W := W) hT h
  obtain ⟨v₁, rfl⟩ := MulAction.surjective g u₁
  obtain ⟨v₂, rfl⟩ := MulAction.surjective g finite_index_system_data
  have t₁ : bou_100 (fin_110 I) v₁ := by simpa only [inv_smul_smul] using hI _ h₁
  have t₂ : bou_100 (fin_110 J) v₂ := by simpa only [inv_smul_smul] using blo_104 _ h₂
  have hu' : mem_polar_cone_1 v₁ := by simpa only [inv_smul_smul] using mem_polar_cone_1.g n₁ g⁻¹
  have hc' : mem_polar_cone_1 (mat_100 W θ v₁) := by
    simpa only [← smul_local_average g ⟨_, t₁⟩ θ, inv_smul_smul] using mem_polar_cone_1.g n₁' g⁻¹
  rw [← smul_box_add, ← smul_local_average g ⟨_, bounded_add_union_projection t₁ t₂⟩ θ, ← smul_local_average g ⟨_, t₁⟩ θ, ← smul_local_average g ⟨_, t₂⟩ θ,
    ← smul_box_add, _root_.dist_smul, (kernel_projector_smul _ _).1, invariant_value_smul, finite_projection_filtration (bounded_add_union_projection t₁ t₂),
    finite_projection_filtration t₁, finite_projection_filtration t₂]
  rw [finite_projection_filtration t₁] at hc'
  have hn : isi_100 (finite_coordinate_element W I) = √(H T₁) := by
    rw [(norm_pairing_dist_of_sum_eq_zero (finite_coordinate_compatible_pair I)).1, ← invariant_value_smul g, ← hF, ← local_value_sq_eq (W := W) hT.1,
      Real.sqrt_sq (show 0 ≤ isi_100 (witt_lift_matrix_condition W T₁) from dist_nonneg)]
  have hx : dist (v₁ ⊞₂ θ • finite_coordinate_element W I) (filtration_level_condition_bounded_filtration_map (fin_110 I) (v₁ ⊞₂ θ • finite_coordinate_element W I)) ≤
      isi_100 v₁ + θ * √(H T₁) := by
    refine (dist_proj_le (fixed_points_subgroup_nonempty_closed_convex (fin_110 I)) _ t₁).trans ?_
    rw [dist_comm, dist_add_right_1, gauss_valuation_smul, hn]
    linarith [show 0 ≤ isi_100 v₁ from dist_nonneg]
  refine (FiniteWeights_1.projection_filtration_dist_bound hd (supported_of_bounded_projection t₁) (supported_of_bounded_projection t₂) θ hu' hc').trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx two_pos.le) dist_nonneg

theorem scaled_projection_difference [Fintype Γ] {T₁ : characteristic_locus → Γ} {Z : characteristic_locus → Δ} (hT : siegel_uniformization_1 T₁) (h : Indep T₁ Z)
    {finite_index_system_data : W.M.F} (h₂ : bou_100 Z finite_index_system_data) {θ ϱ : ℝ≥0} (hθ : θ ≤ ϱ) :
    mat_100 W θ (ϱ • witt_lift_matrix_condition W T₁ ⊞₂ finite_index_system_data) = (ϱ - θ) • witt_lift_matrix_condition W T₁ ⊞₂ mat_100 W θ finite_index_system_data := by
  obtain ⟨g, I, J, hd, hF, -, blo_104⟩ := exists_siegel_combination_matrix (W := W) hT h
  obtain ⟨v₂, rfl⟩ := MulAction.surjective g finite_index_system_data
  obtain ⟨d, rfl⟩ : ∃ d, ϱ = d + θ := ⟨ϱ - θ, (tsub_add_cancel_of_le hθ).symm⟩
  have hloc := FiniteMeasureModels.loc_finite_coordinate_projection I
  have hfix : ∀ c : ℝ≥0, bou_100 (fin_110 I) (c • witt_lift_matrix_condition W (fin_110 I)) := fun c g hg => by
    rw [residue_smul_comm, bounded_parameter_set_of_loc hloc g hg]
  have combine_arithmetic_bounds : ∀ c : ℝ≥0, mem_polar_cone_1 (c • witt_lift_matrix_condition W (fin_110 I)) := mem_polar_cone_1.smul (mem_polar_cone_of_local hloc)
  have t₂ : bou_100 (fin_110 J) v₂ := by simpa only [inv_smul_smul] using blo_104 _ h₂
  have t := bounded_add_union_projection (hfix (d + θ)) t₂
  have hw : (d + θ) • witt_lift_matrix_condition W (fin_110 I) ⊞₂ θ • finite_coordinate_element W I = d • witt_lift_matrix_condition W (fin_110 I) := by
    have e := (HomogeneousEliminationData.opposite_translations_cancel (finite_coordinate_compatible_pair I)
      (show HomogeneousEliminationData (witt_lift_matrix_condition W (fin_110 I)) (finite_coordinate_element W I) 0 by simp [MetricCone.HomogeneousEliminationData]) d θ).2
    simpa only [binary_sum_comm (0 : W.M.F), box_zero_eq_top] using e
  have hw' : filtration_level_condition_bounded_filtration_map (fin_110 I) ((d + θ) • witt_lift_matrix_condition W (fin_110 I) ⊞₂ θ • finite_coordinate_element W I) = d • witt_lift_matrix_condition W (fin_110 I) := by
    rw [hw]; exact pro_108 (fixed_points_subgroup_nonempty_closed_convex (fin_110 I)) (hfix d)
  have key := FiniteWeights_1.projection_filtration_dist_bound hd (supported_of_bounded_projection (hfix (d + θ))) (supported_of_bounded_projection t₂) θ (combine_arithmetic_bounds _)
    (by rw [hw']; exact combine_arithmetic_bounds d)
  rw [hw', hw, dist_self, mul_zero, zero_mul] at key
  have e := eq_of_dist_eq_zero ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm key (sq_nonneg _)))
  have e₁ : ∀ c : ℝ≥0, c • witt_lift_matrix_condition W T₁ = g • (c • witt_lift_matrix_condition W (fin_110 I)) := fun c => by rw [hF, residue_smul_comm]
  rw [add_tsub_cancel_right, e₁, e₁, ← smul_box_add, ← smul_local_average g ⟨_, t⟩ θ, ← smul_local_average g ⟨_, t₂⟩ θ, ← smul_box_add,
    finite_projection_filtration t, finite_projection_filtration t₂, e]

variable [Fintype Γ] [AddCommGroup Γ]

omit [W.IsDense] in
theorem equivariant_transport_eq {y : (characteristic_locus → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) {E E' : characteristic_locus → Γ}
    (h : siegel_uniformization_1 (exi_114 E E')) : bounded_multiplier_of_cell_bounds W l y E = filtration_level_condition_bounded_filtration_map E (y E' ⊞₂ l • witt_lift_matrix_condition W fun ω => E ω + E' ω) := by
  have hex : ∃ E', siegel_uniformization_1 (exi_114 E E') := ⟨E', h⟩
  rw [bounded_multiplier_of_cell_bounds, dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨-, hle_121, hI⟩ := uniform_pair_iff.1 h
  obtain ⟨-, h_loc_16118, hI₀⟩ := uniform_pair_iff.1 hex.choose_spec
  obtain ⟨g, hg, h_loc_2252⟩ := FiniteWeights_9.exists_disjoint_reindexing h_loc_16118 hle_121 (Indep.symm hI₀) (Indep.symm hI)
  have key := filtration_map_add_scaled hy l hex.choose_spec g
  obtain ⟨hc, nonvanishing_on_closed_ball_of_frequently⟩ := fixed_points_box_cone_is_closed (X := W.M.F) {g | prime_power_lift_condition_reindex g E = E}
  have hfix : bou_100 E (filtration_level_condition_bounded_filtration_map E (y hex.choose ⊞₂ l • witt_lift_matrix_condition W fun ω => E ω + hex.choose ω)) :=
    (closed_cone_projection_spec hc nonvanishing_on_closed_ball_of_frequently _).1
  rw [hg, h_loc_2252] at key
  rw [← key, hfix g h_loc_2252]

omit [W.IsDense] in
theorem equiv_bounded_multiplier {y : (characteristic_locus → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) : Eqv (bounded_multiplier_of_cell_bounds W l y) := by
  intro g E hE
  obtain ⟨E', hle_121, hI⟩ := exists_independent_subset_rank_bound Γ hE.1
  have h : siegel_uniformization_1 (exi_114 E E') := uniform_pair_iff.2 ⟨hE, hle_121, Indep.symm hI⟩
  have hg : siegel_uniformization_1 (exi_114 (prime_power_lift_condition_reindex g E) (prime_power_lift_condition_reindex g E')) := siegel_uniformization_1.prime_power_lift_condition_reindex h g
  rw [equivariant_transport_eq hy l h, equivariant_transport_eq hy l hg, filtration_map_add_scaled hy l h g]

private theorem bounded_filtration_map_shift {y : (characteristic_locus → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) {C D E'' : characteristic_locus → Γ}
    (hC : siegel_uniformization_1 C) (hD : siegel_uniformization_1 D) (hE : siegel_uniformization_1 E'') (h₁ : Indep E'' (exi_114 D C)) (h₂ : Indep D C) :
    (l • witt_lift_matrix_condition W D) ⊞₂ bounded_multiplier_of_cell_bounds W l y C =
      filtration_level_condition_bounded_filtration_map (exi_114 D C) (y E'' ⊞₂ l • witt_lift_matrix_condition W (exi_114 D fun ω => C ω + E'' ω)) := by
  have h_loc_18862 : Indep D (exi_114 C E'') := Indep.mono (Indep.indep_pair_reassoc h₁ h₂).2
    (fun _ _ h => h) (fun _ _ h => by simp_all [exi_114])
  have hp : siegel_uniformization_1 (exi_114 C E'') := uniform_pair_iff.2 ⟨hC, hE, Indep.symm
    (Indep.mono h₁ (fun _ _ h => h) (fun _ _ h => by simp_all [exi_114]))⟩
  have hS : observable_relation (fun ω => C ω + E'' ω) (exi_114 C E'') := fun _ _ h => by simp_all [exi_114]
  have hxD : mem_polar_cone_1 (l • witt_lift_matrix_condition W D) := fun p hp => by
    rw [bilinear_form_smul_left]; exact mul_nonpos_of_nonneg_of_nonpos l.2 (mem_polar_cone_of_local hD.1 p hp)
  have h_loc_4093 := bounded_parameter_smul_3 (bounded_parameter_set_of_loc (W := W) hD.1) l
  have h_loc_21073 : bou_100 (exi_114 C E'') (y E'') :=
    bou_100.mono (fun g hg => by rw [hy g E'' hE, hg]) (fun _ _ h => by simp_all [exi_114])
  have h_inj_66 : bou_100 (exi_114 C E'') (l • witt_lift_matrix_condition W fun ω => C ω + E'' ω) :=
    bou_100.mono (bounded_parameter_smul_3 (bounded_parameter_set_of_loc (Loc.comp hp.1 fun q : Γ × Γ => q.1 + q.2)) l) hS
  rw [equivariant_transport_eq hy l hp, ← (filtration_map_independent_sum h_loc_18862 (fun _ _ h => by simp_all [exi_114]) hxD
    h_loc_4093 fun g hg => by rw [smul_box_add, h_loc_21073 g hg, h_inj_66 g hg]), binary_sum_comm (y E''),
    (indep_dist_and_assoc h_loc_18862 hxD h_loc_4093 h_inj_66 h_loc_21073).2, binary_sum_comm,
    ← MetricCone.smul_metric_cone_box, (independent_sum_and_orthogonality (Indep.mono h_loc_18862 (fun _ _ h => h) hS)).1]

theorem relation_coordinate_estimate {y : (characteristic_locus → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) :
    Le (bounded_multiplier_of_cell_bounds W l y) fun E => l • witt_lift_matrix_condition W E := by
  intro A D h
  obtain ⟨hA, hD, hAD⟩ := uniform_pair_iff.1 h
  obtain ⟨E'', hE, hI⟩ := exists_independent_subset_rank_bound Γ h.1
  obtain ⟨hB, hBD⟩ : siegel_uniformization_1 (fun ω => A ω + D ω) ∧ Indep (fun ω => A ω + D ω) D :=
    Indep.finite_polynomial_system_estimate hA hAD (fun d => Equiv.addRight d)
  show (bounded_multiplier_of_cell_bounds W l y fun ω => A ω + D ω) ⊞₂ l • witt_lift_matrix_condition W D = bounded_multiplier_of_cell_bounds W l y A ⊞₂ l • witt_lift_matrix_condition W D
  rw [binary_sum_comm _ (l • witt_lift_matrix_condition W D), binary_sum_comm (bounded_multiplier_of_cell_bounds W l y A), bounded_filtration_map_shift hy l hA hD hE
      (Indep.mono hI (fun _ _ h => h) (fun _ _ h => by simp_all [exi_114])) (Indep.symm hAD),
    bounded_filtration_map_shift hy l hB hD hE (Indep.mono hI (fun _ _ h => h) (fun _ _ h => by simp_all [exi_114]))
      (Indep.symm hBD),
    filtration_map_eq_of_mutual_observability (observable_relation_pair fun ω ω' hd => by rw [hd, add_left_inj]).1
      (observable_relation_pair fun ω ω' hd => by rw [hd, add_left_inj]).2,
    valuation_matrix_eq_of_same_fibers (observable_relation_pair fun ω ω' hd => by
        rw [hd, add_right_comm (A ω), add_right_comm (A ω'), add_left_inj]).1
      (observable_relation_pair fun ω ω' hd => by
        rw [hd, add_right_comm (A ω), add_right_comm (A ω'), add_left_inj]).2]

end Ari_102.PrimeLocalAnalysis
