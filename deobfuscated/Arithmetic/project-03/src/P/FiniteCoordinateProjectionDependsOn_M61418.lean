module

public import P.DistLeOfObservableFamilyClose_M80661
import P.FiniteCoordinateStabilizerFinite_M94947

@[expose] public section

open scoped NNReal
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.FiniteWeights_1
open MetricCone Had_100

section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {n n' m m' u x y : X}

theorem bilinear_form_add_scaled_opposite (h : n ⊞₂ n' = 0) (hu : HomogeneousEliminationData n n' u) (hx : HomogeneousEliminationData n n' x) (θ : ℝ≥0) :
    matrix_family_bilinear_form (u ⊞₂ θ • n') x = matrix_family_bilinear_form u x - θ * matrix_family_bilinear_form n x := by
  have e : matrix_family_bilinear_form x n + matrix_family_bilinear_form x n' = 0 := hx
  rw [matrix_family_pairing_comm, HomogeneousEliminationData.pairing_box_add_of_opposite (compatible_pair_smul_1 ((binary_sum_comm n' n).trans h) θ) (hu.symm.bilinear_rat_smul_left θ) (hx.symm.bilinear_rat_smul_left θ),
    matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm u, matrix_family_pairing_comm n, eq_neg_of_add_eq_zero_right e]
  ring

theorem pair_add_interchange (h : n ⊞₂ n' = 0) (h' : m ⊞₂ m' = 0) (hx : HomogeneousEliminationData n n' x) (hy : HomogeneousEliminationData n n' y) (hx' : HomogeneousEliminationData m m' x)
    (hy' : HomogeneousEliminationData m m' y) (hn : HomogeneousEliminationData m m' n) : (x ⊞₂ y) ⊞₂ (n ⊞₂ m) = (x ⊞₂ n) ⊞₂ (y ⊞₂ m) := by
  rw [← HomogeneousEliminationData.indep_pair_reassoc h' (hx'.box h' hy') hn, ← HomogeneousEliminationData.indep_pair_reassoc h' (hx'.box h' hn) hy', binary_sum_comm x y, HomogeneousEliminationData.indep_pair_reassoc h hy hx,
    binary_sum_comm y]
end Cone

variable {I J : Finset prime_measure_index}

theorem finite_coordinate_projection_depends_on (I : Finset prime_measure_index) : DependsOn (fin_110 I) (I : Set prime_measure_index) := depends_on_iff_kernel_condition.2 le_rfl
theorem trace_bound_observable_of_projection (h : I ⊆ J) : observable_relation (fin_110 I) (fin_110 J) := fun _ _ e =>
  funext fun n => congrFun e ⟨n, h n.2⟩
theorem projection_union_relation (I J : Finset prime_measure_index) : observable_relation (fin_110 (I ∪ J)) (exi_114 (fin_110 I) (fin_110 J)) := fun _ _ e =>
  (integral_bound_meet I J).ge (show (exists_integral_tuple_of_valuation_bound I ⊓ exists_integral_tuple_of_valuation_bound J) _ _ from Prod.ext_iff.1 e)
theorem observable_relation_pair_1 (I J : Finset prime_measure_index) : observable_relation (exi_114 (fin_110 I) (fin_110 J)) (fin_110 (I ∪ J)) := fun _ _ e =>
  Prod.ext (trace_bound_observable_of_projection Finset.subset_union_left _ _ e) (trace_bound_observable_of_projection Finset.subset_union_right _ _ e)
theorem observable_of_depends_on_coordinates {Γ : Type} {Z : characteristic_locus → Γ} (h : DependsOn Z (I : Set prime_measure_index)) : observable_relation Z (fin_110 I) :=
  fun _ _ e => depends_on_iff_kernel_condition.1 h e

variable {K : Type} [Field K] {W : NormalizedMeasureAction K}

theorem supported_on_finite_coordinates (I : Finset prime_measure_index) : supported_on_variables I (finite_coordinate_element W I) := supported_of_finite_filtration (configuration_space.finite_filtration_of_relation le_top)
theorem finite_coordinate_mem_polar (I : Finset prime_measure_index) : mem_polar_cone_1 (finite_coordinate_element W I) := mem_polar_cone_of_eventual_residue_model ⟨I, configuration_space.finite_filtration_of_relation le_top⟩
theorem renaming_smul_coordinate {g : residue_coordinate_space} (hg : Renaming g.1 I) : g • finite_coordinate_element W I = finite_coordinate_element W I :=
  (FilteredNilpotentGenerators.counterexample_condition_congr (B := ⟨g, I⟩) (B' := FilteredNilpotentGenerators.extract_weighted_indices I) hg.move_prefix_image.2).trans (one_smul _ _)

variable [W.IsDense] {u x : W.M.F}

theorem elimination_data_of_generators (h : supported_on_variables I x) : HomogeneousEliminationData (witt_lift_matrix_condition W (fin_110 I)) (finite_coordinate_element W I) x := (finite_coordinate_compatible_pair I).weighted_condition_iff_elimination.1 h.the_104
theorem finite_coordinate_valuation_data (h : supported_on_variables J x) (hd : Disjoint I J) : HomogeneousEliminationData (witt_lift_matrix_condition W (fin_110 I)) (finite_coordinate_element W I) x :=
  (finite_coordinate_compatible_pair I).weighted_condition_iff_elimination.1 fun t => filtration_pair_compatible_of_finite (h.exists_common_exceptional_integer hd t)

private theorem bilinear_union_le_of_disjoint (hd : Disjoint I J) (hu : supported_on_variables I u) (hx : bou_100 (fin_110 (I ∪ J)) x) (θ : ℝ≥0) :
    matrix_family_bilinear_form (u ⊞₂ θ • finite_coordinate_element W (I ∪ J)) x ≤ matrix_family_bilinear_form (u ⊞₂ θ • finite_coordinate_element W I) x := by
  have base_bound_of_witness := elimination_data_of_generators (hx.supported_on_of_depends_on (finite_coordinate_projection_depends_on _))
  have level : matrix_family_bilinear_form x (witt_lift_matrix_condition W (fin_110 (I ∪ J))) + matrix_family_bilinear_form x (finite_coordinate_element W (I ∪ J)) = 0 := base_bound_of_witness
  have split := pairing_box_add_of_opposite x (witt_lift_matrix_condition W (fin_110 J)) (finite_coordinate_element W (I ∪ J))
  have pos := bilinear_form_nonneg_of_equivariant equivariant_valuation_assignment valuation_matrix_le_self (finite_projection_uniformization J) (show admissible_parameter x from ⟨_, hx⟩)
  have low := pairing_box_add_of_opposite x u (θ • finite_coordinate_element W I)
  rw [← finite_coordinate_union_eq hd, matrix_family_pairing_comm x (witt_lift_matrix_condition W (fin_110 J))] at split
  rw [matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm x (_ ⊞₂ _), matrix_family_pairing_comm x u] at low
  rw [bilinear_form_add_scaled_opposite (finite_coordinate_compatible_pair _) (elimination_data_of_generators (hu.mono Finset.subset_union_left)) base_bound_of_witness, matrix_family_pairing_comm (witt_lift_matrix_condition W _) x]
  nlinarith [θ.coe_nonneg]

private theorem bilinear_le_union_of_support (hd : Disjoint I J) (hu : supported_on_variables I u) (hx : supported_on_variables I x) (θ : ℝ≥0) :
    matrix_family_bilinear_form (u ⊞₂ θ • finite_coordinate_element W I) x ≤ matrix_family_bilinear_form (u ⊞₂ θ • finite_coordinate_element W (I ∪ J)) x := by
  have base_bound_of_witness := elimination_data_of_generators hx
  have level : matrix_family_bilinear_form x (witt_lift_matrix_condition W (fin_110 I)) + matrix_family_bilinear_form x (finite_coordinate_element W I) = 0 := base_bound_of_witness
  have split := pairing_box_add_of_opposite x (finite_coordinate_element W I) (finite_coordinate_element W J)
  have low := pairing_box_add_of_opposite x u (θ • finite_coordinate_element W (I ∪ J))
  rw [← finite_coordinate_union hd, matrix_family_pairing_comm x (finite_coordinate_element W J), bilinear_eq_zero_of_disjoint_support hd.symm (finite_coordinate_mem_polar J) (supported_on_finite_coordinates J) hx] at split
  rw [matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm x (_ ⊞₂ _), matrix_family_pairing_comm x u] at low
  rw [bilinear_form_add_scaled_opposite (finite_coordinate_compatible_pair _) (elimination_data_of_generators hu) base_bound_of_witness, matrix_family_pairing_comm (witt_lift_matrix_condition W _) x]
  nlinarith [θ.coe_nonneg]

theorem projection_add_of_disjoint (hd : Disjoint I J) (hu : supported_on_variables I u) (θ : ℝ≥0) :
    filtration_level_condition_bounded_filtration_map (fin_110 (I ∪ J)) (u ⊞₂ θ • finite_coordinate_element W (I ∪ J)) = filtration_level_condition_bounded_filtration_map (fin_110 I) (u ⊞₂ θ • finite_coordinate_element W I) := by
  obtain ⟨cone, closed⟩ := box_cone_and_is_closed_of_bounded_parameters (X := W.M.F) (fin_110 (I ∪ J))
  obtain ⟨h_arg_5072, h_arg_11464⟩ := box_cone_and_is_closed_of_bounded_parameters (X := W.M.F) (fin_110 I)
  obtain ⟨mem, sq, -, -, mab_100⟩ := closed_cone_projection_spec cone closed (u ⊞₂ θ • finite_coordinate_element W (I ∪ J))
  obtain ⟨mem₁, sq₁, le₁, -⟩ := closed_cone_projection_spec h_arg_5072 h_arg_11464 (u ⊞₂ θ • finite_coordinate_element W I)
  rw [filtration_level_condition_bounded_filtration_map, filtration_level_condition_bounded_filtration_map]
  set p := proj {y : W.M.F | bou_100 (fin_110 (I ∪ J)) y} (u ⊞₂ θ • finite_coordinate_element W (I ∪ J))
  set p₁ := proj {y : W.M.F | bou_100 (fin_110 I) y} (u ⊞₂ θ • finite_coordinate_element W I)
  have eval_sum_elim_eq_algebra_map_mul : prime_block_transform I p = filtration_level_condition_bounded_filtration_map (fin_110 I) p :=
    prime_block_transform_compatibility hd (finite_coordinate_projection_depends_on I) (finite_coordinate_projection_depends_on J) (bou_100.mono mem (projection_union_relation I J))
  have avg : matrix_family_bilinear_form p (u ⊞₂ θ • finite_coordinate_element W I) ≤ matrix_family_bilinear_form (prime_block_transform I p) (u ⊞₂ θ • finite_coordinate_element W I) :=
    (closed_cone_projection_spec (supported_box_cone_and_closed I).1 (supported_box_cone_and_closed I).2 p).2.2.1 _
      ((supported_box_cone_and_closed I).1.box _ hu _ ((supported_box_cone_and_closed I).1.smul θ _ (supported_on_finite_coordinates I)))
  have down := bilinear_union_le_of_disjoint hd hu mem θ
  have top := le₁ _ (closed_cone_projection_spec h_arg_5072 h_arg_11464 p).1
  have cs := (le_abs_self _).trans (abs_bilinear_form_le_1 p₁ (filtration_level_condition_bounded_filtration_map (fin_110 I) p))
  have short : isi_100 (filtration_level_condition_bounded_filtration_map (fin_110 I) p) ≤ isi_100 p := by
    have := FiniteWeights_9.projection_pythagoras h_arg_5072 h_arg_11464 p
    exact le_of_sq_le_sq (by rw [this]; exact le_add_of_nonneg_right (sq_nonneg _)) (matrix_norm_nonneg _)
  rw [eval_sum_elim_eq_algebra_map_mul, matrix_family_pairing_comm p, matrix_family_pairing_comm (filtration_level_condition_bounded_filtration_map _ _)] at avg
  have norm : isi_100 p ^ 2 ≤ isi_100 p₁ * isi_100 p :=
    sq.symm.trans_le (down.trans (avg.trans (top.trans
      (cs.trans (mul_le_mul_of_nonneg_left short (matrix_norm_nonneg _))))))
  have up := bilinear_le_union_of_support hd hu (bou_100.supported_on_of_depends_on mem₁ (finite_coordinate_projection_depends_on I)) θ
  have close := mab_100 p₁ (bou_100.mono mem₁ (trace_bound_observable_of_projection Finset.subset_union_left))
  refine (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))).symm
  nlinarith [sq_nonneg (isi_100 p - isi_100 p₁)]

theorem projection_add_of_subset (h : I ⊆ J) (hu : supported_on_variables I u) (θ : ℝ≥0) :
    filtration_level_condition_bounded_filtration_map (fin_110 J) (u ⊞₂ θ • finite_coordinate_element W J) = filtration_level_condition_bounded_filtration_map (fin_110 I) (u ⊞₂ θ • finite_coordinate_element W I) := by
  rw [← projection_add_of_disjoint (J := J \ I) Finset.disjoint_sdiff hu θ, Finset.union_sdiff_of_subset h]

theorem finite_projection_filtration_bound (hI : supported_on_variables I u) (blo_104 : supported_on_variables J u) (θ : ℝ≥0) :
    filtration_level_condition_bounded_filtration_map (fin_110 I) (u ⊞₂ θ • finite_coordinate_element W I) = filtration_level_condition_bounded_filtration_map (fin_110 J) (u ⊞₂ θ • finite_coordinate_element W J) :=
  (projection_add_of_subset Finset.subset_union_left hI θ).symm.trans (projection_add_of_subset Finset.subset_union_right blo_104 θ)

theorem finite_coordinate_affine_identity (hd : Disjoint I J) {u₁ finite_index_system_data : W.M.F} (h₁ : supported_on_variables I u₁) (h₂ : supported_on_variables J finite_index_system_data) (θ : ℝ≥0) :
    (u₁ ⊞₂ finite_index_system_data) ⊞₂ θ • finite_coordinate_element W (I ∪ J) = (u₁ ⊞₂ θ • finite_coordinate_element W I) ⊞₂ (finite_index_system_data ⊞₂ θ • finite_coordinate_element W J) := by
  rw [finite_coordinate_union hd, smul_metric_cone_box]
  exact pair_add_interchange (compatible_pair_smul_1 (finite_coordinate_compatible_pair I).symm θ) (compatible_pair_smul_1 (finite_coordinate_compatible_pair J).symm θ)
    ((elimination_data_of_generators h₁).symm.bilinear_rat_smul_left θ) ((finite_coordinate_valuation_data h₂ hd).symm.bilinear_rat_smul_left θ) ((finite_coordinate_valuation_data h₁ hd.symm).symm.bilinear_rat_smul_left θ)
    ((elimination_data_of_generators h₂).symm.bilinear_rat_smul_left θ) (((finite_coordinate_valuation_data (supported_on_finite_coordinates I) hd.symm).symm.smul θ).bilinear_rat_smul_left θ)

theorem projection_filtration_dist_bound (hd : Disjoint I J) {u₁ finite_index_system_data : W.M.F} (h₁ : supported_on_variables I u₁) (h₂ : supported_on_variables J finite_index_system_data) (θ : ℝ≥0)
    (n₁ : mem_polar_cone_1 u₁) (n₁' : mem_polar_cone_1 (filtration_level_condition_bounded_filtration_map (fin_110 I) (u₁ ⊞₂ θ • finite_coordinate_element W I))) :
    dist (filtration_level_condition_bounded_filtration_map (fin_110 (I ∪ J)) ((u₁ ⊞₂ finite_index_system_data) ⊞₂ θ • finite_coordinate_element W (I ∪ J)))
        (filtration_level_condition_bounded_filtration_map (fin_110 I) (u₁ ⊞₂ θ • finite_coordinate_element W I) ⊞₂ filtration_level_condition_bounded_filtration_map (fin_110 J) (finite_index_system_data ⊞₂ θ • finite_coordinate_element W J)) ^ 2 ≤
      2 * dist (u₁ ⊞₂ θ • finite_coordinate_element W I) (filtration_level_condition_bounded_filtration_map (fin_110 I) (u₁ ⊞₂ θ • finite_coordinate_element W I)) *
        isi_100 (exi_148 (filtration_level_condition_bounded_filtration_map (fin_110 J) (finite_index_system_data ⊞₂ θ • finite_coordinate_element W J))) := by
  have on : ∀ {I : Finset prime_measure_index} {u : W.M.F}, supported_on_variables I u → supported_on_variables I (u ⊞₂ θ • finite_coordinate_element W I) := fun {I _} hu =>
    (supported_box_cone_and_closed I).1.box _ hu _ ((supported_box_cone_and_closed I).1.smul θ _ (supported_on_finite_coordinates I))
  have loc := (finite_projection_uniformization I).1
  rw [finite_coordinate_affine_identity hd h₁ h₂, filtration_map_eq_of_mutual_observability (projection_union_relation I J) (observable_relation_pair_1 I J)]
  exact independence_of_disjoint_support hd (finite_coordinate_projection_depends_on I) (finite_coordinate_projection_depends_on J) (on h₁) (on h₂)
    (polar_cone_add_smul_pair (finite_coordinate_compatible_pair I) ⟨mem_polar_cone_of_local loc, (bounded_parameter_set_of_loc loc).parameter_condition_of_loc loc⟩ ⟨finite_coordinate_mem_polar I, I, supported_on_finite_coordinates I⟩ n₁ h₁.the_104 θ).2 n₁'

end Ari_102.PrimeLocalAnalysis.FiniteWeights_1
