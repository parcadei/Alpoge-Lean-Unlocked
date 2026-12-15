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
  have hx' : matrix_family_bilinear_form x n + matrix_family_bilinear_form x n' = 0 := hx
  have h2 : box (θ • n') (θ • n) = 0 := by rw [binary_sum_comm]; exact compatible_pair_smul_1 h θ
  rw [matrix_family_pairing_comm, HomogeneousEliminationData.pairing_box_add_of_opposite h2 (hu.symm.bilinear_rat_smul_left θ) (hx.symm.bilinear_rat_smul_left θ), matrix_family_bilinear_form_smul_right,
    matrix_family_pairing_comm x u, matrix_family_pairing_comm n x]
  linear_combination (θ : ℝ) * hx'

theorem pair_add_interchange (h : n ⊞₂ n' = 0) (h' : m ⊞₂ m' = 0) (hx : HomogeneousEliminationData n n' x) (hy : HomogeneousEliminationData n n' y)
    (hx' : HomogeneousEliminationData m m' x) (hy' : HomogeneousEliminationData m m' y) (hn : HomogeneousEliminationData m m' n) :
    (x ⊞₂ y) ⊞₂ (n ⊞₂ m) = (x ⊞₂ n) ⊞₂ (y ⊞₂ m) := by
  have e : box (box x y) n = box (box x n) y := by rw [binary_sum_comm x y, HomogeneousEliminationData.indep_pair_reassoc h hy hx, binary_sum_comm]
  rw [← HomogeneousEliminationData.indep_pair_reassoc h' (HomogeneousEliminationData.box h' hx' hy') hn, e, HomogeneousEliminationData.indep_pair_reassoc h' (HomogeneousEliminationData.box h' hx' hn) hy']

end Cone

variable {I J : Finset prime_measure_index}

theorem finite_coordinate_projection_depends_on (I : Finset prime_measure_index) : DependsOn (fin_110 I) (I : Set prime_measure_index) :=
  FiniteMeasureModels.finite_coordinate_projection_depends_on I

theorem trace_bound_observable_of_projection (h : I ⊆ J) : observable_relation (fin_110 I) (fin_110 J) :=
  fun _ _ e => funext fun n => congrFun e ⟨n.1, h n.2⟩

theorem projection_union_relation (I J : Finset prime_measure_index) : observable_relation (fin_110 (I ∪ J)) (exi_114 (fin_110 I) (fin_110 J)) :=
  fun _ _ h => funext fun n => (Finset.mem_union.mp n.2).elim
    (fun hn => congrFun (congrArg Prod.fst h) ⟨n, hn⟩)
    fun hn => congrFun (congrArg Prod.snd h) ⟨n, hn⟩

theorem observable_relation_pair_1 (I J : Finset prime_measure_index) : observable_relation (exi_114 (fin_110 I) (fin_110 J)) (fin_110 (I ∪ J)) :=
  fun _ _ h => Prod.ext (funext fun n => congrFun h ⟨n, Finset.mem_union_left J n.2⟩)
    (funext fun n => congrFun h ⟨n, Finset.mem_union_right I n.2⟩)

theorem observable_of_depends_on_coordinates {Γ : Type} {Z : characteristic_locus → Γ} (h : DependsOn Z (I : Set prime_measure_index)) :
    observable_relation Z (fin_110 I) :=
  fun _ _ e => h fun n hn => congrFun e ⟨n, hn⟩

variable {K : Type} [Field K] {W : NormalizedMeasureAction K}

private theorem top_relation_finite_left_continuous (I : Finset prime_measure_index) : (configuration_space.finite_family_element (⊤ : RelationTerm prime_measure_index) I).FiniteLeftContinuousFiltration I := by
  classical exact configuration_space.finite_filtration_of_relation le_top

theorem supported_on_finite_coordinates (I : Finset prime_measure_index) : supported_on_variables I (finite_coordinate_element W I) := supported_of_finite_filtration (top_relation_finite_left_continuous I)

theorem finite_coordinate_mem_polar (I : Finset prime_measure_index) : mem_polar_cone_1 (finite_coordinate_element W I) := mem_polar_cone_of_eventual_residue_model ⟨I, top_relation_finite_left_continuous I⟩

theorem renaming_smul_coordinate {g : residue_coordinate_space} (hg : Renaming g.1 I) : g • finite_coordinate_element W I = finite_coordinate_element W I := by
  classical
  rw [finite_coordinate_element, smul_eq_move_of_eventual_residue_model g ⟨I, top_relation_finite_left_continuous I⟩]
  congr 1; funext t; simp only [configuration_space.move, configuration_space.finite_family_element]; split_ifs
  exacts [by ext a b; unfold RelationTerm.move; simp, by rw [top_inf_eq]; exact hg.move_prefix_image.2,
    by ext; simp only [Setoid.top_def]; trivial]

variable [W.IsDense] {u x : W.M.F}

theorem elimination_data_of_generators (h : supported_on_variables I x) : HomogeneousEliminationData (witt_lift_matrix_condition W (fin_110 I)) (finite_coordinate_element W I) x :=
  (Mri_100.compatible_ring_filtrations.weighted_condition_iff_elimination (finite_coordinate_compatible_pair I)).mp (supported_on_variables.the_104 h)

theorem finite_coordinate_valuation_data (h : supported_on_variables J x) (hd : Disjoint I J) : HomogeneousEliminationData (witt_lift_matrix_condition W (fin_110 I)) (finite_coordinate_element W I) x :=
  (Mri_100.compatible_ring_filtrations.weighted_condition_iff_elimination (finite_coordinate_compatible_pair I)).mp fun a => filtration_pair_compatible_of_finite (supported_on_variables.exists_common_exceptional_integer h hd a)

omit [W.IsDense] in
private theorem supported_of_bounded_parameter {x : W.M.F} (hx : bou_100 (fin_110 I) x) : supported_on_variables I x :=
  fun g _ hg hd' => hx g (Renaming.reindex_eq_self_of_depends_on hg hd'.symm (finite_coordinate_projection_depends_on _))

private theorem bilinear_form_union_of_disjoint (hd : Disjoint I J) {u x : W.M.F} (hu : supported_on_variables I u)
    (hx : supported_on_variables I x) (θ : ℝ≥0) :
    matrix_family_bilinear_form (box u (θ • finite_coordinate_element W I)) x ≤ matrix_family_bilinear_form (box u (θ • finite_coordinate_element W (I ∪ J))) x := by
  have e := bilinear_form_add_scaled_opposite (finite_coordinate_compatible_pair I) (elimination_data_of_generators hu) (elimination_data_of_generators hx) θ
  have blo_104 : matrix_family_bilinear_form x (finite_coordinate_element W J) = 0 := by
    rw [matrix_family_pairing_comm]; exact bilinear_eq_zero_of_disjoint_support hd.symm (finite_coordinate_mem_polar J) (supported_on_finite_coordinates J) hx
  have to_homogeneous_elimination_data : matrix_family_bilinear_form x (witt_lift_matrix_condition W (fin_110 I)) + matrix_family_bilinear_form x (finite_coordinate_element W I) = 0 := elimination_data_of_generators hx
  have evr_100 := pairing_box_add_of_opposite x u (θ • finite_coordinate_element W (I ∪ J))
  have blm_100 := mul_le_mul_of_nonneg_left (pairing_box_add_of_opposite x (finite_coordinate_element W I) (finite_coordinate_element W J)) θ.coe_nonneg
  rw [finite_coordinate_union hd, matrix_family_bilinear_form_smul_right] at evr_100
  rw [finite_coordinate_union hd, e, matrix_family_pairing_comm (box _ _), matrix_family_pairing_comm u, matrix_family_pairing_comm (witt_lift_matrix_condition W (fin_110 I))]
  nlinarith

private theorem bilinear_form_of_disjoint_support (hd : Disjoint I J) {u x : W.M.F} (hu : supported_on_variables I u)
    (hx : bou_100 (fin_110 (I ∪ J)) x) (θ : ℝ≥0) :
    matrix_family_bilinear_form (box u (θ • finite_coordinate_element W (I ∪ J))) x ≤ matrix_family_bilinear_form (box u (θ • finite_coordinate_element W I)) x := by
  have hxo : supported_on_variables (I ∪ J) x := supported_of_bounded_parameter hx
  have e := bilinear_form_add_scaled_opposite (finite_coordinate_compatible_pair (I ∪ J))
    (elimination_data_of_generators fun g I' hg hd' => hu g I' hg (hd'.mono_left Finset.subset_union_left)) (elimination_data_of_generators hxo) θ
  have to_homogeneous_elimination_data : matrix_family_bilinear_form x (witt_lift_matrix_condition W (fin_110 (I ∪ J))) + matrix_family_bilinear_form x (finite_coordinate_element W (I ∪ J)) = 0 := elimination_data_of_generators hxo
  have hpos : 0 ≤ matrix_family_bilinear_form (witt_lift_matrix_condition W (fin_110 J)) x :=
    bilinear_form_nonneg_of_equivariant equivariant_valuation_assignment valuation_matrix_le_self (finite_projection_uniformization J) (bou_100.parameter_condition_of_local hx (FiniteMeasureModels.loc_finite_coordinate_projection _))
  have evr_100 := pairing_box_add_of_opposite x u (θ • finite_coordinate_element W I)
  have blm_100 := pairing_box_add_of_opposite x (witt_lift_matrix_condition W (fin_110 J)) (finite_coordinate_element W (I ∪ J))
  rw [← finite_coordinate_union_eq hd] at blm_100
  rw [matrix_family_bilinear_form_smul_right] at evr_100
  have def_100 := mul_le_mul_of_nonneg_left blm_100 θ.coe_nonneg
  have par_102 : 0 ≤ (θ : ℝ) * matrix_family_bilinear_form x (witt_lift_matrix_condition W (fin_110 J)) := mul_nonneg θ.coe_nonneg (by rwa [matrix_family_pairing_comm])
  rw [e, matrix_family_pairing_comm (box _ _), matrix_family_pairing_comm u, matrix_family_pairing_comm (witt_lift_matrix_condition W (fin_110 (I ∪ J)))]
  nlinarith

theorem projection_add_of_disjoint (hd : Disjoint I J) (hu : supported_on_variables I u) (θ : ℝ≥0) :
    filtration_level_condition_bounded_filtration_map (fin_110 (I ∪ J)) (u ⊞₂ θ • finite_coordinate_element W (I ∪ J)) = filtration_level_condition_bounded_filtration_map (fin_110 I) (u ⊞₂ θ • finite_coordinate_element W I) := by
  obtain ⟨c₁, k₁⟩ : BoxCone {y : W.M.F | bou_100 (fin_110 I) y} ∧ IsClosed _ := fixed_points_box_cone_is_closed _
  obtain ⟨c₂, k₂⟩ : BoxCone {y : W.M.F | bou_100 (fin_110 (I ∪ J)) y} ∧ IsClosed _ := fixed_points_box_cone_is_closed _
  obtain ⟨extension_set_of_finset, h_loc_10895⟩ := supported_box_cone_and_closed (X := W.M.F) I
  set zero_mem_ideal := box u (θ • finite_coordinate_element W I)
  have pc := closed_cone_projection_spec c₂ k₂ (box u (θ • finite_coordinate_element W (I ∪ J)))
  have pc₁ := closed_cone_projection_spec c₁ k₁ zero_mem_ideal
  change proj {y : W.M.F | bou_100 (fin_110 (I ∪ J)) y} _ = proj {y | bou_100 (fin_110 I) y} zero_mem_ideal
  set p := proj {y : W.M.F | bou_100 (fin_110 (I ∪ J)) y} _
  set p₁ := proj {y | bou_100 (fin_110 I) y} zero_mem_ideal
  have hp₁ : bou_100 (fin_110 (I ∪ J)) p₁ := bou_100.mono pc₁.1 (trace_bound_observable_of_projection Finset.subset_union_left)
  have hq : proj {y | supported_on_variables I y} p = proj {y | bou_100 (fin_110 I) y} p :=
    prime_block_transform_compatibility hd (finite_coordinate_projection_depends_on I) (finite_coordinate_projection_depends_on J) (bou_100.mono pc.1 (projection_union_relation I J))
  have local_property_of_uniform_presentations := closed_cone_projection_spec extension_set_of_finset h_loc_10895 p
  have hsq := FiniteWeights_9.projection_pythagoras extension_set_of_finset h_loc_10895 p
  rw [hq] at local_property_of_uniform_presentations hsq
  set q := proj {y | bou_100 (fin_110 I) y} p
  have s1 := bilinear_form_of_disjoint_support hd hu pc.1 θ
  rw [pc.2.1] at s1
  have s2 := local_property_of_uniform_presentations.2.2.1 zero_mem_ideal (extension_set_of_finset.box _ hu _ (extension_set_of_finset.smul θ _ (supported_on_finite_coordinates I)))
  have mul_vec_eq_zero_of_det_ne_zero := pc₁.2.2.1 q (closed_cone_projection_spec c₁ k₁ p).1
  have determinant_product_equations_of_pos := pairing_mixed_sub_le p₁ 0 q 0
  simp only [bilinear_form_zero_left, bilinear_form_zero_right, sub_zero, add_zero] at determinant_product_equations_of_pos
  change matrix_family_bilinear_form p₁ q ≤ isi_100 p₁ * isi_100 q at determinant_product_equations_of_pos
  have h_loc_2599 : supported_on_variables I p₁ := bounded_filtration_map_supported (finite_coordinate_projection_depends_on I) zero_mem_ideal
  have t1 := bilinear_form_union_of_disjoint hd hu h_loc_2599 θ
  rw [pc₁.2.1] at t1
  have t2 := pc.2.2.1 p₁ hp₁
  rw [matrix_family_pairing_comm p zero_mem_ideal, matrix_family_pairing_comm q zero_mem_ideal] at s2
  have hqp : isi_100 q ≤ isi_100 p := by nlinarith [sq_nonneg (dist p q), matrix_norm_nonneg q, matrix_norm_nonneg p]
  have hpp : isi_100 p ≤ isi_100 p₁ := by
    nlinarith [mul_le_mul_of_nonneg_left hqp (matrix_norm_nonneg p₁), matrix_norm_nonneg p, matrix_norm_nonneg p₁]
  have has_deriv_at_linear_mul_difference : dist p p₁ ^ 2 ≤ 0 := by
    nlinarith [dist_sq_eq_symm_integral p p₁, mul_le_mul hpp hpp (matrix_norm_nonneg p) (matrix_norm_nonneg p₁)]
  exact dist_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm has_deriv_at_linear_mul_difference (sq_nonneg _)))

theorem projection_add_of_subset (h : I ⊆ J) (hu : supported_on_variables I u) (θ : ℝ≥0) :
    filtration_level_condition_bounded_filtration_map (fin_110 J) (u ⊞₂ θ • finite_coordinate_element W J) = filtration_level_condition_bounded_filtration_map (fin_110 I) (u ⊞₂ θ • finite_coordinate_element W I) := by
  have e := projection_add_of_disjoint (W := W) (J := J \ I) Finset.disjoint_sdiff hu θ
  rwa [Finset.union_sdiff_of_subset h] at e

theorem finite_projection_filtration_bound (hI : supported_on_variables I u) (blo_104 : supported_on_variables J u) (θ : ℝ≥0) :
    filtration_level_condition_bounded_filtration_map (fin_110 I) (u ⊞₂ θ • finite_coordinate_element W I) = filtration_level_condition_bounded_filtration_map (fin_110 J) (u ⊞₂ θ • finite_coordinate_element W J) :=
  (projection_add_of_subset Finset.subset_union_left hI θ).symm.trans (projection_add_of_subset Finset.subset_union_right blo_104 θ)

theorem finite_coordinate_affine_identity (hd : Disjoint I J) {u₁ finite_index_system_data : W.M.F} (h₁ : supported_on_variables I u₁) (h₂ : supported_on_variables J finite_index_system_data)
    (θ : ℝ≥0) :
    (u₁ ⊞₂ finite_index_system_data) ⊞₂ θ • finite_coordinate_element W (I ∪ J) = (u₁ ⊞₂ θ • finite_coordinate_element W I) ⊞₂ (finite_index_system_data ⊞₂ θ • finite_coordinate_element W J) := by
  have o (I : Finset prime_measure_index) : box (θ • finite_coordinate_element W I) (θ • witt_lift_matrix_condition W (fin_110 I)) = 0 := by
    rw [binary_sum_comm]; exact compatible_pair_smul_1 (finite_coordinate_compatible_pair I) θ
  have hn := (finite_coordinate_valuation_data (supported_on_finite_coordinates (W := W) I) hd.symm).smul θ
  rw [finite_coordinate_union hd, smul_metric_cone_box]
  exact pair_add_interchange (o I) (o J) ((elimination_data_of_generators h₁).symm.bilinear_rat_smul_left θ) ((finite_coordinate_valuation_data h₂ hd).symm.bilinear_rat_smul_left θ)
    ((finite_coordinate_valuation_data h₁ hd.symm).symm.bilinear_rat_smul_left θ) ((elimination_data_of_generators h₂).symm.bilinear_rat_smul_left θ) (hn.symm.bilinear_rat_smul_left θ)

theorem projection_filtration_dist_bound (hd : Disjoint I J) {u₁ finite_index_system_data : W.M.F} (h₁ : supported_on_variables I u₁) (h₂ : supported_on_variables J finite_index_system_data)
    (θ : ℝ≥0) (n₁ : mem_polar_cone_1 u₁) (n₁' : mem_polar_cone_1 (filtration_level_condition_bounded_filtration_map (fin_110 I) (u₁ ⊞₂ θ • finite_coordinate_element W I))) :
    dist (filtration_level_condition_bounded_filtration_map (fin_110 (I ∪ J)) ((u₁ ⊞₂ finite_index_system_data) ⊞₂ θ • finite_coordinate_element W (I ∪ J)))
        (filtration_level_condition_bounded_filtration_map (fin_110 I) (u₁ ⊞₂ θ • finite_coordinate_element W I) ⊞₂ filtration_level_condition_bounded_filtration_map (fin_110 J) (finite_index_system_data ⊞₂ θ • finite_coordinate_element W J)) ^ 2 ≤
      2 * dist (u₁ ⊞₂ θ • finite_coordinate_element W I) (filtration_level_condition_bounded_filtration_map (fin_110 I) (u₁ ⊞₂ θ • finite_coordinate_element W I)) *
        isi_100 (exi_148 (filtration_level_condition_bounded_filtration_map (fin_110 J) (finite_index_system_data ⊞₂ θ • finite_coordinate_element W J))) := by
  have hloc := FiniteMeasureModels.loc_finite_coordinate_projection I
  rw [finite_coordinate_affine_identity hd h₁ h₂ θ, filtration_map_eq_of_mutual_observability (projection_union_relation I J) (observable_relation_pair_1 I J)]
  exact independence_of_disjoint_support hd (finite_coordinate_projection_depends_on I) (finite_coordinate_projection_depends_on J)
    ((supported_box_cone_and_closed I).1.box _ h₁ _ ((supported_box_cone_and_closed I).1.smul θ _ (supported_on_finite_coordinates I)))
    ((supported_box_cone_and_closed J).1.box _ h₂ _ ((supported_box_cone_and_closed J).1.smul θ _ (supported_on_finite_coordinates J)))
    (polar_cone_add_smul_pair (finite_coordinate_compatible_pair I) ⟨mem_polar_cone_of_local hloc, I, supported_of_bounded_parameter (bounded_parameter_set_of_loc hloc)⟩
      ⟨finite_coordinate_mem_polar I, I, supported_on_finite_coordinates I⟩ n₁ (supported_on_variables.the_104 h₁) θ).2 n₁'

end Ari_102.PrimeLocalAnalysis.FiniteWeights_1
