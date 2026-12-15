module

public import P.BoundedParameterSetOfLoc_M68071

public import P.ExistsCommonExceptionalInteger_M40893

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.PrimeLocalAnalysis

open MetricCone Had_100

variable {K : Type} [Field K] {W : NormalizedMeasureAction K} {Γ Δ : Type}

section IndexedClassPresentation

variable {I J : Finset prime_measure_index}

private theorem configuration_projection_formula (I : Finset prime_measure_index) : witt_lift_matrix_condition W (fin_110 I) = W.F (configuration_space.F (exists_integral_tuple_of_valuation_bound I)) := by
  rw [witt_lift_matrix_condition, ker_finite_coordinate_projection]

private theorem finite_coordinate_elimination {I D : Finset prime_measure_index} {x : configuration_space prime_measure_index} (hx : x.FiniteLeftContinuousFiltration I)
    (h : Disjoint I D) : HomogeneousEliminationData (witt_lift_matrix_condition W (fin_110 D)) (finite_coordinate_element W D) (W.F x) := by
  rw [configuration_projection_formula]
  show matrix_family_bilinear_form (W.F x) (W.F (configuration_space.F (exists_integral_tuple_of_valuation_bound D))) + matrix_family_bilinear_form (W.F x) (W.F (configuration_space.finite_family_element ⊤ D)) = 0
  rw [W.pairing_eq_zero_of_disjoint_support hx (configuration_space.filtration_of_evaluation_condition le_rfl) h, W.pairing_eq_zero_of_disjoint_support hx (configuration_space.finite_filtration_of_relation le_top) h, add_zero]

private theorem elimination_of_disjoint {I D : Finset prime_measure_index} (h : Disjoint I D) :
    HomogeneousEliminationData (witt_lift_matrix_condition W (fin_110 D)) (finite_coordinate_element W D) (witt_lift_matrix_condition W (fin_110 I)) :=
  configuration_projection_formula (W := W) I ▸ finite_coordinate_elimination (configuration_space.filtration_of_evaluation_condition le_rfl) h

theorem valuation_projection_union (hd : Disjoint I J) : witt_lift_matrix_condition W (fin_110 (I ∪ J)) = witt_lift_matrix_condition W (fin_110 I) ⊞₂ witt_lift_matrix_condition W (fin_110 J) := by
  rw [← (independent_sum_and_orthogonality (indep_of_disjoint_supports (FiniteMeasureModels.finite_coordinate_projection_depends_on I)
    (FiniteMeasureModels.finite_coordinate_projection_depends_on J) hd)).1, witt_lift_matrix_condition, witt_lift_matrix_condition, ker_pair_eq_inf, ker_finite_coordinate_projection, ker_finite_coordinate_projection, ker_finite_coordinate_projection, integral_bound_meet]

theorem finite_coordinate_union (hd : Disjoint I J) : finite_coordinate_element W (I ∪ J) = finite_coordinate_element W I ⊞₂ finite_coordinate_element W J := by
  refine (congrArg W.F (funext fun t => ?_)).trans <|
    W.add I J _ _ (configuration_space.finite_filtration_of_relation le_top) (configuration_space.finite_filtration_of_relation le_top) hd
  simp only [configuration_space.finite_family_element, configuration_space.add, exceptional_integer_union]; split_ifs <;> first | rfl | simp

theorem finite_coordinate_compatible_pair (I : Finset prime_measure_index) : Mri_100.compatible_ring_filtrations (witt_lift_matrix_condition W (fin_110 I)) (finite_coordinate_element W I) :=
  configuration_projection_formula (W := W) I ▸ W.configuration_filtration_compatible I

theorem finite_coordinate_union_eq (hd : Disjoint I J) : finite_coordinate_element W I = witt_lift_matrix_condition W (fin_110 J) ⊞₂ finite_coordinate_element W (I ∪ J) := by
  rw [finite_coordinate_union hd, binary_sum_comm]
  exact (HomogeneousEliminationData.presentation_support_restriction ((binary_sum_comm _ _).trans (finite_coordinate_compatible_pair J))
    (finite_coordinate_elimination (configuration_space.finite_filtration_of_relation le_top) hd).symm).symm

theorem residue_reindex_of_coordinate_agreement (hd : Disjoint I J) : witt_lift_matrix_condition W (fin_110 I) = witt_lift_matrix_condition W (fin_110 (I ∪ J)) ⊞₂ finite_coordinate_element W J := by
  rw [valuation_projection_union hd]; exact (HomogeneousEliminationData.presentation_support_restriction (finite_coordinate_compatible_pair J) (elimination_of_disjoint hd)).symm

theorem filtration_pair_of_configuration {S : W.M.Sub Unit} (h : S ∈ W.M.SubspaceDivisorData (configuration_subspaces configuration_space.EventualResidueModel W.F I) Unit) :
    Mri_100.filtration_pair_compatible_1 (witt_lift_matrix_condition W (fin_110 I)) (finite_coordinate_element W I) S := by
  rw [configuration_projection_formula]
  refine Fin_101.filtration_pair_of_subspace_divisor (W.configuration_filtration_compatible I) (W.eventual_residue_invariants ⟨I, configuration_space.filtration_of_evaluation_condition le_rfl⟩).1 ?_ h
  rintro U ⟨x, a, -, hx, rfl⟩
  simpa only [configuration_space.add_zero_and_zero_add] using
    W.configuration_add_relation hx (configuration_space.empty_configuration_filtration (I := ∅)) (Finset.disjoint_empty_right I) a

theorem filtration_pair_compatible_of_finite {S : W.M.Sub Unit} (h : finite_prime_integrability_condition W I S) :
    Mri_100.filtration_pair_compatible_1 (witt_lift_matrix_condition W (fin_110 I)) (finite_coordinate_element W I) S := by
  rw [configuration_projection_formula]
  refine Fin_101.filtration_pair_of_subspace_divisor (W.configuration_filtration_compatible I) (W.eventual_residue_invariants ⟨I, configuration_space.filtration_of_evaluation_condition le_rfl⟩).1 ?_ h
  rintro U ⟨I', hd, x, a, -, hx, rfl⟩
  simpa only [configuration_space.add_comm', configuration_space.add_zero_and_zero_add] using W.configuration_add_relation (configuration_space.empty_configuration_filtration (I := I)) hx hd a

theorem supported_on_variables.the_104 [W.IsDense] {y : W.M.F} (h : supported_on_variables I y) :
    Mri_100.weighted_witt_matrix_condition (witt_lift_matrix_condition W (fin_110 I)) (finite_coordinate_element W I) y := by
  obtain ⟨α, α₀, α₁⟩ := NormalizedMeasureAction.IsDense.exi_138 W
  rw [(finite_coordinate_compatible_pair I).weighted_condition_iff_elimination]
  refine (is_closed_homogeneous_elimination_locus _ _).closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨J, z, hz, -, differential_membership_iff⟩ := exists_configuration_approximation y (half_pos hε)
  have hID : Disjoint I (J \ I) := Finset.disjoint_sdiff
  have h_loc_16357 := finite_coordinate_compatible_pair (W := W) (J \ I)
  have h_loc_14411 : Mri_100.compatible_ring_filtrations (finite_coordinate_element W (J \ I)) (witt_lift_matrix_condition W (fin_110 (J \ I))) := (binary_sum_comm _ _).trans h_loc_16357
  have h_loc_8521 := finite_coordinate_compatible_pair (W := W) (I ∪ J \ I)
  have pm := valuation_projection_union (W := W) hID ▸ HomogeneousEliminationData.box h_loc_16357 (elimination_of_disjoint hID) (elimination_data_of_sum_eq_zero h_loc_16357)
  have pm' := finite_coordinate_union (W := W) hID ▸
    HomogeneousEliminationData.box h_loc_16357 (finite_coordinate_elimination (configuration_space.finite_filtration_of_relation le_top) hID) (elimination_data_of_sum_eq_zero h_loc_14411).symm
  have h_loc_3200 := Fin_101.weighted_matrix_condition_transfer_1 α₀ α₁ h_loc_16357
    (configuration_projection_formula (W := W) _ ▸ (W.eventual_residue_invariants ⟨_, configuration_space.filtration_of_evaluation_condition le_rfl⟩).1) h_loc_8521
    (h_loc_16357.weighted_condition_iff_elimination.2 pm) (h_loc_16357.weighted_condition_iff_elimination.2 pm') (filtration_pair_compatible_of_finite <| supported_on_variables.exists_common_exceptional_integer h hID.symm ·)
  have permuted_coordinate_valuation_gap := MetricCone.orthogonal_sum_compatibility h_loc_14411 h_loc_8521 pm.symm pm'.symm
  have the_104 := (show Mri_100.compatible_ring_filtrations _ _ from permuted_coordinate_valuation_gap.1).weighted_condition_iff_elimination.2
    (permuted_coordinate_valuation_gap.2 _ (h_loc_16357.weighted_condition_iff_elimination.1 h_loc_3200).symm (Had_100.proj_mem (nonempty_closed_convex_elimination_locus h_loc_8521) y))
  rw [← residue_reindex_of_coordinate_agreement hID, binary_sum_comm, ← finite_coordinate_union_eq hID] at the_104
  refine ⟨_, (finite_coordinate_compatible_pair I).weighted_condition_iff_elimination.1 the_104, (Had_100.dist_proj_le (nonempty_closed_convex_elimination_locus h_loc_8521) y
    (h_loc_8521.weighted_condition_iff_elimination.1 fun t => filtration_pair_of_configuration (Fin_101.subspace_divisor_of_le (residue_model_set_mono ?_)
      (Fin_101.generated_sublattice_mem_divisor_data_1 (differential_membership_iff t))))).trans_lt (hz.trans_lt (half_lt_self hε))⟩
  rw [Finset.union_sdiff_self_eq_union]; exact Finset.subset_union_right

end IndexedClassPresentation

namespace FilteredNilpotentGenerators

private theorem move_bot (g : residue_coordinate_space) : (⊥ : RelationTerm prime_measure_index).move g.1 = ⊥ :=
  Setoid.ext fun a b => by rw [RelationTerm.move]; simp

private theorem move_top (g : residue_coordinate_space) : (⊤ : RelationTerm prime_measure_index).move g.1 = ⊤ :=
  Setoid.ext fun a b => by rw [RelationTerm.move]

theorem Is.top {B : FilteredNilpotentGenerators} {Z : characteristic_locus → Γ} (h : B.Is Z) : B.top W = witt_lift_matrix_condition W Z := by
  simp only [FilteredNilpotentGenerators.top, witt_lift_matrix_condition, show Setoid.ker Z = B.exists_complex_lattice_realization from h]

theorem residue_reindex_of_coordinate_agreement (B : FilteredNilpotentGenerators) : B.top W = B.g • witt_lift_matrix_condition W (fin_110 B.I) := by
  rw [smul_local_observable B.g (FiniteMeasureModels.loc_finite_coordinate_projection B.I)]
  simp only [FilteredNilpotentGenerators.top, witt_lift_matrix_condition, ker_reindex_eq_move, ker_finite_coordinate_projection, FilteredNilpotentGenerators.exists_complex_lattice_realization]

theorem adj_100 (B : FilteredNilpotentGenerators) : Mri_100.compatible_ring_filtrations (B.top W) (B.exi_106 W) :=
  (FilteredNilpotentGenerators.residue_reindex_of_coordinate_agreement (W := W) B) ▸ compatible_pair_smul B.g (finite_coordinate_compatible_pair B.I)

theorem moved_locus_eq_smul (g : residue_coordinate_space) (B : FilteredNilpotentGenerators) :
    (B.move g).top W = g • B.top W ∧ (B.move g).exi_106 W = g • B.exi_106 W := by
  simp [FilteredNilpotentGenerators.residue_reindex_of_coordinate_agreement, FilteredNilpotentGenerators.exi_106, FilteredNilpotentGenerators.move, mul_smul]

theorem counterexample_condition_congr {B B' : FilteredNilpotentGenerators} (h : B.local_orbit_comparison = B'.local_orbit_comparison) : B.exi_106 W = B'.exi_106 W := by
  simp only [FilteredNilpotentGenerators.exi_106, finite_coordinate_element]; repeat rw [smul_eq_move_of_eventual_residue_model _ ⟨_, configuration_space.finite_filtration_of_relation le_top⟩]
  congr 1; funext t; simp only [configuration_space.move, configuration_space.finite_family_element, top_inf_eq]
  split_ifs <;> first | exact h | rw [move_bot, move_bot] | rw [move_top, move_top]

theorem polynomial_criterion_iff {B B' : FilteredNilpotentGenerators} (h : B.exists_complex_lattice_realization = B'.exists_complex_lattice_realization) (h' : B.local_orbit_comparison = B'.local_orbit_comparison) (y : W.M.F) :
    B.uniform_polynomial_criterion W y ↔ B'.uniform_polynomial_criterion W y := by
  suffices ∀ {B B' : FilteredNilpotentGenerators}, B.exists_complex_lattice_realization = B'.exists_complex_lattice_realization → B.local_orbit_comparison = B'.local_orbit_comparison → FilteredNilpotentGenerators.uniform_polynomial_criterion W B y → FilteredNilpotentGenerators.uniform_polynomial_criterion W B' y from
    ⟨this h h', this h.symm h'.symm⟩
  intro B B' wed_100 hc hy
  have back {V U} (e : RelationTerm.move B.g.1 V = RelationTerm.move B'.g.1 U) : RelationTerm.move (B'.g⁻¹ * B.g).1 V = U :=
    (congrArg (RelationTerm.move (B'.g⁻¹).1) e).trans (congrArg (RelationTerm.move ·.1 U) (inv_mul_cancel B'.g))
  simpa only [FilteredNilpotentGenerators.uniform_polynomial_criterion, smul_smul, mul_assoc, mul_inv_cancel, mul_one] using
    finite_prime_integrable_all_steps.move (back wed_100) (back hc) hy

theorem power_series_evaluation_conditions (B : FilteredNilpotentGenerators) : B.power_series_evaluation_condition (B.top W) ∧ B.power_series_evaluation_condition (B.exi_106 W) := by
  simp only [FilteredNilpotentGenerators.power_series_evaluation_condition, FilteredNilpotentGenerators.residue_reindex_of_coordinate_agreement, FilteredNilpotentGenerators.exi_106, inv_smul_smul, witt_lift_matrix_condition, ker_finite_coordinate_projection, finite_coordinate_element]
  exact ⟨supported_of_finite_filtration (configuration_space.filtration_of_evaluation_condition le_rfl), supported_of_finite_filtration (configuration_space.finite_filtration_of_relation le_top)⟩

theorem MatrixSplittingConditions.symm {B B₁ B₂ : FilteredNilpotentGenerators} (h : B.MatrixSplittingConditions B₁ B₂) : B.MatrixSplittingConditions B₂ B₁ := by
  obtain ⟨g, I, J, hd, a, b, c, d, e, f⟩ := h
  exact ⟨g, J, I, hd.symm, c, d, a, b, by rwa [Finset.union_comm], by rwa [Finset.union_comm]⟩

theorem MatrixSplittingConditions.level_seven_fiber_relations {B B₁ B₂ : FilteredNilpotentGenerators} (h : B.MatrixSplittingConditions B₁ B₂) : B.top W = B₁.top W ⊞₂ B₂.top W ∧
    B.exi_106 W = B₁.exi_106 W ⊞₂ B₂.exi_106 W ∧ B₁.exi_106 W = B₂.top W ⊞₂ B.exi_106 W := by
  obtain ⟨g, I₁, I₂, hd, h₁, h₁', h₂, h₂', h, h'⟩ := h
  have top {C : FilteredNilpotentGenerators} {I : Finset prime_measure_index} (wed_100 : C.exists_complex_lattice_realization = ({ g := g, I := I } : FilteredNilpotentGenerators).exists_complex_lattice_realization) :
      C.top W = g • witt_lift_matrix_condition W (fin_110 I) := by simp only [FilteredNilpotentGenerators.top, wed_100]; exact FilteredNilpotentGenerators.residue_reindex_of_coordinate_agreement _
  have neg {C : FilteredNilpotentGenerators} {I : Finset prime_measure_index} (hc : C.local_orbit_comparison = ({ g := g, I := I } : FilteredNilpotentGenerators).local_orbit_comparison) :
      C.exi_106 W = g • finite_coordinate_element W I := FilteredNilpotentGenerators.counterexample_condition_congr hc
  refine ⟨?_, ?_, ?_⟩
  · rw [top h, top h₁, top h₂, PrimeLocalAnalysis.valuation_projection_union hd, smul_box_add]
  · rw [neg h', neg h₁', neg h₂', PrimeLocalAnalysis.finite_coordinate_union hd, smul_box_add]
  · rw [neg h₁', top h₂, neg h', PrimeLocalAnalysis.finite_coordinate_union_eq hd, smul_box_add]

theorem MatrixSplittingConditions.on {B B₁ B₂ : FilteredNilpotentGenerators} (h : B.MatrixSplittingConditions B₁ B₂) {y : W.M.F} (hy : B₁.power_series_evaluation_condition y) : B.power_series_evaluation_condition y := by
  obtain ⟨g, I₁, I₂, hd, h₁, h₁', h₂, h₂', h, h'⟩ := h
  exact (relation_congr h h' y).2 fun k I' hr hdis =>
    (relation_congr h₁ h₁' y).1 hy k I' hr (hdis.mono_left Finset.subset_union_left)

theorem MatrixSplittingConditions.exists_common_exceptional_integer {B B₁ B₂ : FilteredNilpotentGenerators} (h : B.MatrixSplittingConditions B₁ B₂) {y : W.M.F} (hy : B.uniform_polynomial_criterion W y) :
    B₁.uniform_polynomial_criterion W y := by
  obtain ⟨g, I₁, I₂, hd, h₁, h₁', h₂, h₂', h, h'⟩ := h
  exact (FilteredNilpotentGenerators.polynomial_criterion_iff h₁ h₁' y).2
    (finite_prime_integrable_all_steps.mono ((FilteredNilpotentGenerators.polynomial_criterion_iff h h' y).1 hy) Finset.subset_union_left)

theorem polynomial_criterion_closed_box_cone (B : FilteredNilpotentGenerators) : BoxCone {y | B.uniform_polynomial_criterion W y} ∧ IsClosed {y | B.uniform_polynomial_criterion W y} := by
  obtain ⟨cone, closed⟩ := prime_support_closed_box_cone (W := W) B.I
  refine ⟨⟨?_, fun c x hx => ?_, fun x hx y hy => ?_⟩,
    closed.preimage (isometry_smul W.M.F B.g⁻¹).continuous⟩
  · exact (pri_109 (X := W.M.F) B.g⁻¹ ▸ cone.zero :)
  · exact (residue_smul_comm W B.g⁻¹ c x ▸ cone.smul c _ hx :)
  · exact (smul_box_add B.g⁻¹ x y ▸ cone.box _ hx _ hy :)

private theorem weighted_matrix_top {B : FilteredNilpotentGenerators} {y : W.M.F}
    (h : Mri_100.weighted_witt_matrix_condition (witt_lift_matrix_condition W (fin_110 B.I)) (finite_coordinate_element W B.I) (B.g⁻¹ • y)) : Mri_100.weighted_witt_matrix_condition (B.top W) (B.exi_106 W) y := by
  have exists_full_root_presentation := weighted_matrix_condition_smul B.g h
  rwa [smul_inv_smul, ← FilteredNilpotentGenerators.residue_reindex_of_coordinate_agreement] at exists_full_root_presentation

theorem local_affine_relation {B : FilteredNilpotentGenerators} {y : W.M.F} (h : B.uniform_polynomial_criterion W y) : Mri_100.weighted_witt_matrix_condition (B.top W) (B.exi_106 W) y :=
  weighted_matrix_top fun a => filtration_pair_compatible_of_finite (h a)

end FilteredNilpotentGenerators

variable [W.IsDense]

theorem FilteredNilpotentGenerators.MatrixSplittingConditions.uniform_criterion_of_series_eval {B B₁ B₂ : FilteredNilpotentGenerators} (h : B.MatrixSplittingConditions B₁ B₂) {y : W.M.F} (hy : B₂.power_series_evaluation_condition y) :
    B₁.uniform_polynomial_criterion W y := by
  obtain ⟨g, I₁, I₂, hd, h₁, h₁', h₂, h₂', h, h'⟩ := h
  exact (FilteredNilpotentGenerators.polynomial_criterion_iff h₁ h₁' y).2 (supported_on_variables.exists_common_exceptional_integer ((FilteredNilpotentGenerators.relation_congr h₂ h₂' y).1 hy) hd)

theorem bou_100.exists_common_exceptional_integer {Z : characteristic_locus → Γ} {y : W.M.F} (h : bou_100 Z y) {B : FilteredNilpotentGenerators} (int_109 : B.filtered_generator_condition Z) : B.uniform_polynomial_criterion W y := by
  obtain ⟨⟨J, blo_104⟩, hle⟩ := FiniteMeasureModels.move_inverse_eq_indices B ▸ FiniteMeasureModels.filtered_generator_move int_109 B.g⁻¹
  have dep : DependsOn (prime_power_lift_condition_reindex B.g⁻¹ Z) ((J \ B.I : Finset prime_measure_index) : Set prime_measure_index) :=
    depends_on_iff_kernel_condition.2 (show exists_integral_tuple_of_valuation_bound (J \ B.I) ≤ _ from
      integral_exceptional_join J B.I ▸ sup_le (depends_on_iff_kernel_condition.1 blo_104) hle)
  exact supported_on_variables.exists_common_exceptional_integer (fun k I' hr hdis =>
    bou_100.smul h B.g⁻¹ k (Renaming.reindex_eq_self_of_depends_on hr hdis.symm dep))
    (Finset.disjoint_sdiff : Disjoint B.I (J \ B.I))

theorem FilteredNilpotentGenerators.weighted_condition_of_power_series {B : FilteredNilpotentGenerators} {y : W.M.F} (h : B.power_series_evaluation_condition y) : Mri_100.weighted_witt_matrix_condition (B.top W) (B.exi_106 W) y :=
  FilteredNilpotentGenerators.weighted_matrix_top (supported_on_variables.the_104 h)

theorem FilteredNilpotentGenerators.bilinear_form_add {B : FilteredNilpotentGenerators} {x y : W.M.F} (hx : B.power_series_evaluation_condition x) (hy : B.power_series_evaluation_condition y) :
    matrix_family_bilinear_form (B.top W) (x ⊞₂ y) = matrix_family_bilinear_form (B.top W) x + matrix_family_bilinear_form (B.top W) y :=
  Mri_100.compatible_ring_filtrations.pairing_add_of_complementary (FilteredNilpotentGenerators.adj_100 B) (FilteredNilpotentGenerators.weighted_condition_of_power_series hx) (FilteredNilpotentGenerators.weighted_condition_of_power_series hy)

theorem bilinear_form_add [Fintype Γ] {E : characteristic_locus → Γ} (hE : siegel_uniformization_1 E) {x y : W.M.F} (hx : bou_100 E x)
    (hy : bou_100 E y) :
    matrix_family_bilinear_form (witt_lift_matrix_condition W E) (x ⊞₂ y) = matrix_family_bilinear_form (witt_lift_matrix_condition W E) x + matrix_family_bilinear_form (witt_lift_matrix_condition W E) y := by
  obtain ⟨I, hI⟩ := hE.1
  obtain ⟨B, hB, -⟩ := siegel_uniformization_1.periodic_relation_of_coefficients hE <| indep_of_disjoint_supports
    (Z' := fun _ => ()) (I' := ∅) hI (fun _ _ _ => rfl) I.disjoint_empty_right
  rw [← FilteredNilpotentGenerators.Is.top hB]
  exact FilteredNilpotentGenerators.bilinear_form_add (bou_100.on hx hB.ge) (bou_100.on hy hB.ge)

end Ari_102.PrimeLocalAnalysis
