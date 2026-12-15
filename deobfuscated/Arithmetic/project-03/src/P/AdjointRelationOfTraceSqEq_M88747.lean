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
private theorem integral_tuple_filtration (I : Finset prime_measure_index) : (configuration_space.F (exists_integral_tuple_of_valuation_bound I)).FiniteLeftContinuousFiltration I := configuration_space.filtration_of_evaluation_condition le_rfl
private theorem finite_family_left_continuous_filtration (I : Finset prime_measure_index) : (configuration_space.finite_family_element ⊤ I).FiniteLeftContinuousFiltration I := configuration_space.finite_filtration_of_relation le_top

private theorem configuration_add_eq_union (I J : Finset prime_measure_index) :
    (configuration_space.F (exists_integral_tuple_of_valuation_bound I)).add (configuration_space.F (exists_integral_tuple_of_valuation_bound J)) = configuration_space.F (exists_integral_tuple_of_valuation_bound (I ∪ J)) := by
  funext t
  simp only [configuration_space.add, configuration_space.F, integral_bound_meet]
  split_ifs <;> simp
private theorem finite_family_sup_eq_union (I J : Finset prime_measure_index) : (configuration_space.finite_family_element ⊤ I).add (configuration_space.finite_family_element ⊤ J) = configuration_space.finite_family_element ⊤ (I ∪ J) := by
  funext t
  simp only [configuration_space.add, configuration_space.finite_family_element, exceptional_integer_union, top_inf_eq]
  split_ifs with h₀ h₁ h₁
  exacts [bot_sup_eq _, rfl, absurd (h₁.trans (by norm_num)) h₀, top_inf_eq _]

theorem valuation_projection_union (hd : Disjoint I J) : witt_lift_matrix_condition W (fin_110 (I ∪ J)) = witt_lift_matrix_condition W (fin_110 I) ⊞₂ witt_lift_matrix_condition W (fin_110 J) :=
  (congrArg W.F (configuration_add_eq_union I J)).symm.trans (W.add I J _ _ (integral_tuple_filtration I) (integral_tuple_filtration J) hd)
theorem finite_coordinate_union (hd : Disjoint I J) : finite_coordinate_element W (I ∪ J) = finite_coordinate_element W I ⊞₂ finite_coordinate_element W J :=
  (congrArg W.F (finite_family_sup_eq_union I J)).symm.trans (W.add I J _ _ (finite_family_left_continuous_filtration I) (finite_family_left_continuous_filtration J) hd)
theorem finite_coordinate_compatible_pair (I : Finset prime_measure_index) : Mri_100.compatible_ring_filtrations (witt_lift_matrix_condition W (fin_110 I)) (finite_coordinate_element W I) := W.configuration_filtration_compatible I
private theorem finite_projection_compatibility {x : configuration_space prime_measure_index} (h : x.FiniteLeftContinuousFiltration I) (hd : Disjoint I J) :
    HomogeneousEliminationData (witt_lift_matrix_condition W (fin_110 J)) (finite_coordinate_element W J) (W.F x) :=
  (congrArg₂ (· + ·) (W.pairing_eq_zero_of_disjoint_support h (integral_tuple_filtration J) hd) (W.pairing_eq_zero_of_disjoint_support h (finite_family_left_continuous_filtration J) hd)).trans (add_zero 0)
theorem finite_coordinate_union_eq (hd : Disjoint I J) : finite_coordinate_element W I = witt_lift_matrix_condition W (fin_110 J) ⊞₂ finite_coordinate_element W (I ∪ J) := by
  rw [finite_coordinate_union hd, binary_sum_comm (witt_lift_matrix_condition W (fin_110 J))]
  exact (HomogeneousEliminationData.presentation_support_restriction ((binary_sum_comm _ _).trans (finite_coordinate_compatible_pair J)) (finite_projection_compatibility (finite_family_left_continuous_filtration I) hd).symm).symm
theorem residue_reindex_of_coordinate_agreement (hd : Disjoint I J) : witt_lift_matrix_condition W (fin_110 I) = witt_lift_matrix_condition W (fin_110 (I ∪ J)) ⊞₂ finite_coordinate_element W J := by
  rw [valuation_projection_union hd]
  exact (HomogeneousEliminationData.presentation_support_restriction (finite_coordinate_compatible_pair J) (finite_projection_compatibility (integral_tuple_filtration I) hd)).symm

private theorem projection_action_eq_zero (I : Finset prime_measure_index) : (witt_lift_matrix_condition W (fin_110 I)).mul_volume_ball_le_lintegral_of_circle_average = 0 := (W.eventual_residue_invariants ⟨I, integral_tuple_filtration I⟩).1

theorem filtration_pair_of_configuration {S : W.M.Sub Unit} (h : S ∈ W.M.SubspaceDivisorData (configuration_subspaces configuration_space.EventualResidueModel W.F I) Unit) :
    Mri_100.filtration_pair_compatible_1 (witt_lift_matrix_condition W (fin_110 I)) (finite_coordinate_element W I) S := by
  refine Fin_101.filtration_pair_of_subspace_divisor (finite_coordinate_compatible_pair I) (projection_action_eq_zero I) ?_ h
  rintro _ ⟨x, a, -, on, rfl⟩
  have := W.configuration_add_relation on (configuration_space.empty_configuration_filtration (I := ∅)) (Finset.disjoint_empty_right I) a
  rwa [configuration_space.add_zero_and_zero_add] at this
theorem filtration_pair_compatible_of_finite {S : W.M.Sub Unit} (h : finite_prime_integrability_condition W I S) : Mri_100.filtration_pair_compatible_1 (witt_lift_matrix_condition W (fin_110 I)) (finite_coordinate_element W I) S := by
  refine Fin_101.filtration_pair_of_subspace_divisor (finite_coordinate_compatible_pair I) (projection_action_eq_zero I) ?_ h
  rintro _ ⟨J, hd, x, a, -, on, rfl⟩
  have := W.configuration_add_relation configuration_space.empty_configuration_filtration on hd a
  rwa [configuration_space.add_comm', configuration_space.add_zero_and_zero_add] at this

theorem supported_on_variables.the_104 [W.IsDense] {y : W.M.F} (h : supported_on_variables I y) : Mri_100.weighted_witt_matrix_condition (witt_lift_matrix_condition W (fin_110 I)) (finite_coordinate_element W I) y := by
  obtain ⟨α, h₀, h₁⟩ := NormalizedMeasureAction.IsDense.exi_138 (W := W)
  refine ((finite_coordinate_compatible_pair I).filtration_split_iff y).2 ((is_closed_homogeneous_elimination_locus _ _).closure_subset
    (Metric.mem_closure_iff.2 fun ε hε => ?_))
  obtain ⟨J, z, mab_100, -, differential_membership_iff⟩ := exists_configuration_approximation y (half_pos hε)
  obtain ⟨D, hd, blo_104⟩ : ∃ D, Disjoint I D ∧ J ⊆ I ∪ D := ⟨J \ I, Finset.disjoint_sdiff, by grind⟩
  have adj_100 := finite_coordinate_compatible_pair (W := W) (I ∪ D)
  have cc := nonempty_closed_convex_elimination_locus adj_100
  have hz : HomogeneousEliminationData (witt_lift_matrix_condition W (fin_110 (I ∪ D))) (finite_coordinate_element W (I ∪ D)) z := (adj_100.filtration_split_iff z).1 fun t =>
    filtration_pair_of_configuration (Fin_101.subspace_divisor_of_le (residue_model_set_mono blo_104) (Fin_101.generated_sublattice_mem_divisor_data_1 (differential_membership_iff t)))
  have top : Mri_100.weighted_witt_matrix_condition (witt_lift_matrix_condition W (fin_110 D)) (finite_coordinate_element W D) (witt_lift_matrix_condition W (fin_110 (I ∪ D))) := by
    have := W.configuration_add_relation (integral_tuple_filtration D) (integral_tuple_filtration I) hd.symm
    rwa [configuration_add_eq_union, Finset.union_comm] at this
  have neg : Mri_100.weighted_witt_matrix_condition (witt_lift_matrix_condition W (fin_110 D)) (finite_coordinate_element W D) (finite_coordinate_element W (I ∪ D)) := by
    have := W.configuration_add_relation (finite_family_left_continuous_filtration D) (finite_family_left_continuous_filtration I) hd.symm
    rwa [finite_family_sup_eq_union, Finset.union_comm] at this
  have local_derivation_defect_le := Fin_101.weighted_matrix_condition_transfer_1 h₀ h₁ (finite_coordinate_compatible_pair D) (projection_action_eq_zero D) adj_100 top neg fun t => filtration_pair_compatible_of_finite (h.exists_common_exceptional_integer hd.symm t)
  rw [(finite_coordinate_compatible_pair D).filtration_split_iff] at top neg local_derivation_defect_le
  refine ⟨proj _ y, ?_, ((dist_proj_le cc y hz).trans mab_100).trans_lt (half_lt_self hε)⟩
  rw [Set.mem_ofPred_eq, residue_reindex_of_coordinate_agreement hd, finite_coordinate_union_eq hd, binary_sum_comm (witt_lift_matrix_condition W (fin_110 D))]
  exact (orthogonal_sum_compatibility ((binary_sum_comm _ _).trans (finite_coordinate_compatible_pair D)) adj_100 (HomogeneousEliminationData.symm top) (HomogeneousEliminationData.symm neg)).2 _ (HomogeneousEliminationData.symm local_derivation_defect_le)
    (proj_mem cc y)
end IndexedClassPresentation

namespace FilteredNilpotentGenerators
theorem Is.top {B : FilteredNilpotentGenerators} {Z : characteristic_locus → Γ} (h : B.Is Z) : B.top W = witt_lift_matrix_condition W Z := by rw [FilteredNilpotentGenerators.top, ← h]; rfl
theorem residue_reindex_of_coordinate_agreement (B : FilteredNilpotentGenerators) : B.top W = B.g • witt_lift_matrix_condition W (fin_110 B.I) := by
  rw [witt_lift_matrix_condition, ker_finite_coordinate_projection, smul_eq_move_of_eventual_residue_model B.g ⟨_, integral_tuple_filtration B.I⟩, configuration_space.move_map]
  rfl
theorem adj_100 (B : FilteredNilpotentGenerators) : Mri_100.compatible_ring_filtrations (B.top W) (B.exi_106 W) := by
  rw [residue_reindex_of_coordinate_agreement]
  exact compatible_pair_smul B.g (finite_coordinate_compatible_pair B.I)
theorem moved_locus_eq_smul (g : residue_coordinate_space) (B : FilteredNilpotentGenerators) : (B.move g).top W = g • B.top W ∧ (B.move g).exi_106 W = g • B.exi_106 W := by
  rw [residue_reindex_of_coordinate_agreement, residue_reindex_of_coordinate_agreement]
  exact ⟨mul_smul _ _ _, mul_smul _ _ _⟩
private theorem filtration_eq_three_step (B : FilteredNilpotentGenerators) :
    B.exi_106 W = W.F fun t => if t ≤ -1 then ⊥ else if t ≤ 0 then B.local_orbit_comparison else ⊤ := by
  rw [FilteredNilpotentGenerators.exi_106, finite_coordinate_element, smul_eq_move_of_eventual_residue_model B.g ⟨_, finite_family_left_continuous_filtration B.I⟩]
  refine congrArg W.F (funext fun t => ?_)
  rw [configuration_space.move, configuration_space.finite_family_element, top_inf_eq]
  split_ifs
  exacts [Setoid.ext fun _ _ => B.g.1.symm.injective.eq_iff, rfl, rfl]
theorem counterexample_condition_congr {B B' : FilteredNilpotentGenerators} (h : B.local_orbit_comparison = B'.local_orbit_comparison) : B.exi_106 W = B'.exi_106 W := by rw [filtration_eq_three_step, filtration_eq_three_step, h]
private theorem uniform_polynomial_criterion.congr {B B' : FilteredNilpotentGenerators} (h : B.exists_complex_lattice_realization = B'.exists_complex_lattice_realization) (h' : B.local_orbit_comparison = B'.local_orbit_comparison) {y : W.M.F} (hy : B.uniform_polynomial_criterion W y) :
    B'.uniform_polynomial_criterion W y := by
  have back : ∀ {Y Y' : RelationTerm prime_measure_index}, Y.move B.g.1 = Y'.move B'.g.1 → Y.move (B'.g⁻¹ * B.g).1 = Y' := fun e => by
    rw [Subgroup.coe_mul, RelationTerm.move_mul, e, ← RelationTerm.move_mul, ← Subgroup.coe_mul, inv_mul_cancel]
    rfl
  have := finite_prime_integrable_all_steps.move (back h) (back h') hy
  rwa [smul_smul, mul_inv_cancel_right] at this
theorem polynomial_criterion_iff {B B' : FilteredNilpotentGenerators} (h : B.exists_complex_lattice_realization = B'.exists_complex_lattice_realization) (h' : B.local_orbit_comparison = B'.local_orbit_comparison) (y : W.M.F) :
    B.uniform_polynomial_criterion W y ↔ B'.uniform_polynomial_criterion W y := ⟨uniform_polynomial_criterion.congr h h', uniform_polynomial_criterion.congr h.symm h'.symm⟩
theorem power_series_evaluation_conditions (B : FilteredNilpotentGenerators) : B.power_series_evaluation_condition (B.top W) ∧ B.power_series_evaluation_condition (B.exi_106 W) := by
  rw [FilteredNilpotentGenerators.power_series_evaluation_condition, FilteredNilpotentGenerators.power_series_evaluation_condition, residue_reindex_of_coordinate_agreement, FilteredNilpotentGenerators.exi_106, inv_smul_smul, inv_smul_smul]
  exact ⟨supported_of_finite_filtration (integral_tuple_filtration B.I), supported_of_finite_filtration (finite_family_left_continuous_filtration B.I)⟩
private theorem le_ker_reindex_inv {g : residue_coordinate_space} {Y : RelationTerm prime_measure_index} {Z : characteristic_locus → Γ} (h : Y.move g.1 ≤ Setoid.ker Z) :
    Y ≤ Setoid.ker (prime_power_lift_condition_reindex g⁻¹ Z) := by
  rw [← RelationTerm.move_le_move_iff g.1, ker_reindex_eq_move, ← RelationTerm.move_mul, ← Subgroup.coe_mul, mul_inv_cancel]
  exact h
theorem MatrixSplittingConditions.symm {B B₁ B₂ : FilteredNilpotentGenerators} (h : B.MatrixSplittingConditions B₁ B₂) : B.MatrixSplittingConditions B₂ B₁ := by
  obtain ⟨g, I₁, I₂, hd, v₁, c₁, v₂, c₂, v, c⟩ := h
  exact ⟨g, I₂, I₁, hd.symm, v₂, c₂, v₁, c₁, Finset.union_comm I₁ I₂ ▸ v, Finset.union_comm I₁ I₂ ▸ c⟩
theorem MatrixSplittingConditions.level_seven_fiber_relations {B B₁ B₂ : FilteredNilpotentGenerators} (h : B.MatrixSplittingConditions B₁ B₂) : B.top W = B₁.top W ⊞₂ B₂.top W ∧
    B.exi_106 W = B₁.exi_106 W ⊞₂ B₂.exi_106 W ∧ B₁.exi_106 W = B₂.top W ⊞₂ B.exi_106 W := by
  obtain ⟨g, I₁, I₂, hd, v₁, c₁, v₂, c₂, v, c⟩ := h
  have top : ∀ {B : FilteredNilpotentGenerators} {I}, B.exists_complex_lattice_realization = (FilteredNilpotentGenerators.mk g I).exists_complex_lattice_realization → B.top W = g • witt_lift_matrix_condition W (fin_110 I) := fun {B I} e => by
    rw [← residue_reindex_of_coordinate_agreement ⟨g, I⟩, FilteredNilpotentGenerators.top, FilteredNilpotentGenerators.top, e]
  have neg : ∀ {B : FilteredNilpotentGenerators} {I}, B.local_orbit_comparison = (FilteredNilpotentGenerators.mk g I).local_orbit_comparison → B.exi_106 W = g • finite_coordinate_element W I := counterexample_condition_congr
  rw [top v, top v₁, top v₂, neg c, neg c₁, neg c₂, ← smul_box_add, ← smul_box_add, ← smul_box_add, ← valuation_projection_union hd, ← finite_coordinate_union_eq hd,
    ← finite_coordinate_union hd]
  exact ⟨rfl, rfl, rfl⟩
theorem MatrixSplittingConditions.on {B B₁ B₂ : FilteredNilpotentGenerators} (h : B.MatrixSplittingConditions B₁ B₂) {y : W.M.F} (hy : B₁.power_series_evaluation_condition y) : B.power_series_evaluation_condition y := by
  obtain ⟨g, I₁, I₂, -, v₁, c₁, -, -, v, c⟩ := h
  exact (relation_congr v c y).2 (supported_on_variables.mono ((relation_congr v₁ c₁ y).1 hy) Finset.subset_union_left)
theorem MatrixSplittingConditions.exists_common_exceptional_integer {B B₁ B₂ : FilteredNilpotentGenerators} (h : B.MatrixSplittingConditions B₁ B₂) {y : W.M.F} (hy : B.uniform_polynomial_criterion W y) : B₁.uniform_polynomial_criterion W y := by
  obtain ⟨g, I₁, I₂, -, v₁, c₁, -, -, v, c⟩ := h
  exact (polynomial_criterion_iff v₁ c₁ y).2 (finite_prime_integrable_all_steps.mono ((polynomial_criterion_iff v c y).1 hy) Finset.subset_union_left)
theorem polynomial_criterion_closed_box_cone (B : FilteredNilpotentGenerators) : BoxCone {y | B.uniform_polynomial_criterion W y} ∧ IsClosed {y | B.uniform_polynomial_criterion W y} := by
  obtain ⟨cone, closed⟩ := prime_support_closed_box_cone (W := W) B.I
  refine ⟨⟨?_, fun c x hx => ?_, fun x hx y hy => ?_⟩, closed.preimage (continuous_const_smul B.g⁻¹)⟩
  · rw [Set.mem_ofPred_eq, FilteredNilpotentGenerators.uniform_polynomial_criterion, pri_109]
    exact cone.zero
  · rw [Set.mem_ofPred_eq, FilteredNilpotentGenerators.uniform_polynomial_criterion, smul_comm]
    exact cone.smul c _ hx
  · rw [Set.mem_ofPred_eq, FilteredNilpotentGenerators.uniform_polynomial_criterion, smul_box_add]
    exact cone.box _ hx _ hy
private theorem top_weighted_matrix_condition {B : FilteredNilpotentGenerators} {y : W.M.F}
    (h : Mri_100.weighted_witt_matrix_condition (witt_lift_matrix_condition W (fin_110 B.I)) (finite_coordinate_element W B.I) (B.g⁻¹ • y)) : Mri_100.weighted_witt_matrix_condition (B.top W) (B.exi_106 W) y := by
  have := weighted_matrix_condition_smul B.g h
  rwa [smul_inv_smul, ← residue_reindex_of_coordinate_agreement] at this
theorem local_affine_relation {B : FilteredNilpotentGenerators} {y : W.M.F} (h : B.uniform_polynomial_criterion W y) : Mri_100.weighted_witt_matrix_condition (B.top W) (B.exi_106 W) y :=
  top_weighted_matrix_condition fun t => filtration_pair_compatible_of_finite (h t)
end FilteredNilpotentGenerators

variable [W.IsDense]
theorem FilteredNilpotentGenerators.MatrixSplittingConditions.uniform_criterion_of_series_eval {B B₁ B₂ : FilteredNilpotentGenerators} (h : B.MatrixSplittingConditions B₁ B₂) {y : W.M.F} (hy : B₂.power_series_evaluation_condition y) : B₁.uniform_polynomial_criterion W y := by
  obtain ⟨g, I₁, I₂, hd, v₁, c₁, v₂, c₂, -, -⟩ := h
  exact (FilteredNilpotentGenerators.polynomial_criterion_iff v₁ c₁ y).2 (supported_on_variables.exists_common_exceptional_integer ((FilteredNilpotentGenerators.relation_congr v₂ c₂ y).1 hy) hd)
theorem bou_100.exists_common_exceptional_integer {Z : characteristic_locus → Γ} {y : W.M.F} (h : bou_100 Z y) {B : FilteredNilpotentGenerators} (int_109 : B.filtered_generator_condition Z) : B.uniform_polynomial_criterion W y := by
  obtain ⟨A, hA⟩ := (int_109.1.prime_power_lift_condition_reindex B.g⁻¹).polynomial_subalgebra_restriction
  have on : RelationTerm.power_series_evaluation_condition (Setoid.ker (prime_power_lift_condition_reindex B.g⁻¹ Z)) (A \ B.I) :=
    (integral_exceptional_join A B.I).le.trans (sup_le hA (FilteredNilpotentGenerators.le_ker_reindex_inv int_109.2))
  exact ((h.smul B.g⁻¹).supported_on_of_depends_on (depends_on_iff_kernel_condition.2 on)).exists_common_exceptional_integer Finset.disjoint_sdiff
theorem FilteredNilpotentGenerators.weighted_condition_of_power_series {B : FilteredNilpotentGenerators} {y : W.M.F} (h : B.power_series_evaluation_condition y) : Mri_100.weighted_witt_matrix_condition (B.top W) (B.exi_106 W) y :=
  FilteredNilpotentGenerators.top_weighted_matrix_condition (supported_on_variables.the_104 h)
theorem FilteredNilpotentGenerators.bilinear_form_add {B : FilteredNilpotentGenerators} {x y : W.M.F} (hx : B.power_series_evaluation_condition x) (hy : B.power_series_evaluation_condition y) :
    matrix_family_bilinear_form (B.top W) (x ⊞₂ y) = matrix_family_bilinear_form (B.top W) x + matrix_family_bilinear_form (B.top W) y :=
  HomogeneousEliminationData.pairing_add_of_complementary B.adj_100 ((B.adj_100.filtration_split_iff x).1 (FilteredNilpotentGenerators.weighted_condition_of_power_series hx)) ((B.adj_100.filtration_split_iff y).1 (FilteredNilpotentGenerators.weighted_condition_of_power_series hy))
theorem bilinear_form_add [Fintype Γ] {E : characteristic_locus → Γ} (hE : siegel_uniformization_1 E) {x y : W.M.F} (hx : bou_100 E x) (hy : bou_100 E y) :
    matrix_family_bilinear_form (witt_lift_matrix_condition W E) (x ⊞₂ y) = matrix_family_bilinear_form (witt_lift_matrix_condition W E) x + matrix_family_bilinear_form (witt_lift_matrix_condition W E) y := by
  obtain ⟨E', -, ind⟩ := exists_independent_subset_rank_bound Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.periodic_relation_of_coefficients ind.symm
  rw [← hB.top]
  exact FilteredNilpotentGenerators.bilinear_form_add (hx.on hB.ge) (hy.on hB.ge)

end Ari_102.PrimeLocalAnalysis
