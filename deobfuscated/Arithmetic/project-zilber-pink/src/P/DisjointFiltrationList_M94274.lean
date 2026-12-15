module
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.MaskedCoefficientConditionOfBounds_M59638
public import P.MulVolumeBallLeLintegralOfCircleAverag_M17602

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldVolumes_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L) (p : PadicComplexValuation L)

namespace NumberFieldMeasureBounds

def rescale_prime_configuration (ξ : ℝ≥0) (x : configuration_space prime_measure_index) : configuration_space prime_measure_index := if ξ = 0 then configuration_space.exists_bounded_local_ideal_expansion else x.eval_weighted_homogeneous_scale (ξ : ℝ)

variable {K : Type} [Field K] (M : NormalizedMeasureAction K)

theorem rescale_configuration_apply (ξ : ℝ≥0) {x : configuration_space prime_measure_index} (hx : x.EventualResidueModel) : M.F (rescale_prime_configuration ξ x) = ξ • M.F x := by
  unfold rescale_prime_configuration
  split_ifs with hξ
  · subst hξ
    rw [M.map_eq_zero_of_condition, MetricCone.nnreal_zero_smul]
  · exact M.scale ξ x hξ hx

theorem rescale_prime_configuration_spec (ξ : ℝ≥0) {x : configuration_space prime_measure_index} {J : Finset prime_measure_index} (hx : x.EventualResidueModel) (blo_104 : x.FiniteLeftContinuousFiltration J) :
    (rescale_prime_configuration ξ x).EventualResidueModel ∧ (rescale_prime_configuration ξ x).FiniteLeftContinuousFiltration J := by
  unfold rescale_prime_configuration
  split_ifs with hξ
  · exact ⟨eventual_residue_model_closure.zero, configuration_space.empty_configuration_filtration⟩
  · have h0 : (0 : ℝ) < (ξ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hξ)
    exact ⟨eventual_residue_model_closure.scale hx h0, blo_104.eval_weighted_homogeneous_scale h0⟩

theorem foldr_box_add_smul {ι : Type} (g : configuration_permutation_subgroup prime_measure_index) (l : List ι) (v : ι → M.M.F) :
    (l.map fun i => g • v i).foldr (· ⊞₂ ·) 0 = g • (l.map v).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => simp only [List.map_nil, List.foldr_nil, NormalizedMeasureAction.smul_eq_left_mul_matrix, M.eventually_bounded_scaled_displacement]
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [ih]
    simp only [NormalizedMeasureAction.smul_eq_left_mul_matrix]
    rw [M.action_map_add]

theorem disjoint_filtration_list {ι : Type} [DecidableEq ι] (I : ι → Finset prime_measure_index) (l : List ι) (x : ι → configuration_space prime_measure_index) (hnd : l.Nodup)
    (hdis : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → Disjoint (I i) (I j)) (hx : ∀ i ∈ l, (x i).EventualResidueModel ∧ (x i).FiniteLeftContinuousFiltration (I i)) :
    (configuration_space.combine_configurations (l.map x)).EventualResidueModel ∧ (configuration_space.combine_configurations (l.map x)).FiniteLeftContinuousFiltration (l.toFinset.biUnion I) ∧
      (l.map fun i => M.F (x i)).foldr (· ⊞₂ ·) 0 = M.F (configuration_space.combine_configurations (l.map x)) := by
  induction l with
  | nil => exact ⟨eventual_residue_model_closure.zero, configuration_space.empty_configuration_filtration, M.map_eq_zero_of_condition.symm⟩
  | cons a l ih =>
    rw [List.nodup_cons] at hnd
    have ih' := ih hnd.2 (fun i hi j hj hij => hdis i (List.mem_cons_of_mem a hi) j (List.mem_cons_of_mem a hj) hij)
      (fun i hi => hx i (List.mem_cons_of_mem a hi))
    have hxa := hx a List.mem_cons_self
    have hd : Disjoint (I a) (l.toFinset.biUnion I) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      have hj' := List.mem_toFinset.mp hj
      exact hdis a List.mem_cons_self j (List.mem_cons_of_mem a hj') (fun he => hnd.1 (he ▸ hj'))
    have e : configuration_space.combine_configurations ((a :: l).map x) = (x a).add (configuration_space.combine_configurations (l.map x)) := rfl
    rw [e, List.toFinset_cons, Finset.biUnion_insert]
    refine ⟨eventual_residue_model_closure.add hxa.1 ih'.1 hxa.2 ih'.2.1 hd, hxa.2.add ih'.2.1 hd, ?_⟩
    simp only [List.map_cons, List.foldr_cons]
    rw [ih'.2.2, M.add _ _ _ _ hxa.2 ih'.2.1 hd]

theorem disjoint_support_list_sum {ι : Type} [DecidableEq ι] (I : ι → Finset prime_measure_index) (l : List ι) (x y : ι → configuration_space prime_measure_index) (hnd : l.Nodup)
    (hdis : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → Disjoint (I i) (I j)) (hx : ∀ i ∈ l, (x i).EventualResidueModel ∧ (x i).FiniteLeftContinuousFiltration (I i))
    (hy : ∀ i ∈ l, (y i).EventualResidueModel ∧ (y i).FiniteLeftContinuousFiltration (I i)) (hxy : ∀ i ∈ l, M.F (x i) ⊞₂ M.F (y i) = 0) :
    M.F (configuration_space.combine_configurations (l.map x)) ⊞₂ M.F (configuration_space.combine_configurations (l.map y)) = 0 := by
  induction l with
  | nil => rw [show configuration_space.combine_configurations (([] : List ι).map x) = configuration_space.exists_bounded_local_ideal_expansion from rfl,
      show configuration_space.combine_configurations (([] : List ι).map y) = configuration_space.exists_bounded_local_ideal_expansion from rfl, M.map_eq_zero_of_condition, box_zero_eq_top]
  | cons a l ih =>
    have h_loc_135 := List.nodup_cons.mp hnd
    have h_ne_182 : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → Disjoint (I i) (I j) :=
      fun i hi j hj hij => hdis i (List.mem_cons_of_mem a hi) j (List.mem_cons_of_mem a hj) hij
    have hx' : ∀ i ∈ l, (x i).EventualResidueModel ∧ (x i).FiniteLeftContinuousFiltration (I i) := fun i hi => hx i (List.mem_cons_of_mem a hi)
    have hy' : ∀ i ∈ l, (y i).EventualResidueModel ∧ (y i).FiniteLeftContinuousFiltration (I i) := fun i hi => hy i (List.mem_cons_of_mem a hi)
    have ih' := ih h_loc_135.2 h_ne_182 hx' hy' (fun i hi => hxy i (List.mem_cons_of_mem a hi))
    have variable_degree_and_coeff_le := disjoint_filtration_list M I l x h_loc_135.2 h_ne_182 hx'
    have auxiliary_polynomial_substitution_1 := disjoint_filtration_list M I l y h_loc_135.2 h_ne_182 hy'
    have hxa := hx a List.mem_cons_self
    have hya := hy a List.mem_cons_self
    have hd : Disjoint (I a) (l.toFinset.biUnion I) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      have hj' := List.mem_toFinset.mp hj
      exact hdis a List.mem_cons_self j (List.mem_cons_of_mem a hj') (fun he => h_loc_135.1 (he ▸ hj'))
    rw [show configuration_space.combine_configurations ((a :: l).map x) = (x a).add (configuration_space.combine_configurations (l.map x)) from rfl,
      show configuration_space.combine_configurations ((a :: l).map y) = (y a).add (configuration_space.combine_configurations (l.map y)) from rfl,
      M.add _ _ _ _ hxa.2 variable_degree_and_coeff_le.2.1 hd, M.add _ _ _ _ hya.2 auxiliary_polynomial_substitution_1.2.1 hd, binary_sum_comm (M.F (x a)), binary_sum_comm (M.F (y a))]
    have p1 : MetricCone.HomogeneousEliminationData (M.F (x a)) (M.F (y a)) (M.F (configuration_space.combine_configurations (l.map x))) := by
      unfold MetricCone.HomogeneousEliminationData
      rw [M.pairing_eq_zero_of_disjoint_support variable_degree_and_coeff_le.2.1 hxa.2 hd.symm, M.pairing_eq_zero_of_disjoint_support variable_degree_and_coeff_le.2.1 hya.2 hd.symm, add_zero]
    have p2 : MetricCone.HomogeneousEliminationData (M.F (x a)) (M.F (y a)) (M.F (configuration_space.combine_configurations (l.map y))) := by
      unfold MetricCone.HomogeneousEliminationData
      rw [M.pairing_eq_zero_of_disjoint_support auxiliary_polynomial_substitution_1.2.1 hxa.2 hd.symm, M.pairing_eq_zero_of_disjoint_support auxiliary_polynomial_substitution_1.2.1 hya.2 hd.symm, add_zero]
    exact (orthogonal_sum_compatibility (hxy a List.mem_cons_self) ih' p1 p2).1

theorem smul_top_configuration (c : ℝ≥0) (g : residue_coordinate_space) (J : Finset prime_measure_index) :
    c • (FilteredNilpotentGenerators.mk g J).top M = g • M.F (rescale_prime_configuration c (configuration_space.F (exists_integral_tuple_of_valuation_bound J))) := by
  have hp : (configuration_space.F (exists_integral_tuple_of_valuation_bound J)).EventualResidueModel := by
    have := eventual_residue_model_of_local (FiniteMeasureModels.loc_finite_coordinate_projection J)
    rwa [ker_finite_coordinate_projection] at this
  rw [FilteredNilpotentGenerators.residue_reindex_of_coordinate_agreement, rescale_configuration_apply M c hp]
  show c • (g • M.F (configuration_space.F (Setoid.ker (fin_110 J)))) = _
  rw [ker_finite_coordinate_projection]
  exact (residue_smul_comm M g c _).symm

theorem smul_bottom_configuration (c : ℝ≥0) (g : residue_coordinate_space) (J : Finset prime_measure_index) :
    c • (FilteredNilpotentGenerators.mk g J).exi_106 M = g • M.F (rescale_prime_configuration c (configuration_space.finite_family_element ⊤ J)) := by
  rw [rescale_configuration_apply M c (eventual_residue_model_top J)]
  exact (residue_smul_comm M g c _).symm

theorem rescaled_configurations_cancel (c : ℝ≥0) (J : Finset prime_measure_index) :
    M.F (rescale_prime_configuration c (configuration_space.F (exists_integral_tuple_of_valuation_bound J))) ⊞₂ M.F (rescale_prime_configuration c (configuration_space.finite_family_element ⊤ J)) = 0 := by
  rw [rescale_configuration_apply M c (eventual_residue_model_of_local (FiniteMeasureModels.loc_finite_coordinate_projection J) |> fun h => by rwa [ker_finite_coordinate_projection] at h), rescale_configuration_apply M c (eventual_residue_model_top J)]
  exact Mri_100.compatible_ring_filtrations.smul (M.configuration_filtration_compatible J) c

end NumberFieldMeasureBounds

theorem filtered_generator_character_sum {ι : Type} (s : Finset ι) (g : residue_coordinate_space) (I : ι → Finset prime_measure_index)
    (hI : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (I i) (I j)) (c : ι → ℝ≥0) :
    Mri_100.compatible_ring_filtrations (h.map_105 p (prime_power_fiber_scaling_finset_sum s fun i => c i • (FilteredNilpotentGenerators.mk g (I i)).top h.W))
      (h.map_105 p (prime_power_fiber_scaling_finset_sum s fun i => c i • (FilteredNilpotentGenerators.mk g (I i)).exi_106 h.W)) := by
  classical
  have hnd : s.toList.Nodup := Finset.nodup_toList s
  have hdis : ∀ i ∈ s.toList, ∀ j ∈ s.toList, i ≠ j → Disjoint (I i) (I j) := fun i hi j hj hij =>
    hI i (Finset.mem_toList.mp hi) j (Finset.mem_toList.mp hj) hij
  have h_loc_17082 : ∀ J : Finset prime_measure_index, (configuration_space.F (exists_integral_tuple_of_valuation_bound J)).EventualResidueModel := fun J => by
    have := eventual_residue_model_of_local (FiniteMeasureModels.loc_finite_coordinate_projection J)
    rwa [ker_finite_coordinate_projection] at this
  have hT : ∀ i ∈ s.toList, (NumberFieldMeasureBounds.rescale_prime_configuration (c i) (configuration_space.F (exists_integral_tuple_of_valuation_bound (I i)))).EventualResidueModel ∧
      (NumberFieldMeasureBounds.rescale_prime_configuration (c i) (configuration_space.F (exists_integral_tuple_of_valuation_bound (I i)))).FiniteLeftContinuousFiltration (I i) := fun i _ =>
    NumberFieldMeasureBounds.rescale_prime_configuration_spec (c i) (h_loc_17082 (I i)) (configuration_space.filtration_of_evaluation_condition le_rfl)
  have hN : ∀ i ∈ s.toList, (NumberFieldMeasureBounds.rescale_prime_configuration (c i) (configuration_space.finite_family_element ⊤ (I i))).EventualResidueModel ∧
      (NumberFieldMeasureBounds.rescale_prime_configuration (c i) (configuration_space.finite_family_element ⊤ (I i))).FiniteLeftContinuousFiltration (I i) := fun i _ =>
    NumberFieldMeasureBounds.rescale_prime_configuration_spec (c i) (eventual_residue_model_top (I i)) (configuration_space.finite_filtration_of_relation le_top)
  have h_loc_15320 := NumberFieldMeasureBounds.disjoint_filtration_list h.W I s.toList _ hnd hdis hT
  have finite_sequence_average := NumberFieldMeasureBounds.disjoint_filtration_list h.W I s.toList _ hnd hdis hN
  have eT : (prime_power_fiber_scaling_finset_sum s fun i => c i • (FilteredNilpotentGenerators.mk g (I i)).top h.W) =
      g • h.W.F (configuration_space.combine_configurations (s.toList.map fun i => NumberFieldMeasureBounds.rescale_prime_configuration (c i) (configuration_space.F (exists_integral_tuple_of_valuation_bound (I i))))) := by
    unfold prime_power_fiber_scaling_finset_sum
    rw [show (fun i => c i • (FilteredNilpotentGenerators.mk g (I i)).top h.W) =
        fun i => g • h.W.F (NumberFieldMeasureBounds.rescale_prime_configuration (c i) (configuration_space.F (exists_integral_tuple_of_valuation_bound (I i)))) from
        funext fun i => NumberFieldMeasureBounds.smul_top_configuration h.W (c i) g (I i), NumberFieldMeasureBounds.foldr_box_add_smul, h_loc_15320.2.2]
  have lie_adjoint_matrix : (prime_power_fiber_scaling_finset_sum s fun i => c i • (FilteredNilpotentGenerators.mk g (I i)).exi_106 h.W) =
      g • h.W.F (configuration_space.combine_configurations (s.toList.map fun i => NumberFieldMeasureBounds.rescale_prime_configuration (c i) (configuration_space.finite_family_element ⊤ (I i)))) := by
    unfold prime_power_fiber_scaling_finset_sum
    rw [show (fun i => c i • (FilteredNilpotentGenerators.mk g (I i)).exi_106 h.W) =
        fun i => g • h.W.F (NumberFieldMeasureBounds.rescale_prime_configuration (c i) (configuration_space.finite_family_element ⊤ (I i))) from
        funext fun i => NumberFieldMeasureBounds.smul_bottom_configuration h.W (c i) g (I i), NumberFieldMeasureBounds.foldr_box_add_smul, finite_sequence_average.2.2]
  rw [eT, lie_adjoint_matrix]
  unfold Mri_100.compatible_ring_filtrations
  simp only [NormalizedMeasureAction.smul_eq_left_mul_matrix]
  rw [h.residue_map_permute p, h.residue_map_permute p, h.map_to_residue_field_apply_of_eventual_model p _ h_loc_15320.1, h.map_to_residue_field_apply_of_eventual_model p _ finite_sequence_average.1, ← NormalizedMeasureAction.action_map_add,
    NumberFieldMeasureBounds.disjoint_support_list_sum (h.A.res p.1.P) I s.toList _ _ hnd hdis hT hN
      (fun i _ => NumberFieldMeasureBounds.rescaled_configurations_cancel (h.A.res p.1.P) (c i) (I i)), NormalizedMeasureAction.eventually_bounded_scaled_displacement]

end com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldVolumes_1
