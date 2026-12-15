module

public import P.BlockWittLiftSupportCondition_M78548
public import P.LieEquationsUniformization_M95453
public import P.AlgebraicIndependentOfAdjoinEqTop_M28404
public import P.IsIntegralOfPrimeLocalTests_M27881
public import P.PartialAddInterchange_M65867
public import P.ExistsRootReflectionMatrix_M22305
public import P.ChartMeasureEqOfTailZero_M56929
public import P.CompareLocalMeasureProfiles_M75316
public import P.FiniteCoordinateProjectionDependsOn_M36749
public import P.BoundedParameterSetOfLoc_M68071
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.FinsetSumCharacterCongr_M90102
public import P.MatrixFamilyPairingComm_M10674
public import P.DisjointAverageNormDistBounds_M28661
public import P.AffineRelationSystem_M23717
public import P.AdjointRelationOfTraceSqEq_M88747
public import P.FiniteCoordinateProjectionDependsOn_M61418

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds
open ExtendedRiemannHypothesis_1.PrimeReduction_3 Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

namespace block_witt_lift_support_condition
open PrimeLocalAnalysis PrimeMass_5 PrimeMeasureTheory_1

variable {p m : ℕ}

theorem hyp_inf_low_succ (l : ℕ) : (hyp (1 : fib_100 p m) l ⊓ low p m (l + 1) : WeightedIrreducibilityBounds p m) = low p m l := by
  ext v
  simp only [Submodule.mem_inf, FinitelySupportedSubmodules.mem_hyp_one_iff, low, Finsupp.mem_supported', Set.mem_Iio, not_lt]
  constructor
  · rintro ⟨h₁, h₂⟩ x hx
    rcases hx.eq_or_lt with rfl | hx
    · exact h₁
    · exact h₂ x hx
  · intro h
    exact ⟨h l le_rfl, fun x hx => h x (Nat.le_of_succ_le hx)⟩

theorem lie_equation_mem_hyperplane {l k : ℕ} (hk : l + 1 ≤ k) : (lie_preservation_equations k : weighted_polynomial_submodule_of_lattice_pairs p m) ∈ hyp (1 : fib_100 p m) l := by
  rw [FinitelySupportedSubmodules.mem_hyp_one_iff]
  simp [Finsupp.single_apply]
  omega

end block_witt_lift_support_condition

open PrimeLocalAnalysis PrimeMass_5 PrimeMeasureTheory_1 block_witt_lift_support_condition in
theorem prime_congruence : block_witt_lift_support_condition := by
  intro p _ _ W _ D S U lam m ι l _ _ ok
  set E := exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m)
  set I₀ := prime_measure_indices (p ^ (m + 1)) ι l
  set B := prime_power_fiber_scaling_finset_sum (Finset.range l) fun k => S.co (recursive_weight_bound U) lam (m + 1) (exists_valuation_comparison_family ι (lie_preservation_equations k : weighted_polynomial_submodule_of_lattice_pairs p m))
  have h_loc_16298 := rat_linear_map_mem_lie_subalgebra S ok.pf (lie_equations_uniformization (ι := ι) (m := m) l) lam
  have h_loc_19461 : DependsOn E ({signed_matrix_term p m ι l} : Finset prime_measure_index) := depends_on_of_index_mem (Finset.mem_singleton_self _)
  have add_le_of_power_bounds := bounded_partial_sums (fun k => rat_linear_map_mem_lie_subalgebra S ok.pf (lie_equations_uniformization (ι := ι) (m := m) k) lam) l
  have h_loc_2979 := bounded_coordinate_projection (ι := ι) S ok.pf (le_refl (low p m l))
  have union : prime_measure_indices (p ^ (m + 1)) ι (l + 1) = {signed_matrix_term p m ι l} ∪ I₀ := by
    rw [prime_measure_indices_succ, Finset.union_comm]
    simp [embedded_prime_indices]
    rfl
  have disjoint_span_image_1 : Disjoint ({signed_matrix_term p m ι l} : Finset prime_measure_index) I₀ := by
    simpa [embedded_prime_indices] using (disjoint_prime_embedded_indices (ι := ι) (p ^ (m + 1)) l).symm
  have h_loc_20136 : I₀ ⊆ prime_measure_indices (p ^ (m + 1)) ι (l + 1) := union ▸ Finset.subset_union_right
  have h_loc_18455 := (h_loc_2979.supported_on_of_depends_on (finite_coordinate_projection_depends_on _)).mono h_loc_20136
  have h_loc_16584 := (add_le_of_power_bounds.2.supported_on_of_depends_on (finite_coordinate_projection_depends_on _)).mono h_loc_20136
  have h_loc_17459 := (bounded_projection_parameter (Nat.lt_succ_self l) h_loc_16298.2).supported_on_of_depends_on (finite_coordinate_projection_depends_on _)
  have h_loc_6510 := (bounded_parameter_set_of_loc (W := W) ⟨_, finite_coordinate_projection_depends_on I₀⟩).supported_on_of_depends_on (finite_coordinate_projection_depends_on I₀) |>.mono h_loc_20136
  have swap := (polar_cone_of_indep (independent_coordinate_projection (ι := ι) (m := m) l) zero_mem_polar_cone h_loc_16298.1 (by rw [zero_box_add_1]; exact h_loc_16298.1)
    ((box_cone_and_is_closed_of_bounded_parameters _).1.zero) h_loc_16298.2 h_loc_2979 add_le_of_power_bounds.2).2.2
  rw [zero_box_add_1, zero_box_add_1] at swap
  have range : (Finset.range (l + 1)).erase l = Finset.range l := by
    rw [Finset.range_add_one, Finset.erase_insert Finset.notMem_range_self]
  have eq : S.blo_106 (recursive_weight_bound U) lam ι (hyp (1 : fib_100 p m) l) =
      S.co (recursive_weight_bound U) lam (m + 1) E ⊞₂ lam • finite_coordinate_element W {signed_matrix_term p m ι l} := by
    rw [S.decompose_at_filtration_cut ok (d := l + 1) fun k hk => lie_equation_mem_hyperplane hk, hyp_inf_low_succ, DerivationEmbeddingInvariance.prime_model_element,
      S.sum_eq_term_add_erase ok (Nat.lt_succ_self l), range,
      coordinate_smul_add_assoc h_loc_18455 ((supported_box_cone_and_closed _).1.box _ h_loc_17459 _ h_loc_16584), swap, evaluation_matrix_condition_of_weight_le S ok.pf ok.le l,
      ← coordinate_smul_add_assoc h_loc_17459 ((supported_box_cone_and_closed _).1.smul lam _ h_loc_6510), ← smul_metric_cone_box, finite_coordinate_union_eq disjoint_span_image_1, ← union]
  refine ⟨eq, ?_⟩
  rw [eq]
  exact (supported_box_cone_and_closed _).1.box _ (h_loc_16298.2.supported_on_of_depends_on h_loc_19461) _ ((supported_box_cone_and_closed _).1.smul lam _ (FiniteWeights_1.supported_on_finite_coordinates _))

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds
