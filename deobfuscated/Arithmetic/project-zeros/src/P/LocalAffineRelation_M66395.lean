module
public import P.FieldRangeLeOfRatiosGenerate_M31020
public import P.FactorialBoundUniformization_M57454
public import P.LowCoordinateEstimate_M33499
public import P.OpenSetRatioComparison_M31794
public import P.PairingResidueWeights_M05742
public import P.CompareLocalMeasureProfiles_M75316
public import P.LieEquationsUniformization_M95453
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.FinsetSumCharacterCongr_M50030

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeUltrascale
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

namespace PrimeProbability

theorem factorial_exp_bound_depends_on : DependsOn (sum_sq_norm_inner_matrix_mul_vec_eq (p := p) ι r) ((prime_measure_indices (p ^ (0 + 1)) ι (r + 1) : Finset prime_measure_index) : Set prime_measure_index) := by
  intro ω ω' h
  funext l
  exact depends_on_of_index_mem (p := p) (m := 0) (ι := ι) (l := (l : ℕ))
    (I := prime_measure_indices (p ^ (0 + 1)) ι (r + 1)) (Finset.mem_image.2 ⟨l, Finset.mem_range.2 l.isLt, rfl⟩) h

theorem projective_lift_prime_indices (hW : com_125.pri_102) (hUo : IsOpen U) (hUI : U ⊆ ima_100 p) (h_loc_2816 : AffineRelationSystem p (recursive_weight_bound U) lam) (v : marked_geometric_fiber) :
    supported_on_variables (prime_measure_indices (p ^ (0 + 1)) ι (r + 1)) (field_range_le_of_ratios_generate S U lam ι r v) := by
  have h1 : supported_on_variables (prime_measure_indices (p ^ (0 + 1)) ι (r + 1)) (optional_residue_weight S 1 (sign_order_data r 1 (recursive_weight_bound U)) (sum_sq_norm_inner_matrix_mul_vec_eq ι r) v) :=
    bou_100.supported_on_of_depends_on (bounded_optional_residue_weight S (sign_order_of_open hW hUo hUI) factorial_bound_uniformization v) factorial_exp_bound_depends_on
  have h2 := (S.low_degree_compatible_and_mem_polar (ι := ι) h_loc_2816 0 (r + 1)).2.2
  exact (supported_box_cone_and_closed _).1.box _ h1 _ ((supported_box_cone_and_closed _).1.smul _ _ h2)

theorem projective_lift_mem_polar (hW : com_125.pri_102) (hUo : IsOpen U) (hUI : U ⊆ ima_100 p) (h_loc_2816 : AffineRelationSystem p (recursive_weight_bound U) lam) (v : marked_geometric_fiber) :
    mem_polar_cone_1 (field_range_le_of_ratios_generate S U lam ι r v) := by
  obtain ⟨h_loc_8599, hN, hL⟩ := S.low_degree_compatible_and_mem_polar (ι := ι) h_loc_2816 0 (r + 1)
  have h_mem_2075 : supported_on_variables (prime_measure_indices (p ^ (0 + 1)) ι (r + 1)) (S.irreducibility_scalar (recursive_weight_bound U) ι (low p 0 (r + 1))) :=
    PrimeMass_5.scalar_supported_of_le_low S h_loc_2816.pf le_rfl
  have h_le_7404 : mem_polar_cone_1 (S.irreducibility_scalar (recursive_weight_bound U) ι (low p 0 (r + 1))) := by
    rw [PrimeMass_5.scalar_low_eq_sum S h_loc_2816.pf]
    exact (PrimeMass_5.bounded_partial_sums (fun l => PrimeMass_5.cone_of_inseparable_residue_comparison S h_loc_2816.pf (PrimeMass_5.lie_equations_uniformization l)) (r + 1)).1
  exact (polar_cone_add_smul_pair (PrimeIndexedMeasures.compatible_pair_symm h_loc_8599) ⟨hN, ⟨_, hL⟩⟩ ⟨h_le_7404, ⟨_, h_mem_2075⟩⟩
    (residue_weight_mem_polar_cone S (sign_order_of_open hW hUo hUI) factorial_bound_uniformization v) (low_coordinate_estimate S hW hUo hUI h_loc_2816 v) _).1

end PrimeProbability

open PrimeProbability in
theorem local_affine_relation (hW : com_125.pri_102) (hUo : IsOpen U) (hUI : U ⊆ ima_100 p) (h_loc_2816 : AffineRelationSystem p (recursive_weight_bound U) lam)
    {u v : marked_geometric_fiber} (huv : marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p u ≠ marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p v) {y : W.M.F}
    (hy : (FilteredNilpotentGenerators.extract_weighted_indices (prime_measure_indices (p ^ (0 + 1)) ι (r + 1))).uniform_polynomial_criterion W y) :
    Mri_100.weighted_witt_matrix_condition (field_range_le_of_ratios_generate S U lam ι r u) (field_range_le_of_ratios_generate S U lam ι r v) y :=
  (pair_vanishing_of_compatible (open_set_ratio_comparison S hW hUo hUI h_loc_2816 huv)
    ⟨projective_lift_mem_polar S hW hUo hUI h_loc_2816 u, PrimeIndexedMeasures.eval_condition_iff_supported.2 (projective_lift_prime_indices S hW hUo hUI h_loc_2816 u)⟩
    ⟨projective_lift_mem_polar S hW hUo hUI h_loc_2816 v, PrimeIndexedMeasures.eval_condition_iff_supported.2 (projective_lift_prime_indices S hW hUo hUI h_loc_2816 v)⟩ hy).1

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeUltrascale
