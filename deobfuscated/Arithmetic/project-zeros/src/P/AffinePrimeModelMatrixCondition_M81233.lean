module
public import P.SignOrderDataOfWeights_M46995
public import P.ResidueFrameEstimate_M00577
public import P.WeightedIntegerAdmissible_M18887
public import P.FinsetSumCharacterCongr_M50030
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.LieEquationsUniformization_M95453

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeIntegrals
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform ExtendedRiemannHypothesis_1.PrimeMeasureTheory

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {r : ℕ}

variable {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ} {ℓ : OnePoint (ZMod p) → marked_geometric_fiber}
theorem affine_prime_model_matrix_condition (hW : com_125.pri_102) (hUo : IsOpen U) (hUI : U ⊆ ima_100 p) (h_loc_2816 : AffineRelationSystem p (recursive_weight_bound U) lam)
    {a : SignOrderData r} (ha : sign_order_condition_1 1 a) (haU : ∀ i j, ∀ μ ∈ U, a i j μ = 0) (w : marked_geometric_fiber) :
    Mri_100.weighted_witt_matrix_condition (S.prime_model_element (recursive_weight_bound U) lam ι 0 (r + 1)) (S.irreducibility_scalar (recursive_weight_bound U) ι (low p 0 (r + 1))) (optional_residue_weight S 1 a (residue_sample_1 ι r) w) := by
  have pri_108 := (S.low_degree_compatible_and_mem_polar (ι := ι) h_loc_2816 0 (r + 1)).1
  have h1 := ExtendedRiemannHypothesis_1.IndependentFamilies.irreducibility_recursive_step S (ι := ι) h_loc_2816 ha haU w
  have h2 := ExtendedRiemannHypothesis_1.IndependentFamilies.prime_model_comparison S (ι := ι) h_loc_2816 ha haU w
  have h3 := pri_108.bilinear_le_adjoint_transform (optional_residue_weight S 1 a (residue_sample_1 ι r) w)
  refine Mri_100.weighted_witt_matrix_condition.symm ?_
  rw [pri_108.filtration_split_iff]
  change 0 ≤ matrix_family_bilinear_form (optional_residue_weight S 1 a (residue_sample_1 ι r) w) _ at h1 h2
  linarith

theorem recursive_weight_matrix_condition (hW : com_125.pri_102) (hUo : IsOpen U) (hUI : U ⊆ ima_100 p) (h_loc_2816 : AffineRelationSystem p (recursive_weight_bound U) lam)
    {y : W.M.F} (hy : (FilteredNilpotentGenerators.extract_weighted_indices (prime_measure_indices (p ^ (0 + 1)) ι (r + 1))).uniform_polynomial_criterion W y) :
    Mri_100.weighted_witt_matrix_condition (S.prime_model_element (recursive_weight_bound U) lam ι 0 (r + 1)) (S.irreducibility_scalar (recursive_weight_bound U) ι (low p 0 (r + 1))) y := by
  obtain ⟨h_loc_8599, hN, hL⟩ := S.low_degree_compatible_and_mem_polar (ι := ι) h_loc_2816 0 (r + 1)
  have h_mem_2075 : supported_on_variables (prime_measure_indices (p ^ (0 + 1)) ι (r + 1)) (S.irreducibility_scalar (recursive_weight_bound U) ι (low p 0 (r + 1))) :=
    PrimeMass_5.scalar_supported_of_le_low S h_loc_2816.pf le_rfl
  have h_le_7404 : mem_polar_cone_1 (S.irreducibility_scalar (recursive_weight_bound U) ι (low p 0 (r + 1))) := by
    rw [PrimeMass_5.scalar_low_eq_sum S h_loc_2816.pf]
    exact (PrimeMass_5.bounded_partial_sums (fun l => PrimeMass_5.cone_of_inseparable_residue_comparison S h_loc_2816.pf (PrimeMass_5.lie_equations_uniformization l)) (r + 1)).1
  exact (pair_vanishing_of_compatible (PrimeIndexedMeasures.compatible_pair_symm h_loc_8599) ⟨hN, PrimeIndexedMeasures.eval_condition_iff_supported.2 hL⟩ ⟨h_le_7404, PrimeIndexedMeasures.eval_condition_iff_supported.2 h_mem_2075⟩ hy).1

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeIntegrals
