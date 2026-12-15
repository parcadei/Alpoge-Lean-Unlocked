module
public import P.FieldRangeLeOfRatiosGenerate_M31020
public import P.FactorialBoundUniformization_M57454
public import P.PairingResidueWeights_M05742
public import P.LieEquationsUniformization_M95453
public import P.ExistsBaseCoordinatesOfGaloisStableLin_M82133
public import P.FinsetSumCharacterCongr_M81169
public import P.FinsetSumCharacterCongr_M90102
public import P.DenMulMatrixEqOne_M29024
public import P.WeightLeOfValuationLe_M06871

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeUltrascale.PrimeMeasureEstimate
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

omit [W.IsDense] in
theorem prime_profile_pairing_scale_1 (t : ℝ≥0) :
    pri_101 p (t • recursive_weight_bound U) (recursive_weight_bound U) = (t : ℝ) * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U) := by
  unfold pri_101
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem projection_weight_identity (hUI : U ⊆ ima_100 p) (E : characteristic_locus → ZMod (p ^ 1)) :
    com_125.sum_filtration_increments S 1 (com_125.Cone.pri_103 1 (recursive_weight_bound U)) E = S.G (recursive_weight_bound U) 1 1 E := by
  have hd := com_125.Cone.single_level_weight_apply (p := p) (recursive_weight_bound U) 0 0
  have hc : com_125.mat_100 p (recursive_weight_bound U) = recursive_weight_bound U := by
    simpa using com_125.Cone.PrimeMeasures_2.recursive_weight_smul_fixed hUI (1 : ℝ≥0)
  simp only [if_pos rfl, hc] at hd
  rw [com_125.Cone.sum_filtration_increments_eq_sum, Finset.range_one, PrimeMeasureTheory_1.finset_sum_character_singleton, hd]
  simp

theorem prime_component_projection_bound (hW : com_125.pri_102) (hUo : IsOpen U) (hUI : U ⊆ ima_100 p) (h_loc_2816 : AffineRelationSystem p (recursive_weight_bound U) lam)
    (v : marked_geometric_fiber) :
    S.irreducibility_scalar (recursive_weight_bound U) ι (low p 0 (r + 1)) = optional_residue_weight S 1 (fun _ => com_125.Cone.pri_103 1 (recursive_weight_bound U)) (sum_sq_norm_inner_matrix_mul_vec_eq ι r) v := by
  classical
  have hst : com_125.nonnegative_function_family_bound 1 (com_125.Cone.pri_103 1 (recursive_weight_bound U)) :=
    com_125.Cone.PrimeMeasures_2.prime_projection_bound (n := 1) hW hUo.measurableSet hUI (j := 1) le_rfl
  rw [residue_weight_eq_of_constant_order S (fun _ => hst) (fun _ => rfl) (factorial_bound_uniformization (ι := ι)) v, PrimeMass_5.scalar_low_eq_sum S h_loc_2816.pf (r + 1)]
  obtain ⟨ℒ, h_arg_13434, hmem, -, -⟩ := S.exists_additive_pairing_cone_2 (n := 1) (E := fun α ω => sum_sq_norm_inner_matrix_mul_vec_eq ι r ω α) (factorial_bound_uniformization (ι := ι))
  have hu : ∀ i < r + 1, (fun l : ℕ => S.G (recursive_weight_bound U) (0 + 1) (0 + 1) (exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p 0))) i ∈ ℒ := by
    intro i hi
    have h := hmem ⟨i, hi⟩ _ (com_125.Cone.sum_increments_mem_cone_1 S hst (E := fun ω => sum_sq_norm_inner_matrix_mul_vec_eq ι r ω ⟨i, hi⟩))
    rw [projection_weight_identity S hUI] at h
    exact h
  refine (PrimeAverages.sum_character_range_eq_univ h_arg_13434 hu).trans ?_
  unfold com_125.Cone.homogeneous_mem_span_of_degree_gt
  refine PrimeAverages.finset_sum_character_congr_1 fun α _ => ?_
  rw [projection_weight_identity S hUI]
  rfl

theorem irreducibility_scalar_estimate (hW : com_125.pri_102) (hUo : IsOpen U) (hUI : U ⊆ ima_100 p) (h_loc_2816 : AffineRelationSystem p (recursive_weight_bound U) lam) (v : marked_geometric_fiber) :
    matrix_family_bilinear_form (optional_residue_weight S 1 (sign_order_data r 1 (recursive_weight_bound U)) (sum_sq_norm_inner_matrix_mul_vec_eq ι r) v) (S.irreducibility_scalar (recursive_weight_bound U) ι (low p 0 (r + 1))) =
      (∑ i : Fin (r + 1), ((r : ℝ) - i)) * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U) := by
  have hst : com_125.nonnegative_function_family_bound 1 (com_125.Cone.pri_103 1 (recursive_weight_bound U)) :=
    com_125.Cone.PrimeMeasures_2.prime_projection_bound (n := 1) hW hUo.measurableSet hUI (j := 1) le_rfl
  have hb := sign_order_of_open (p := p) (r := r) hW hUo hUI
  have hc : com_125.mat_100 p (recursive_weight_bound U) = recursive_weight_bound U := by
    simpa using com_125.Cone.PrimeMeasures_2.recursive_weight_smul_fixed hUI (1 : ℝ≥0)
  rw [prime_component_projection_bound S hW hUo hUI h_loc_2816 v, pairing_residue_weights S hb (fun _ => hst) (factorial_bound_uniformization (ι := ι)) v, sign_order_distance,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e0 : sign_order_data r 1 (recursive_weight_bound U) i 0 = ((r - (i : ℕ) : ℕ) : ℝ≥0) • recursive_weight_bound U := by
    funext μ
    simp [sign_order_data, com_125.Cone.pri_103, nsmul_eq_mul]
  have e1 : com_125.Cone.pri_103 1 (recursive_weight_bound U) 0 = recursive_weight_bound U := by
    simp [com_125.Cone.pri_103]
  rw [com_125.Cone.sum_100, Finset.sum_range_one, e0, e1, com_125.Cone.PrimeMeasures_2.recursive_weight_smul_fixed hUI, hc,
    prime_profile_pairing_scale_1]
  have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.mp i.isLt
  rw [NNReal.coe_natCast, Nat.cast_sub hi]

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeUltrascale.PrimeMeasureEstimate
