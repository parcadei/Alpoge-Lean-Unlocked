module
public import P.FieldRangeLeOfRatiosGenerate_M31020
public import P.FactorialBoundUniformization_M57454
public import P.LowCoordinateEstimate_M33499
public import P.ProjectionWeightIdentity_M80756
public import P.PairingResidueWeights_M05742
public import P.LieEquationsUniformization_M95453
public import P.AdjointRelationOfTraceSqEq_M12741
public import P.DistTranslateScaledSum_M19375
public import P.MulVolumeBallLeLintegralOfCircleAverag_M17602

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeUltrascale
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

omit [W.IsDense] in
theorem pairing_smul_indicators (t : ℝ≥0) :
    pri_101 p (t • recursive_weight_bound U) (t • recursive_weight_bound U) = (t : ℝ) ^ 2 * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U) := by
  unfold pri_101
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem profile_eq_weighted_prime_pairing (hW : com_125.pri_102) (hUo : IsOpen U) (hUI : U ⊆ ima_100 p) (v : marked_geometric_fiber) :
    isi_100 (optional_residue_weight S 1 (sign_order_data r 1 (recursive_weight_bound U)) (sum_sq_norm_inner_matrix_mul_vec_eq ι r) v) ^ 2 =
      (∑ i : Fin (r + 1), ((r : ℝ) - i) ^ 2) * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U) := by
  have hb := sign_order_of_open (p := p) (r := r) hW hUo hUI
  rw [← pairing_self_eq_norm_sq, pairing_residue_weights S hb hb (factorial_bound_uniformization (ι := ι)) v, sign_order_distance, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : sign_order_data r 1 (recursive_weight_bound U) i = ((r - (i : ℕ) : ℕ) : ℝ≥0) • com_125.Cone.pri_103 1 (recursive_weight_bound U) := by
    funext k μ
    simp only [sign_order_data, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
  have e0 : (((r - (i : ℕ) : ℕ) : ℝ≥0) • com_125.Cone.pri_103 1 (recursive_weight_bound U)) 0 = ((r - (i : ℕ) : ℕ) : ℝ≥0) • recursive_weight_bound U := by
    funext μ
    simp [com_125.Cone.pri_103]
  rw [e, com_125.Cone.sum_100, Finset.sum_range_one, e0, com_125.Cone.PrimeMeasures_2.recursive_weight_smul_fixed hUI, pairing_smul_indicators]
  have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.mp i.isLt
  rw [NNReal.coe_natCast, Nat.cast_sub hi]

theorem fiber_value_sq_eq_sum_sq_mul_pairing (hW : com_125.pri_102) (hUo : IsOpen U) (hUI : U ⊆ ima_100 p) (h_loc_2816 : AffineRelationSystem p (recursive_weight_bound U) lam) (v : marked_geometric_fiber) :
    isi_100 (field_range_le_of_ratios_generate S U lam ι r v) ^ 2 = (∑ i, lie_representation_of_adjoint_generation r i ^ 2) * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U) := by
  have h_loc_8599 := (S.low_degree_compatible_and_mem_polar (ι := ι) h_loc_2816 0 (r + 1)).1
  have h_le_267 := low_coordinate_estimate S (r := r) (ι := ι) hW hUo hUI h_loc_2816 v
  have to_homogeneous_elimination_data := (h_loc_8599.symm.filtration_split_iff _).1 h_le_267
  have hT := profile_eq_weighted_prime_pairing S (ι := ι) (r := r) hW hUo hUI v
  have h_le_5885 := PrimeMeasureEstimate.irreducibility_scalar_estimate S (r := r) (ι := ι) hW hUo hUI h_loc_2816 v
  have h_loc_11407 := (norm_pairing_dist_of_sum_eq_zero (show S.irreducibility_scalar (recursive_weight_bound U) ι (low p 0 (r + 1)) ⊞₂ S.prime_model_element (recursive_weight_bound U) lam ι 0 (r + 1) = 0 from h_loc_8599)).1
  have int_109 := (S.normalized_weight_of_witt_lift (ι := ι) (m := 0) h_loc_2816).integral_test_sq_eq_mul (low_fg (r + 1))
  rw [S.submodule_constructions_eq_of_fg (lam := lam) (low_fg (r + 1)), PrimeMass_5.lower_space_eq_shifted_diagonal, weight_pairing_bot_eq_sum (fun _ => le_rfl),
    ← PrimeMass_5.lower_space_eq_shifted_diagonal] at int_109
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at int_109
  unfold field_range_le_of_ratios_generate
  rw [norm_add_sq_1, ← pairing_self_eq_norm_sq (((r : ℝ≥0) / 2) • _), bilinear_form_smul_invariant, pairing_self_eq_norm_sq, matrix_family_bilinear_form_smul_right, hT, h_loc_11407, int_109]
  have h_le_5949 : matrix_family_bilinear_form (optional_residue_weight S 1 (sign_order_data r 1 (recursive_weight_bound U)) (sum_sq_norm_inner_matrix_mul_vec_eq ι r) v) (S.prime_model_element (recursive_weight_bound U) lam ι 0 (r + 1)) =
      -((∑ i : Fin (r + 1), ((r : ℝ) - i)) * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U)) := by
    linarith
  rw [h_le_5949]
  have hρ : ∑ i, lie_representation_of_adjoint_generation r i ^ 2 =
      ∑ i : Fin (r + 1), ((r : ℝ) - i) ^ 2 - r * ∑ i : Fin (r + 1), ((r : ℝ) - i) + (r + 1) * ((r : ℝ) / 2) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hc : (r + 1 : ℝ) * ((r : ℝ) / 2) ^ 2 = ∑ _i : Fin (r + 1), ((r : ℝ) / 2) ^ 2 := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [hc, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [lie_representation_of_adjoint_generation]
    ring
  rw [hρ]
  push_cast
  ring

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeUltrascale
