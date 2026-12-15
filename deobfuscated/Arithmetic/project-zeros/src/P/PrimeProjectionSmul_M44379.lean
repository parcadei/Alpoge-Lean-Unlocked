module
public import P.SignOrderDataOfWeights_M46995
public import P.ResidueFrameEstimate_M00577
public import P.LowCoordinateEstimate_M33499
public import P.FactorialBoundUniformization_M57454
public import P.PairingResidueWeights_M05742
public import P.UniformizationRowSum_M01645
public import P.WeightLeOfValuationLe_M06871
public import P.FamilyBoundSmul_M19925
public import P.ExistsAffineSectionOfDerivationNeZero_M10656
public import P.LieEquationsUniformization_M95453
public import P.SumNormDbarSqEqZeroOfNotMemTsupport_M33825
public import P.FinsetSumCharacterCongr_M50030
public import P.ReduceLieEquation_M12329
public import P.PolynomialExpressionBoundMapOfMonomial_M47207
public import P.DistTranslateScaledSum_M19375
public import P.BinarySumComm_M19347

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeIntegrals
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform ExtendedRiemannHypothesis_1.PrimeMeasureTheory

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {r : ℕ}

variable {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ} {ℓ : OnePoint (ZMod p) → marked_geometric_fiber}

private theorem prime_projection_smul (t : ℝ≥0) (γ : ℝ → ℝ≥0) :
    com_125.Cone.pri_103 1 (t • γ) = t • com_125.Cone.pri_103 1 γ := by
  funext j μ
  simp only [com_125.Cone.pri_103, Pi.smul_apply]
  split_ifs <;> simp

private theorem recursive_weight_sample_identity (hW : com_125.pri_102) (hUo : IsOpen U) (hUI : U ⊆ ima_100 p) (h_loc_2816 : AffineRelationSystem p (recursive_weight_bound U) lam) :
    com_125.Cone.homogeneous_mem_span_of_degree_gt S 1 (fun _ : Fin (r + 1) => com_125.Cone.pri_103 1 (recursive_weight_bound U)) (residue_sample_1 ι r) =
      S.irreducibility_scalar (recursive_weight_bound U) ι (low p 0 (r + 1)) := by
  have hcg : com_125.mat_100 p (recursive_weight_bound U) = recursive_weight_bound U := by
    simpa using com_125.Cone.PrimeMeasures_2.recursive_weight_smul_fixed (p := p) hUI (1 : ℝ≥0)
  rw [PrimeMass_5.lower_space_eq_shifted_diagonal, S.eval_rational_shift h_loc_2816.pf (j := fun _ : Fin (r + 1) => 0 + 1) (fun _ => le_rfl)]
  unfold com_125.Cone.homogeneous_mem_span_of_degree_gt Ari_102.Pri_101.DerivationEmbeddingInvariance.sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport
  refine congrArg (prime_power_fiber_scaling_finset_sum Finset.univ) (funext fun l => ?_)
  rw [PrimeLinearIndependence_1.is_algebraic_of_polynomial_relation]
  exact (com_125.Cone.projection_filtration_eq S (com_125.PrimeProfilePairing.measurable_recursive_weight_bound hUo.measurableSet)
    ⟨p, com_125.Cone.PrimeMeasures_2.weight_le_of_valuation_le hW hUI⟩ le_rfl
    (PrimeMass_5.lie_equations_uniformization (p := p) (m := 0) (ι := ι) (l : ℕ))).trans
    (congrArg (fun γ => S.G γ 1 1 (exists_valuation_comparison_family ι (lie_preservation_equations (l : ℕ) : weighted_polynomial_submodule_of_lattice_pairs p 0))) hcg)

private theorem prime_projection_weight_bound (hW : com_125.pri_102) (hUo : IsOpen U) (hUI : U ⊆ ima_100 p) (h_loc_2816 : AffineRelationSystem p (recursive_weight_bound U) lam)
    {T : SignOrderData r} (a b : ℝ≥0)
    (hT : T = a • sign_order_data r 1 (recursive_weight_bound U) + fun _ => com_125.Cone.pri_103 1 (b • recursive_weight_bound U)) (u : marked_geometric_fiber) :
    optional_residue_weight S 1 T (residue_sample_1 ι r) u =
      a • optional_residue_weight S 1 (sign_order_data r 1 (recursive_weight_bound U)) (residue_sample_1 ι r) u ⊞₂ b • S.irreducibility_scalar (recursive_weight_bound U) ι (low p 0 (r + 1)) := by
  have hst : com_125.nonnegative_function_family_bound 1 (com_125.Cone.pri_103 1 (recursive_weight_bound U)) :=
    com_125.Cone.PrimeMeasures_2.prime_projection_bound (n := 1) hW hUo.measurableSet hUI (j := 1) le_rfl
  have int_109 : siegel_uniformization_1 (residue_sample_1 (p := p) ι r) := PrimeUltrascale.factorial_bound_uniformization
  have hUT : sign_order_condition_1 1 (sign_order_data r 1 (recursive_weight_bound U)) := PrimeUltrascale.sign_order_of_open hW hUo hUI
  have hC : sign_order_condition_1 1 (fun _ : Fin (r + 1) => com_125.Cone.pri_103 1 (recursive_weight_bound U)) := fun _ => hst
  have h_loc_10277 : sign_order_condition_1 1 (a • sign_order_data r 1 (recursive_weight_bound U)) := fun i => com_125.PrimeMeasureEstimates_2.family_bound_smul_1 a (hUT i)
  have hb : (fun _ : Fin (r + 1) => com_125.Cone.pri_103 1 (b • recursive_weight_bound U)) =
      b • fun _ : Fin (r + 1) => com_125.Cone.pri_103 1 (recursive_weight_bound U) := by
    funext i
    rw [prime_projection_smul]
    rfl
  have h_loc_2699 : sign_order_condition_1 1 (b • fun _ : Fin (r + 1) => com_125.Cone.pri_103 1 (recursive_weight_bound U)) :=
    fun i => com_125.PrimeMeasureEstimates_2.family_bound_smul_1 b (hC i)
  rw [hT, hb, optional_residue_weight_add_1 S h_loc_10277 h_loc_2699 int_109, optional_residue_weight_smul S hUT a int_109, optional_residue_weight_smul S hC b int_109,
    residue_weight_eq_of_constant_order S hC (fun _ => rfl) int_109, recursive_weight_sample_identity S hW hUo hUI h_loc_2816]

theorem projective_point_weight_comparison (hW : com_125.pri_102) (hUo : IsOpen U) (hUI : U ⊆ ima_100 p) (h_loc_2816 : AffineRelationSystem p (recursive_weight_bound U) lam)
    (hℓ : ∀ v, (ℓ v).exists_multiple_of_eigenvalue_mem p = v) (N : Finset (OnePoint (ZMod p))) (a b : OnePoint (ZMod p) → ℝ≥0)
    {x : OnePoint (ZMod p) → W.M.F} (hx : ∀ v ∈ N, filtration_family_condition (padic_marked_fiber_field S U lam ι r ℓ) (x v))
    (hxl : ∀ v ∈ N, Mri_100.weighted_witt_matrix_condition (S.prime_model_element (recursive_weight_bound U) lam ι 0 (r + 1)) (S.irreducibility_scalar (recursive_weight_bound U) ι (low p 0 (r + 1))) (x v))
    (s : OnePoint (ZMod p)) :
    real_place_factor p N (fun v => optional_residue_weight S 1 (sign_order_data_of_weights r (com_125.Cone.pri_103 1 (a v • recursive_weight_bound U)) (com_125.Cone.pri_103 1 (b v • recursive_weight_bound U)))
        (residue_sample_1 ι r) (ℓ v) ⊞₂ x v) s =
      optional_residue_weight S 1 (interval_sign_data r U (projective_weight_sum_2 N a) (∑ v ∈ N, (b v + (r : ℝ≥0) * a v / 2))) (residue_sample_1 ι r) (ℓ (weighted_point_map N a s)) ⊞₂
        real_place_factor p N x s := by
  have h_loc_8599 : Mri_100.compatible_ring_filtrations (S.irreducibility_scalar (recursive_weight_bound U) ι (low p 0 (r + 1))) (S.prime_model_element (recursive_weight_bound U) lam ι 0 (r + 1)) :=
    (S.low_degree_compatible_and_mem_polar h_loc_2816 0 (r + 1)).1
  have h_loc_20193 : S.irreducibility_scalar (recursive_weight_bound U) ι (low p 0 (r + 1)) ⊞₂ S.prime_model_element (recursive_weight_bound U) lam ι 0 (r + 1) = 0 := h_loc_8599
  have h_loc_11407 : S.prime_model_element (recursive_weight_bound U) lam ι 0 (r + 1) ⊞₂ S.irreducibility_scalar (recursive_weight_bound U) ι (low p 0 (r + 1)) = 0 := by
    rw [ContinuousWeights.binary_sum_comm]; exact h_loc_20193
  have hP : ∀ u : marked_geometric_fiber, MetricCone.HomogeneousEliminationData (S.irreducibility_scalar (recursive_weight_bound U) ι (low p 0 (r + 1))) (S.prime_model_element (recursive_weight_bound U) lam ι 0 (r + 1))
      (optional_residue_weight S 1 (sign_order_data r 1 (recursive_weight_bound U)) (residue_sample_1 ι r) u) := fun u =>
    (PrimeIndexedMeasures.elimination_data_of_compatible_pair h_loc_8599.symm (PrimeUltrascale.low_coordinate_estimate S hW hUo hUI h_loc_2816 (r := r) (ι := ι) u)).symm
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ u : marked_geometric_fiber, MetricCone.HomogeneousEliminationData (S.irreducibility_scalar (recursive_weight_bound U) ι (low p 0 (r + 1))) (S.prime_model_element (recursive_weight_bound U) lam ι 0 (r + 1))
      (optional_residue_weight S 1 (sign_order_data r 1 (recursive_weight_bound U)) (residue_sample_1 ι r) u ⊞₂ ((r : ℝ≥0) / 2) • S.prime_model_element (recursive_weight_bound U) lam ι 0 (r + 1)) :=
    fun u => HomogeneousEliminationData.box h_loc_20193 (hP u) ((elimination_data_of_sum_eq_zero h_loc_11407).symm.smul _)
  have hUT : ∀ u : marked_geometric_fiber, optional_residue_weight S 1 (sign_order_data r 1 (recursive_weight_bound U)) (residue_sample_1 ι r) u =
      (optional_residue_weight S 1 (sign_order_data r 1 (recursive_weight_bound U)) (residue_sample_1 ι r) u ⊞₂ ((r : ℝ≥0) / 2) • S.prime_model_element (recursive_weight_bound U) lam ι 0 (r + 1)) ⊞₂
        ((r : ℝ≥0) / 2) • S.irreducibility_scalar (recursive_weight_bound U) ι (low p 0 (r + 1)) :=
    fun u => (HomogeneousEliminationData.presentation_support_restriction (compatible_pair_smul_1 h_loc_11407 _) ((hP u).symm.bilinear_rat_smul_left _)).symm
  have hxp : ∀ v ∈ N, MetricCone.HomogeneousEliminationData (S.irreducibility_scalar (recursive_weight_bound U) ι (low p 0 (r + 1))) (S.prime_model_element (recursive_weight_bound U) lam ι 0 (r + 1)) (x v) :=
    fun v wed_100 => (PrimeIndexedMeasures.elimination_data_of_compatible_pair h_loc_8599.symm (hxl v wed_100)).symm
  have hmul : ∀ (t c : ℝ≥0) (u : marked_geometric_fiber),
      t • optional_residue_weight S 1 (sign_order_data r 1 (recursive_weight_bound U)) (residue_sample_1 ι r) u ⊞₂ c • S.irreducibility_scalar (recursive_weight_bound U) ι (low p 0 (r + 1)) =
        t • (optional_residue_weight S 1 (sign_order_data r 1 (recursive_weight_bound U)) (residue_sample_1 ι r) u ⊞₂ ((r : ℝ≥0) / 2) • S.prime_model_element (recursive_weight_bound U) lam ι 0 (r + 1)) ⊞₂
          (t * ((r : ℝ≥0) / 2) + c) • S.irreducibility_scalar (recursive_weight_bound U) ι (low p 0 (r + 1)) := by
    intro t c u
    conv_lhs => rw [hUT u]
    rw [ContinuousWeights.smul_metric_cone_box, smul_smul, ContinuousWeights.add_smul_same_direction]
  have hA : ∀ v ∈ N,
      optional_residue_weight S 1 (sign_order_data_of_weights r (com_125.Cone.pri_103 1 (a v • recursive_weight_bound U)) (com_125.Cone.pri_103 1 (b v • recursive_weight_bound U))) (residue_sample_1 ι r) (ℓ v) ⊞₂
          x v =
        (a v • (optional_residue_weight S 1 (sign_order_data r 1 (recursive_weight_bound U)) (residue_sample_1 ι r) (ℓ v) ⊞₂ ((r : ℝ≥0) / 2) • S.prime_model_element (recursive_weight_bound U) lam ι 0 (r + 1)) ⊞₂
          x v) ⊞₂ (a v * ((r : ℝ≥0) / 2) + b v) • S.irreducibility_scalar (recursive_weight_bound U) ι (low p 0 (r + 1)) := by
    intro v wed_100
    rw [prime_projection_weight_bound S hW hUo hUI h_loc_2816 (T := sign_order_data_of_weights r (com_125.Cone.pri_103 1 (a v • recursive_weight_bound U)) (com_125.Cone.pri_103 1 (b v • recursive_weight_bound U)))
      (a v) (b v) ?_ (ℓ v), hmul]
    · exact ContinuousMeasureTheory_1.add_smul_right_comm h_loc_8599 ((exists_ad_nilpotent_eigenvector_of_row_pairings _).smul _) (hxp v wed_100) _
    · funext i j μ
      by_cases hj : j < 1 <;>
        simp [sign_order_data_of_weights, sign_order_data, com_125.Cone.pri_103, hj, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
  have h_loc_16003 : real_place_factor p N (fun v => a v • (optional_residue_weight S 1 (sign_order_data r 1 (recursive_weight_bound U)) (residue_sample_1 ι r) (ℓ v) ⊞₂
        ((r : ℝ≥0) / 2) • S.prime_model_element (recursive_weight_bound U) lam ι 0 (r + 1)) ⊞₂ x v) s =
      projective_weight_sum_2 N a • (optional_residue_weight S 1 (sign_order_data r 1 (recursive_weight_bound U)) (residue_sample_1 ι r) (ℓ (weighted_point_map N a s)) ⊞₂
        ((r : ℝ≥0) / 2) • S.prime_model_element (recursive_weight_bound U) lam ι 0 (r + 1)) ⊞₂ real_place_factor p N x s := by
    have h := projective_filtration_weight_bound p W.mass (projective_filtration_compatible S hW hUo hUI h_loc_2816 hℓ) N
      (fun u => x (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) u)) (fun v wed_100 => by simpa using hx v wed_100) a
      (fun u => a (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) u)) (fun v _ => by simp) s
    unfold real_place_factor
    simp only [padic_marked_fiber_field, ContinuousMeasureTheory_1.inv_fun_apply_projective_lift] at h
    exact h
  have hle : projective_weight_sum_2 N a * (r : ℝ≥0) / 2 ≤ ∑ v ∈ N, (b v + (r : ℝ≥0) * a v / 2) := by
    calc projective_weight_sum_2 N a * (r : ℝ≥0) / 2 ≤ (∑ v ∈ N, a v) * (r : ℝ≥0) / 2 := by
          gcongr
          exact projective_weight_sum_le_sum_1 N a
      _ = ∑ v ∈ N, (r : ℝ≥0) * a v / 2 := by
          rw [Finset.sum_mul, Finset.sum_div]
          exact Finset.sum_congr rfl fun v _ => by ring
      _ ≤ ∑ v ∈ N, (b v + (r : ℝ≥0) * a v / 2) := Finset.sum_le_sum fun v _ => le_add_self
  have hT : optional_residue_weight S 1 (interval_sign_data r U (projective_weight_sum_2 N a) (∑ v ∈ N, (b v + (r : ℝ≥0) * a v / 2))) (residue_sample_1 ι r)
      (ℓ (weighted_point_map N a s)) =
        projective_weight_sum_2 N a • (optional_residue_weight S 1 (sign_order_data r 1 (recursive_weight_bound U)) (residue_sample_1 ι r) (ℓ (weighted_point_map N a s)) ⊞₂
          ((r : ℝ≥0) / 2) • S.prime_model_element (recursive_weight_bound U) lam ι 0 (r + 1)) ⊞₂
        (∑ v ∈ N, (a v * ((r : ℝ≥0) / 2) + b v)) • S.irreducibility_scalar (recursive_weight_bound U) ι (low p 0 (r + 1)) := by
    rw [prime_projection_weight_bound S hW hUo hUI h_loc_2816 (T := interval_sign_data r U (projective_weight_sum_2 N a) (∑ v ∈ N, (b v + (r : ℝ≥0) * a v / 2)))
      (projective_weight_sum_2 N a) (∑ v ∈ N, (b v + (r : ℝ≥0) * a v / 2) - projective_weight_sum_2 N a * (r : ℝ≥0) / 2) ?_ _, hmul]
    · congr 2
      have e : projective_weight_sum_2 N a * ((r : ℝ≥0) / 2) = projective_weight_sum_2 N a * (r : ℝ≥0) / 2 := by ring
      rw [e, add_tsub_cancel_of_le hle]
      exact Finset.sum_congr rfl fun v _ => by ring
    · funext i j μ
      by_cases hj : j < 1 <;>
        simp [interval_sign_data, sign_order_data, com_125.Cone.pri_103, hj, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
      ring
  rw [ContinuousMeasureTheory_1.real_place_factor_congr_1 N s hA,
    com_125.Cone.ContinuousPrimeMeasures.real_place_factor_reindex h_loc_8599 (fun v wed_100 => HomogeneousEliminationData.box h_loc_20193 ((exists_ad_nilpotent_eigenvector_of_row_pairings _).smul _) (hxp v wed_100))
      (fun v => a v * ((r : ℝ≥0) / 2) + b v) s, h_loc_16003, hT,
    ContinuousMeasureTheory_1.add_smul_right_comm h_loc_8599 ((exists_ad_nilpotent_eigenvector_of_row_pairings _).smul _) (ContinuousMeasureTheory_1.homogeneous_elimination_real_place N s h_loc_8599 hxp) _]

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeIntegrals
