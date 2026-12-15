module
public import P.SignOrderDataOfWeights_M46995
public import P.ResidueFrameEstimate_M00577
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

theorem prime_model_form_nonneg (hW : com_125.pri_102) (hUo : IsOpen U) (hUI : U ⊆ ima_100 p) (h_loc_2816 : AffineRelationSystem p (recursive_weight_bound U) lam)
    (δ σ : ℝ≥0) (w : marked_geometric_fiber) {block_submodule : W.M.F} (hWp : admissible_parameter block_submodule)
    (hneg : 0 ≤ matrix_family_bilinear_form (S.prime_model_element (recursive_weight_bound U) lam ι 0 (r + 1)) block_submodule) :
    matrix_family_bilinear_form (optional_residue_weight S 1 (interval_sign_data r U δ σ) (residue_sample_1 ι r) w) block_submodule ≤ 0 := by
  set t : Fin (r + 1) → ℝ≥0 := fun i => δ * ((r - (i : ℕ) : ℕ) : ℝ≥0) + (σ - δ * (r : ℝ≥0) / 2) with h_arg_10601
  set K : ℝ≥0 := ∑ i, t i with h_loc_10744
  have backward_orbit_weight_2 : ∀ i, t i ≤ K := fun i => Finset.single_le_sum (fun j _ => (zero_le : (0 : ℝ≥0) ≤ t j)) (Finset.mem_univ i)
  have hst : com_125.nonnegative_function_family_bound 1 (com_125.Cone.pri_103 1 (recursive_weight_bound U)) :=
    com_125.Cone.PrimeMeasures_2.prime_projection_bound (n := 1) hW hUo.measurableSet hUI (j := 1) le_rfl
  have int_109 : siegel_uniformization_1 (residue_sample_1 (p := p) ι r) := PrimeUltrascale.factorial_bound_uniformization
  have hT : interval_sign_data r U δ σ = fun i => t i • com_125.Cone.pri_103 1 (recursive_weight_bound U) := by
    funext i
    show com_125.Cone.pri_103 1 ((δ * ((r - (i : ℕ) : ℕ) : ℝ≥0) + (σ - δ * (r : ℝ≥0) / 2)) • recursive_weight_bound U) = _
    rw [prime_projection_smul]
  have hC : sign_order_condition_1 1 (fun _ : Fin (r + 1) => com_125.Cone.pri_103 1 (recursive_weight_bound U)) := fun _ => hst
  have hA : sign_order_condition_1 1 (interval_sign_data r U δ σ) := by
    rw [hT]
    exact fun i => com_125.PrimeMeasureEstimates_2.family_bound_smul_1 (t i) hst
  have hB : sign_order_condition_1 1 (fun i : Fin (r + 1) => (K - t i) • com_125.Cone.pri_103 1 (recursive_weight_bound U)) :=
    fun i => com_125.PrimeMeasureEstimates_2.family_bound_smul_1 (K - t i) hst
  have hsum : interval_sign_data r U δ σ + (fun i : Fin (r + 1) => (K - t i) • com_125.Cone.pri_103 1 (recursive_weight_bound U)) =
      K • fun _ : Fin (r + 1) => com_125.Cone.pri_103 1 (recursive_weight_bound U) := by
    rw [hT]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply]
    rw [← add_smul, add_tsub_cancel_of_le (backward_orbit_weight_2 i)]
  have height_bound_scaled_monomial : optional_residue_weight S 1 (interval_sign_data r U δ σ) (residue_sample_1 ι r) w ⊞₂
      optional_residue_weight S 1 (fun i : Fin (r + 1) => (K - t i) • com_125.Cone.pri_103 1 (recursive_weight_bound U)) (residue_sample_1 ι r) w =
      K • S.irreducibility_scalar (recursive_weight_bound U) ι (low p 0 (r + 1)) := by
    rw [← optional_residue_weight_add_1 S hA hB int_109, hsum, optional_residue_weight_smul S hC K int_109, residue_weight_eq_of_constant_order S hC (fun _ => rfl) int_109,
      recursive_weight_sample_identity S hW hUo hUI h_loc_2816]
  have h_loc_20193 : S.irreducibility_scalar (recursive_weight_bound U) ι (low p 0 (r + 1)) ⊞₂ S.prime_model_element (recursive_weight_bound U) lam ι 0 (r + 1) = 0 :=
    (S.low_degree_compatible_and_mem_polar h_loc_2816 0 (r + 1)).1
  have h1 := pairing_box_add_of_opposite block_submodule (optional_residue_weight S 1 (interval_sign_data r U δ σ) (residue_sample_1 ι r) w)
    (optional_residue_weight S 1 (fun i : Fin (r + 1) => (K - t i) • com_125.Cone.pri_103 1 (recursive_weight_bound U)) (residue_sample_1 ι r) w)
  rw [height_bound_scaled_monomial, matrix_family_bilinear_form_smul_right] at h1
  have h2 := pairing_box_add_of_opposite block_submodule (S.irreducibility_scalar (recursive_weight_bound U) ι (low p 0 (r + 1))) (S.prime_model_element (recursive_weight_bound U) lam ι 0 (r + 1))
  rw [h_loc_20193, bilinear_form_zero_right] at h2
  have h3 := residue_pairing_nonneg S hB int_109 w hWp
  rw [matrix_family_pairing_comm] at h3 hneg
  rw [matrix_family_pairing_comm]
  have hK0 : (0 : ℝ) ≤ (K : ℝ) := K.coe_nonneg
  have h4 : (K : ℝ) * matrix_family_bilinear_form block_submodule (S.irreducibility_scalar (recursive_weight_bound U) ι (low p 0 (r + 1))) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hK0 (by linarith)
  linarith

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeIntegrals
