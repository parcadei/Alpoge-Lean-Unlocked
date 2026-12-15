module
public import P.ScalarFiberConditions_M61046
public import P.LieWordBoundOfInjectiveSumElim_M28524
public import P.RestrictionConditionOfMeasurable_M42304
public import P.PrimeComponentRecursiveWeight_M56411
public import P.LocalProfileEqSelf_M06778
public import P.CoefficientLevelLiftEstimate_M31885
public import P.RelationRowRecoversCoeff_M63025
public import P.MatrixFamilyPairingComm_M50574

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeIntegration
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Ari_102.weighted_atlas_transform Matrix ExtendedRiemannHypothesis_1.PrimeReduction_3 ExtendedRiemannHypothesis_1.PrimeMeasureTheory

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {X : EquivariantPrimeFamily m Ω (pri_101 p (recursive_weight_bound U) (recursive_weight_bound U))}
  {φ : Ω.toint_102.Hom W.M.toint_102} (hφ : Fin_101.is_measure_preserving φ) {ξ : local_measure_index W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

private theorem uniform_derivation_minors : siegel_uniformization_1 (fun ω α => derivation_minor_term (p := p) (m := m) ι r α ω) := by
  have h := uniformization_of_basis_images (p := p) (m := m) (ι := ι) (1 : fib_100 p m) (r + 1)
  simpa [derivation_minor_term, PrimeLocalAnalysis.exists_fraction_of_adjoin_eq] using h

private theorem recursive_weight_projection_eq (k : Fin (r + 1) → ℕ) (n : ℕ) (U : Set ℝ) :
    (fun i => k i • com_125.Cone.pri_103 n (recursive_weight_bound U)) =
      eq_zero_of_forall_lie_eq_zero (fun i j => if j < n then (k i : ℝ≥0) else 0) U := by
  funext i j μ
  simp only [eq_zero_of_forall_lie_eq_zero, com_125.Cone.pri_103, Pi.smul_apply]
  split_ifs <;> simp [nsmul_eq_mul]

private theorem coefficient_level_truncation (k : Fin (r + 1) → ℕ) (n : ℕ) :
    coefficient_level_condition n (fun i j => if j < n then (k i : ℝ≥0) else 0) := by
  refine ⟨fun i a b hab => ?_, fun i j hj => by simp [not_lt.2 hj]⟩
  by_cases hb : b < n
  · have ha : a < n := lt_of_le_of_lt hab hb
    simp [ha, hb]
  · simp [hb]

private theorem prime_component_recursive_weight_bound (n : ℕ) (U : Set ℝ) :
    sign_order_condition_2 p (fun i : Fin (r + 1) => (i : ℕ) • com_125.Cone.pri_103 n (recursive_weight_bound U)) := by
  intro i j μ _
  simp only [Pi.smul_apply, Fin.coe_castSucc, Fin.val_succ]
  exact nsmul_le_nsmul_left zero_le (Nat.le_succ _)

theorem affine_level_error_bound (hU : IsOpen U) (hUI : U ⊆ ima_100 p) (ok : AffineRelationSystem p (recursive_weight_bound U) lam) (hξ : local_index_and_sum_pullback S U lam m ξ)
    (hX : ∀ N, weighted_bound_condition N → Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.ζ N) = S.blo_106 (recursive_weight_bound U) lam ι N) (hc : coefficient_level_condition (m + 1) c)
    {η : scalar_extension_condition_1 p W.M} (hη : ScalarFiberConditions S ι hφ (X := X) (U := U) ξ c η) (hfc : denominator_growth_condition p (eq_zero_of_forall_lie_eq_zero c U)) :
    η.coefficient_bound_of_algebraic_independence ≤ sign_order_measure p (m + 1) (eq_zero_of_forall_lie_eq_zero c U) ∧
    (∀ x : ℝ≥0, x ≤ 1 → x * sign_order_distance p (m + 1) (sign_order_data r (m + 1) (recursive_weight_bound U)) (eq_zero_of_forall_lie_eq_zero c U) ≤
      TranscendentalParameter.estimate_of_single_depth_weight OnePoint.infty (x • signed_theta_value S (m + 1) (sign_order_data r (m + 1) (recursive_weight_bound U)) (fun ω α => derivation_minor_term (m := m) ι r α ω)) η) ∧
    (∀ y, coefficient_level_condition (m + 1) y → denominator_growth_condition p (eq_zero_of_forall_lie_eq_zero y U) → sign_order_weight_condition p (recursive_weight_bound U) (eq_zero_of_forall_lie_eq_zero y U) →
      sign_order_distance p (m + 1) (eq_zero_of_forall_lie_eq_zero y U) (eq_zero_of_forall_lie_eq_zero c U) ≤ TranscendentalParameter.estimate_of_single_depth_weight OnePoint.infty (signed_theta_value S (m + 1) (eq_zero_of_forall_lie_eq_zero y U) (fun ω α => derivation_minor_term (m := m) ι r α ω)) η) ∧
    ∀ y, coefficient_level_condition (m + 1) y → denominator_growth_condition p (eq_zero_of_forall_lie_eq_zero y U) → ∀ v : marked_geometric_fiber,
      matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (optional_residue_weight S (m + 1) (eq_zero_of_forall_lie_eq_zero y U) (fun ω α => derivation_minor_term (m := m) ι r α ω) v)) η = sign_order_pairing p (m + 1) (eq_zero_of_forall_lie_eq_zero y U) (eq_zero_of_forall_lie_eq_zero c U) := by
  classical
  have int_109 : siegel_uniformization_1 (fun ω α => derivation_minor_term (p := p) (m := m) ι r α ω) := uniform_derivation_minors ι
  have h_loc_6669 : MeasurableSet U := hU.measurableSet
  have ha : sign_order_condition_1 (m + 1) (eq_zero_of_forall_lie_eq_zero c U) := ArithmeticMatrixMeasure.restriction_condition_of_measurable hc h_loc_6669 hUI
  have h_loc_20739 : sign_order_condition_1 (m + 1) (fun i : Fin (r + 1) => (i : ℕ) • com_125.Cone.pri_103 (m + 1) (recursive_weight_bound U)) := by
    rw [recursive_weight_projection_eq (fun i : Fin (r + 1) => (i : ℕ)) (m + 1) U]
    exact ArithmeticMatrixMeasure.restriction_condition_of_measurable (coefficient_level_truncation _ _) h_loc_6669 hUI
  have hdn : matrix_family_bilinear_form (indexed_signed_level_realization hφ (X := X) r).exi_145 (measure_of_coefficients (U := U) (m := m) S ι c) =
      sign_order_distance p (m + 1) (fun i : Fin (r + 1) => (i : ℕ) • com_125.Cone.pri_103 (m + 1) (recursive_weight_bound U)) (eq_zero_of_forall_lie_eq_zero c U) := by
    rw [(signed_level_block_lift S ι hφ hU hUI ok hX).1, measure_of_coefficients, ← signed_theta_eq_zero_shift S h_loc_20739 (prime_component_recursive_weight_bound (m + 1) U) int_109 1]
    exact pairing_residue_weights S h_loc_20739 ha int_109 (some 1)
  have height_linear_forms_le := PrimeDistribution_11.level_estimate_of_denominator_growth S ι hφ hU hUI ok hX hc hfc
  have exists_weighted_homogeneous_monic_relation := PrimeDistribution_11.projected_recursive_weight_pairing (r := r) h_loc_6669 hUI hc
  refine ⟨?_, ?_, PrimeDistribution_11.coefficient_level_lift_estimate S ι hφ hU hUI ok hξ hX hc hη hfc, ?_⟩
  · have := hη.dg
    linarith
  · intro x hx
    have hcon : TranscendentalParameter.estimate_of_single_depth_weight OnePoint.infty (signed_theta_value S (m + 1) (sign_order_data r (m + 1) (recursive_weight_bound U))
        (fun ω α => derivation_minor_term (m := m) ι r α ω)) η = sign_order_distance p (m + 1) (sign_order_data r (m + 1) (recursive_weight_bound U)) (eq_zero_of_forall_lie_eq_zero c U) := by
      rw [← (signed_level_block_lift S ι hφ hU hUI ok hX).2, hη.recursive_weight_step, height_linear_forms_le, neg_neg]
    have h1 := TranscendentalParameter.depth_weight_measure_condition η OnePoint.infty 0 (signed_theta_value S (m + 1) (sign_order_data r (m + 1) (recursive_weight_bound U))
      (fun ω α => derivation_minor_term (m := m) ι r α ω)) (x : ℝ) ⟨x.2, by exact_mod_cast hx⟩
    dsimp only at h1
    rw [TranscendentalParameter.estimate_zero, Ari_102.MetricCone.ContinuousWeights.zero_iterate_eq_smul _ hx, hcon] at h1
    simpa using h1
  · intro y hy hfy v
    haveI : Infinite (OnePoint (padic_matrix_set_transform p)) := Infinite.of_injective _ OnePoint.coe_injective
    have key : ∀ t : padic_matrix_set_transform p, t ≠ 0 → t ≠ 1 → t ≠ ((v.getD 0 : ℤ) : padic_matrix_set_transform p) →
        matrix_family_bilinear_form (optional_residue_weight S (m + 1) (eq_zero_of_forall_lie_eq_zero y U) (fun ω α => derivation_minor_term (m := m) ι r α ω) v) (η.exi_113 (t : OnePoint (padic_matrix_set_transform p))) =
          sign_order_pairing p (m + 1) (eq_zero_of_forall_lie_eq_zero y U) (eq_zero_of_forall_lie_eq_zero c U) := by
      intro t exc_101 mem_base_of_mem_dvr_localizations htv
      have hf := hη.fib (Units.mk0 t exc_101) (by simpa using mem_base_of_mem_dvr_localizations)
      simp only [Units.val_mk0] at hf
      rw [hf]
      cases v with
      | none => exact PrimeDistribution_11.coefficient_level_bound (Z := derivation_minor_term (m := m) ι r) S hU hUI ok hξ hc hfc hy hfy int_109 _
      | some k =>
        simp only [Option.getD_some] at htv
        refine affine_relation_level_estimate (Z := derivation_minor_term (m := m) ι r) S hU hUI ok hξ hc hfc hy hfy int_109 ?_
        apply WittVector.isUnit_of_coeff_zero_ne_zero
        have h0 : (WittVector.teichmuller p t - ((k : ℤ) : WittVector p (padic_matrix_set_transform p))).coeff 0 = t - (k : padic_matrix_set_transform p) := by
          change WittVector.constantCoeff (WittVector.teichmuller p t - ((k : ℤ) : WittVector p (padic_matrix_set_transform p))) = _
          rw [map_sub, map_intCast]
          change (WittVector.teichmuller p t).coeff 0 - _ = _
          rw [WittVector.teichmuller_coeff_zero]
        rw [h0]
        exact sub_ne_zero.2 htv
    have hfin : ({OnePoint.infty, ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)), ((1 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)),
        (((v.getD 0 : ℤ) : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))} : Set (OnePoint (padic_matrix_set_transform p))).Finite := by
      simp
    have exi_115 : ∀ᶠ s in cofinite,
        matrix_family_bilinear_form (optional_residue_weight S (m + 1) (eq_zero_of_forall_lie_eq_zero y U) (fun ω α => derivation_minor_term (m := m) ι r α ω) v) (η.exi_113 s) =
          sign_order_pairing p (m + 1) (eq_zero_of_forall_lie_eq_zero y U) (eq_zero_of_forall_lie_eq_zero c U) := by
      refine Filter.eventually_cofinite.2 (hfin.subset ?_)
      intro s hs
      induction s using OnePoint.rec with
      | infty => simp
      | coe t =>
        by_contra hF
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, OnePoint.coe_ne_infty, false_or,
          OnePoint.coe_injective.eq_iff, not_or] at hF
        exact hs (key t hF.1 hF.2.1 hF.2.2)
    have hlim := TranscendentalParameter.tendsto_specialized_pairing (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (optional_residue_weight S (m + 1) (eq_zero_of_forall_lie_eq_zero y U) (fun ω α => derivation_minor_term (m := m) ι r α ω) v)) η
    simp only [TranscendentalParameter.recover_lattice_coordinate] at hlim
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (exi_115.mono fun s h => h.symm))

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeIntegration
