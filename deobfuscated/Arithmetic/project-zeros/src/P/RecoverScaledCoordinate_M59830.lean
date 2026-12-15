module
public import P.ScalarFiberConditions_M61046
public import P.SiegelUniformizationMinor_M92525
public import P.RecursiveWeightProjectionEq_M69342
public import P.ResidueFamilyCompatibility_M85129
public import P.PairingResidueWeights_M05742
public import P.UniformizationRowSum_M79874
public import P.MatrixFactorZero_M50049
public import P.RestrictionConditionOfMeasurable_M42304
public import P.UniformizationRowSum_M01645
public import P.EstimateAddLimitLeTranslate_M77331
public import P.ExistsDisjointReindexing_M63296
public import P.MatrixFamilyPairingComm_M50574
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import P.ReduceLieEquation_M12329
import P.ExistsValuationComparisonFamily_M93186

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeIntegration
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Ari_102.weighted_atlas_transform Matrix ExtendedRiemannHypothesis_1.PrimeReduction_3 ExtendedRiemannHypothesis_1.PrimeMeasureTheory

namespace ProjectiveMeasure_1

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n r : ℕ}

omit [W.IsDense] in
theorem one_point_map_some (v : ℤ) : marked_geometric_fiber.field_range_le_of_ratios_generate p (some v) = ((v : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) := by
  show ((algebraMap (ZMod p) (padic_matrix_set_transform p) (v : ZMod p) : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) = _
  rw [map_intCast]

omit [W.IsDense] in
theorem projective_none_eq_infty : marked_geometric_fiber.field_range_le_of_ratios_generate p none = (OnePoint.infty : OnePoint (padic_matrix_set_transform p)) := rfl

omit [W.IsDense] in
theorem projective_translation_apply [DecidableEq (padic_matrix_set_transform p)] (v s : padic_matrix_set_transform p) :
    padic_invertible_matrix v • (s : OnePoint (padic_matrix_set_transform p)) = ((s + v : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) := by
  rw [OnePoint.smul_some_eq_ite]
  simp [padic_invertible_matrix, Matrix.GeneralLinearGroup.mkOfDetNeZero]

theorem power_series_lift_idempotent {R : Type*} [CommRing R] (v : R) (y : Fin (r + 1) → R) : exists_unique_power_series_lift (0 : R) (exists_unique_power_series_lift v y) = exists_unique_power_series_lift v y := by
  simp only [exists_unique_power_series_lift, Matrix.mulVec_mulVec, matrix_family_mul, zero_add]

variable {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)}

omit [W.IsDense] in
theorem theta_evaluation_zero (a : SignOrderData r) (v : ℤ) :
    theta_signed_value S n a (fun ω => exists_unique_power_series_lift (v : ZMod (p ^ n)) (Z ω)) 0 = theta_signed_value S n a Z v := by
  unfold theta_signed_value
  congr 1
  funext ω
  rw [Int.cast_zero, power_series_lift_idempotent]

theorem theta_signed_value_smul {a : SignOrderData r} (ha : sign_order_condition_1 n a) (int_109 : siegel_uniformization_1 Z) (t : ℝ≥0) (v : ℤ) :
    theta_signed_value S n (t • a) Z v = t • theta_signed_value S n a Z v := by
  unfold theta_signed_value
  exact com_125.Cone.weighted_span_nnreal_smul S ha t (witt_coefficient_submodule_membership.uniformization_int_smul int_109 _)

theorem signed_theta_value_smul {a : SignOrderData r} (ha : sign_order_condition_1 n a) (int_109 : siegel_uniformization_1 Z) (t : ℝ≥0) :
    signed_theta_value S n (t • a) Z = t • signed_theta_value S n a Z := by
  unfold signed_theta_value
  exact com_125.Cone.weighted_span_nnreal_smul S (fun i => ha (Fin.rev i)) t int_109

theorem theta_signed_value_reindex {a : SignOrderData r} (ha : sign_order_condition_1 n a) (int_109 : siegel_uniformization_1 Z) (g : residue_coordinate_space) (v : ℤ) :
    g • theta_signed_value S n a Z v = theta_signed_value S n a (prime_power_lift_condition_reindex g Z) v := by
  unfold theta_signed_value
  rw [(com_125.Cone.equivariant_of_nonnegative_bounds S ha).eqv g _ (witt_coefficient_submodule_membership.uniformization_int_smul int_109 _)]
  rfl

omit [W.IsDense] in
theorem exceptional_fiber_smul (g : residue_coordinate_space) (η : scalar_extension_condition_1 p W.M) (s : OnePoint (padic_matrix_set_transform p)) :
    (TranscendentalParameter.hom (W.act.hom g) (W.ratio_multiplier_eq g Unit) η).exi_113 s = g • η.exi_113 s := by
  rw [TranscendentalParameter.hom_apply_fiber]
  rfl

omit [W.IsDense] in
theorem single_depth_estimate_invariant (g : residue_coordinate_space) (η : scalar_extension_condition_1 p W.M) (s : OnePoint (padic_matrix_set_transform p)) (z : W.M.F) :
    TranscendentalParameter.estimate_of_single_depth_weight s (g • z) (TranscendentalParameter.hom (W.act.hom g) (W.ratio_multiplier_eq g Unit) η) = TranscendentalParameter.estimate_of_single_depth_weight s z η :=
  TranscendentalParameter.depth_weight_map η s z (W.act.hom g) (W.ratio_multiplier_eq g Unit)

omit [W.IsDense] in
theorem recover_scaled_coordinate {η : scalar_extension_condition_1 p W.M} {s : OnePoint (padic_matrix_set_transform p)} {z : W.M.F} {t : ℝ≥0} (ht : 0 < t)
    (hz : isi_100 z ^ 2 = isi_100 η ^ 2) (h : (t : ℝ) * isi_100 z ^ 2 ≤ TranscendentalParameter.estimate_of_single_depth_weight s (t • z) η) : η.exi_113 s = z := by
  have h2 := TranscendentalParameter.depth_weight_le_pairing η s (t • z)
  rw [bilinear_form_smul_left] at h2
  have h3 : isi_100 z ^ 2 ≤ matrix_family_bilinear_form z (η.exi_113 s) :=
    le_of_mul_le_mul_left (h.trans h2) (by exact_mod_cast ht)
  apply MetricCone.ContinuousWeights.eq_of_sq_le_of_pairing_le
  rw [TranscendentalParameter.integrality_invariant_under_modification_1, ← hz, matrix_family_pairing_comm]
  linarith

end ProjectiveMeasure_1

open ProjectiveMeasure_1

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {X : EquivariantPrimeFamily m Ω (pri_101 p (recursive_weight_bound U) (recursive_weight_bound U))}
  {φ : Ω.toint_102.Hom W.M.toint_102} (hφ : Fin_101.is_measure_preserving φ) {ξ : local_measure_index W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem witt_lift_coefficient_extension (hU : IsOpen U) (hUI : U ⊆ ima_100 p) (ok : AffineRelationSystem p (recursive_weight_bound U) lam) (hξ : local_index_and_sum_pullback S U lam m ξ)
    (hX : ∀ N, weighted_bound_condition N → Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.ζ N) = S.blo_106 (recursive_weight_bound U) lam ι N) (hc : coefficient_level_condition (m + 1) c)
    {η : scalar_extension_condition_1 p W.M} (hη : ScalarFiberConditions S ι hφ (X := X) (U := U) ξ c η) (hic : prime_sign_condition p (eq_zero_of_forall_lie_eq_zero c U)) :
    (∀ v : marked_geometric_fiber, η.exi_113 (marked_geometric_fiber.field_range_le_of_ratios_generate p v) = optional_residue_weight S (m + 1) (eq_zero_of_forall_lie_eq_zero c U) (fun ω α => derivation_minor_term (m := m) ι r α ω) v) ∧
    ∀ (v : ℤ) y, coefficient_level_condition (m + 1) y → sign_order_weight_condition p (recursive_weight_bound U) (eq_zero_of_forall_lie_eq_zero y U) →
      sign_order_distance p (m + 1) (eq_zero_of_forall_lie_eq_zero y U) (eq_zero_of_forall_lie_eq_zero c U) ≤
        TranscendentalParameter.estimate_of_single_depth_weight (marked_geometric_fiber.field_range_le_of_ratios_generate p (some v)) (theta_signed_value S (m + 1) (eq_zero_of_forall_lie_eq_zero y U) (fun ω α => derivation_minor_term (m := m) ι r α ω) v) η := by
  classical
  obtain ⟨h_arg_6380, -, h_loc_6445, -, -, -⟩ := affine_level_approximation S ι hφ hU hUI ok hξ hX hc hη
  obtain ⟨-, -, h_arg_10364, -⟩ := affine_level_error_bound S ι hφ hU hUI ok hξ hX hc hη hic.1
  have int_109 : siegel_uniformization_1 fun ω (α : Fin (r + 1)) => derivation_minor_term (p := p) (m := m) ι r α ω := by
    have h := uniformization_of_basis_images (ι := ι) (1 : fib_100 p m) (r + 1)
    have e : (fun ω (l : Fin (r + 1)) => exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq (1 : fib_100 p m) l) ω) =
        fun ω α => derivation_minor_term (p := p) (m := m) ι r α ω := by
      funext ω l
      simp only [derivation_minor_term]
      rw [PrimeLinearIndependence_1.is_algebraic_of_polynomial_relation]
    rwa [e] at h
  set Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ (m + 1)) := fun ω α => derivation_minor_term (m := m) ι r α ω with h_arg_7554
  have hT : sign_order_condition_1 (m + 1) (eq_zero_of_forall_lie_eq_zero c U) := ArithmeticMatrixMeasure.restriction_condition_of_measurable hc hU.measurableSet hUI
  set C : ℝ≥0 := ∑ i, c i 0 with hC
  set t : ℝ≥0 := (1 + C)⁻¹ with ht
  have integral_finset : (1 + C) ≠ 0 := by positivity
  have exc_101 : 0 < t := by rw [ht]; exact inv_pos.2 (pos_iff_ne_zero.2 integral_finset)
  have hle : ∀ i j, t * c i j ≤ 1 := by
    intro i j
    calc t * c i j ≤ t * (1 + C) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc c i j ≤ c i 0 := hc.1 i (Nat.zero_le j)
            _ ≤ C := Finset.single_le_sum (f := fun i => c i 0) (fun _ _ => by positivity) (Finset.mem_univ i)
            _ ≤ 1 + C := le_add_self
      _ = 1 := by rw [ht]; exact inv_mul_cancel₀ integral_finset
  have polynomial_criterion_of_level_bounds : coefficient_level_condition (m + 1) (t • c) :=
    ⟨fun i a b hab => by simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hc.1 i hab) (by positivity),
      fun i j hj => by simp only [Pi.smul_apply, smul_eq_mul, hc.2 i j hj, mul_zero]⟩
  have h_loc_8613 : eq_zero_of_forall_lie_eq_zero (t • c) U = t • eq_zero_of_forall_lie_eq_zero c U := by
    funext i j
    simp only [eq_zero_of_forall_lie_eq_zero, Pi.smul_apply, smul_eq_mul, smul_smul]
  have h_loc_13982 : sign_order_weight_condition p (recursive_weight_bound U) (eq_zero_of_forall_lie_eq_zero (t • c) U) := by
    intro i j μ _
    simp only [eq_zero_of_forall_lie_eq_zero, Pi.smul_apply, smul_eq_mul]
    calc t * c i.castSucc j * recursive_weight_bound U μ ≤ 1 * recursive_weight_bound U μ := mul_le_mul_of_nonneg_right (hle _ _) (by positivity)
      _ = recursive_weight_bound U μ := one_mul _
      _ ≤ t * c i.succ j * recursive_weight_bound U μ + recursive_weight_bound U μ := le_add_self
  have h_loc_10696 : sign_order_condition_1 (m + 1) (t • eq_zero_of_forall_lie_eq_zero c U) := h_loc_8613 ▸ ArithmeticMatrixMeasure.restriction_condition_of_measurable polynomial_criterion_of_level_bounds hU.measurableSet hUI
  have h_loc_5339 : η.exi_113 ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) = theta_signed_value S (m + 1) (eq_zero_of_forall_lie_eq_zero c U) Z 0 := by
    have hnz : isi_100 (theta_signed_value S (m + 1) (eq_zero_of_forall_lie_eq_zero c U) Z 0) ^ 2 = isi_100 η ^ 2 := by
      rw [h_loc_6445, ← pairing_self_eq_norm_sq]
      exact pairing_residue_weights S hT hT int_109 (some 0)
    refine recover_scaled_coordinate exc_101 hnz ?_
    have h := h_arg_6380 (t • c) polynomial_criterion_of_level_bounds h_loc_13982
    have e : matrix_family_bilinear_form (theta_signed_value S (m + 1) (t • eq_zero_of_forall_lie_eq_zero c U) Z 0) (theta_signed_value S (m + 1) (eq_zero_of_forall_lie_eq_zero c U) Z 0) =
        sign_order_distance p (m + 1) (t • eq_zero_of_forall_lie_eq_zero c U) (eq_zero_of_forall_lie_eq_zero c U) := pairing_residue_weights S h_loc_10696 hT int_109 (some 0)
    rw [h_loc_8613, ← e, theta_signed_value_smul S hT int_109, bilinear_form_smul_left, pairing_self_eq_norm_sq] at h
    exact h
  have h_loc_22871 : η.exi_113 OnePoint.infty = signed_theta_value S (m + 1) (eq_zero_of_forall_lie_eq_zero c U) Z := by
    have hnz : isi_100 (signed_theta_value S (m + 1) (eq_zero_of_forall_lie_eq_zero c U) Z) ^ 2 = isi_100 η ^ 2 := by
      rw [h_loc_6445, ← pairing_self_eq_norm_sq]
      exact pairing_residue_weights S hT hT int_109 none
    refine recover_scaled_coordinate exc_101 hnz ?_
    have hf : denominator_growth_condition p (eq_zero_of_forall_lie_eq_zero (t • c) U) := by
      rw [h_loc_8613]
      intro i j μ hμ
      simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hic.1 i j μ hμ) (by positivity)
    have h := h_arg_10364 (t • c) polynomial_criterion_of_level_bounds hf h_loc_13982
    have e : matrix_family_bilinear_form (signed_theta_value S (m + 1) (t • eq_zero_of_forall_lie_eq_zero c U) Z) (signed_theta_value S (m + 1) (eq_zero_of_forall_lie_eq_zero c U) Z) =
        sign_order_distance p (m + 1) (t • eq_zero_of_forall_lie_eq_zero c U) (eq_zero_of_forall_lie_eq_zero c U) := pairing_residue_weights S h_loc_10696 hT int_109 none
    rw [h_loc_8613, ← e, signed_theta_value_smul S hT int_109, bilinear_form_smul_left, pairing_self_eq_norm_sq] at h
    exact h
  have trace_bound_of_entry_bounds : ∀ v : ℤ, ∃ g : residue_coordinate_space, prime_power_lift_condition_reindex g Z = fun ω => exists_unique_power_series_lift (v : ZMod (p ^ (m + 1))) (Z ω) :=
    fun v => PrimeIndexedMeasures.exists_disjoint_reindexing int_109 (witt_coefficient_submodule_membership.uniformization_int_smul int_109 _)
  have h_loc_62 : ∀ v : ℤ, η.exi_113 ((v : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) = theta_signed_value S (m + 1) (eq_zero_of_forall_lie_eq_zero c U) Z v := by
    intro v
    obtain ⟨g, hg⟩ := trace_bound_of_entry_bounds v
    have h_cont_63 := generator_lift_root_eq_witt S ι hφ hic hU hUI ok hξ hX hc hη hg
    have e1 : η.exi_113 ((v : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) =
        (TranscendentalParameter.exists_polynomial_mobius_transform (padic_invertible_matrix (v : padic_matrix_set_transform p)) η).exi_113 ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) := by
      rw [TranscendentalParameter.finite_fiber_matrix_action, projective_translation_apply, zero_add]
    rw [e1, ← h_cont_63, exceptional_fiber_smul, h_loc_5339, theta_signed_value_reindex S hT int_109, hg, theta_evaluation_zero]
  refine ⟨fun v => ?_, fun v y hy hgy => ?_⟩
  · cases v with
    | none => rw [projective_none_eq_infty]; exact h_loc_22871
    | some v => rw [one_point_map_some]; exact h_loc_62 v
  · obtain ⟨g, hg⟩ := trace_bound_of_entry_bounds v
    have h_cont_63 := generator_lift_root_eq_witt S ι hφ hic hU hUI ok hξ hX hc hη hg
    have h_loc_2078 : sign_order_condition_1 (m + 1) (eq_zero_of_forall_lie_eq_zero y U) := ArithmeticMatrixMeasure.restriction_condition_of_measurable hy hU.measurableSet hUI
    have specialize_integer_variables : theta_signed_value S (m + 1) (eq_zero_of_forall_lie_eq_zero y U) Z v = g • theta_signed_value S (m + 1) (eq_zero_of_forall_lie_eq_zero y U) Z 0 := by
      rw [theta_signed_value_reindex S h_loc_2078 int_109, hg, theta_evaluation_zero]
    have e2 : TranscendentalParameter.estimate_of_single_depth_weight ((v : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) (g • theta_signed_value S (m + 1) (eq_zero_of_forall_lie_eq_zero y U) Z 0) η =
        TranscendentalParameter.estimate_of_single_depth_weight ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) (g • theta_signed_value S (m + 1) (eq_zero_of_forall_lie_eq_zero y U) Z 0)
          (TranscendentalParameter.exists_polynomial_mobius_transform (padic_invertible_matrix (v : padic_matrix_set_transform p)) η) := by
      rw [(TranscendentalParameter.depth_weight_transform (ξ := η) (η := η) (s := ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)))
        (z := g • theta_signed_value S (m + 1) (eq_zero_of_forall_lie_eq_zero y U) Z 0) (padic_invertible_matrix (v : padic_matrix_set_transform p))).2.2, projective_translation_apply, zero_add]
    rw [one_point_map_some, specialize_integer_variables, e2, ← h_cont_63, single_depth_estimate_invariant]
    exact h_arg_6380 y hy hgy

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeIntegration
