module
public import P.ScalarFiberConditions_M61046
import P.PrimeComponentRecursiveWeight_M56411
import P.ThetaSignedCompatiblePair_M18713
import P.SiegelUniformizationMinor_M88333
import P.MatrixFactorZero_M20154
import P.RestrictionConditionOfMeasurable_M42304
import P.MulVolumeBallLeLintegralOfCircleAverag_M17602
import P.BinarySumComm_M19347

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeDistribution_11.PrimeMeasure_8
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Ari_102.weighted_atlas_transform Matrix ExtendedRiemannHypothesis_1.PrimeReduction_3 ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeIntegration

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {X : EquivariantPrimeFamily m Ω (pri_101 p (recursive_weight_bound U) (recursive_weight_bound U))}
  {φ : Ω.toint_102.Hom W.M.toint_102} (hφ : Fin_101.is_measure_preserving φ) {ξ : local_measure_index W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

namespace PrimeDensity

theorem siegel_uniformization_minor : siegel_uniformization_1 (fun ω α => derivation_minor_term (p := p) (m := m) ι r α ω) := by
  have h := uniformization_of_basis_images (p := p) (m := m) (ι := ι) (1 : fib_100 p m) (r + 1)
  simpa [derivation_minor_term, PrimeLocalAnalysis.exists_fraction_of_adjoin_eq] using h

theorem recursive_weight_projection_eq (k : Fin (r + 1) → ℕ) (n : ℕ) (U : Set ℝ) :
    (fun i => k i • com_125.Cone.pri_103 n (recursive_weight_bound U)) =
      eq_zero_of_forall_lie_eq_zero (fun i j => if j < n then (k i : ℝ≥0) else 0) U := by
  funext i j μ
  simp only [eq_zero_of_forall_lie_eq_zero, com_125.Cone.pri_103, Pi.smul_apply]
  split_ifs <;> simp [nsmul_eq_mul]

theorem coefficient_level_truncation (k : Fin (r + 1) → ℕ) (n : ℕ) :
    coefficient_level_condition n (fun i j => if j < n then (k i : ℝ≥0) else 0) := by
  refine ⟨fun i a b hab => ?_, fun i j hj => by simp [not_lt.2 hj]⟩
  by_cases hb : b < n
  · have ha : a < n := lt_of_le_of_lt hab hb
    simp [ha, hb]
  · simp [hb]

theorem prime_projection_sum (k : Fin (r + 1) → ℕ) (n : ℕ) (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) :
    sign_order_condition_1 n (fun i => k i • com_125.Cone.pri_103 n (recursive_weight_bound U)) := by
  rw [recursive_weight_projection_eq k n U]
  exact ArithmeticMatrixMeasure.restriction_condition_of_measurable (coefficient_level_truncation _ _) hU hUI

theorem cone_inner_product_scale (n k : ℕ) (a b : ℕ → ℝ → ℝ≥0) :
    com_125.Cone.sum_100 p n (k • a) b = (k : ℝ) * com_125.Cone.sum_100 p n a b := by
  unfold com_125.Cone.sum_100
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold pri_101
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [com_125.mat_100, Set.indicator, Pi.smul_apply, nsmul_eq_mul]
  split_ifs <;> push_cast <;> ring

theorem sign_order_distance_pairing_identity (n : ℕ) (γ : ℝ → ℝ≥0) (a : SignOrderData r) :
    sign_order_distance p n (bounded_evaluation_span r n γ) a = sign_order_distance p n (sign_order_data r n γ) a + sign_order_pairing p n (sign_order_data r n γ) a := by
  unfold sign_order_pairing sign_order_distance
  rw [← Equiv.sum_comp Fin.revPerm (fun i => com_125.Cone.sum_100 p n (sign_order_data r n γ i) ((a ∘ Fin.rev) i)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk := k.isLt
  have e : r - ((Fin.rev k : Fin (r + 1)) : ℕ) = (k : ℕ) := by
    rw [Fin.val_rev]
    omega
  simp only [Fin.revPerm_apply, Function.comp_apply, Fin.rev_rev, sign_order_data, bounded_evaluation_span, cone_inner_product_scale]
  rw [e, Nat.cast_sub (by omega : (k : ℕ) ≤ r)]
  ring

end PrimeDensity

theorem coefficient_lift_of_denominator_growth (hU : IsOpen U) (hUI : U ⊆ ima_100 p) (ok : AffineRelationSystem p (recursive_weight_bound U) lam)
    (hX : ∀ N, weighted_bound_condition N → Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.ζ N) = S.blo_106 (recursive_weight_bound U) lam ι N) (hc : coefficient_level_condition (m + 1) c)
    (hfc : denominator_growth_condition p (eq_zero_of_forall_lie_eq_zero c U)) {y : Fin (r + 1) → ℕ → ℝ≥0} (hy : coefficient_level_condition (m + 1) y)
    (hfy : denominator_growth_condition p (eq_zero_of_forall_lie_eq_zero y U)) (hgy : sign_order_weight_condition p (recursive_weight_bound U) (eq_zero_of_forall_lie_eq_zero y U)) :
    ∃ w : W.M.F, signed_theta_value S (m + 1) (eq_zero_of_forall_lie_eq_zero y U) (fun ω α => derivation_minor_term (m := m) ι r α ω) = (indexed_signed_level_realization hφ (X := X) r).exi_145 ⊞₂ w ∧
      (indexed_signed_level_realization hφ (X := X) r).weighted_witt_matrix_condition w ∧
      sign_order_distance p (m + 1) (eq_zero_of_forall_lie_eq_zero y U) (eq_zero_of_forall_lie_eq_zero c U) + matrix_family_bilinear_form (indexed_signed_level_realization hφ (X := X) r).up (measure_of_coefficients (U := U) (m := m) S ι c) ≤
        matrix_family_bilinear_form w (measure_of_coefficients (U := U) (m := m) S ι c) := by
  classical
  set Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ (m + 1)) := fun ω α => derivation_minor_term (p := p) (m := m) ι r α ω with h_arg_7554
  obtain ⟨hsplit, h_le_267⟩ := ResidueClasses.coefficient_level_successor_bound S ι hφ hU hUI ok hX hy hfy
  have hfr := ResidueClasses.derivation_minor_weight_bound S ι hU hUI hy hfy hgy
  rw [hfr] at hsplit h_le_267
  refine ⟨_, hsplit, h_le_267, ?_⟩
  have int_109 : siegel_uniformization_1 Z := PrimeDensity.siegel_uniformization_minor ι
  have h_loc_6669 : MeasurableSet U := hU.measurableSet
  have ha : sign_order_condition_1 (m + 1) (eq_zero_of_forall_lie_eq_zero c U) := ArithmeticMatrixMeasure.restriction_condition_of_measurable hc h_loc_6669 hUI
  have h_loc_2078 : sign_order_condition_1 (m + 1) (eq_zero_of_forall_lie_eq_zero y U) := ArithmeticMatrixMeasure.restriction_condition_of_measurable hy h_loc_6669 hUI
  have hUT : sign_order_condition_1 (m + 1) (sign_order_data r (m + 1) (recursive_weight_bound U)) :=
    PrimeDensity.prime_projection_sum (fun i : Fin (r + 1) => r - (i : ℕ)) (m + 1) h_loc_6669 hUI
  have h_mem_1980 : sign_order_condition_1 (m + 1) (bounded_evaluation_span r (m + 1) (recursive_weight_bound U)) :=
    PrimeDensity.prime_projection_sum (fun _ : Fin (r + 1) => r) (m + 1) h_loc_6669 hUI
  have hfU : denominator_growth_condition p (sign_order_data r (m + 1) (recursive_weight_bound U)) := by
    intro i j μ _
    simp only [sign_order_data, Pi.smul_apply, Fin.val_succ, Fin.coe_castSucc]
    exact nsmul_le_nsmul_left zero_le (Nat.sub_le_sub_left (Nat.le_succ _) r)
  have h_loc_17663 := DensePrimeLocus.theta_signed_compatible_pair S ι hφ (r := r) hU hUI ok hX
  have hk := coefficient_level_witt_bound S ι hφ hU hUI ok hX hc
  have h_loc_11283 := (h_loc_17663.filtration_split_iff (measure_of_coefficients (U := U) (m := m) S ι c)).1 hk.1
  have ist_101 := pairing_box_add_of_opposite (measure_of_coefficients (U := U) (m := m) S ι c)
    (theta_signed_value S (m + 1) (eq_zero_of_forall_lie_eq_zero y U) Z 1 ⊞₂ theta_signed_value S (m + 1) (sign_order_data r (m + 1) (recursive_weight_bound U)) Z 0)
    (Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.sq_box_card_le_pow (-((r : ℤ) • integer_weight_vector r))).up)
  have ite_101 := pairing_box_add_of_opposite (measure_of_coefficients (U := U) (m := m) S ι c) (theta_signed_value S (m + 1) (eq_zero_of_forall_lie_eq_zero y U) Z 1)
    (theta_signed_value S (m + 1) (sign_order_data r (m + 1) (recursive_weight_bound U)) Z 0)
  have h_loc_20638 : matrix_family_bilinear_form (theta_signed_value S (m + 1) (eq_zero_of_forall_lie_eq_zero y U) Z 1) (measure_of_coefficients (U := U) (m := m) S ι c) =
      sign_order_distance p (m + 1) (eq_zero_of_forall_lie_eq_zero y U) (eq_zero_of_forall_lie_eq_zero c U) := by
    have h := pairing_residue_weights S h_loc_2078 ha int_109 (some 1)
    simpa [optional_residue_weight, measure_of_coefficients] using h
  have h_mem_1629 : matrix_family_bilinear_form (theta_signed_value S (m + 1) (sign_order_data r (m + 1) (recursive_weight_bound U)) Z 0) (measure_of_coefficients (U := U) (m := m) S ι c) =
      sign_order_pairing p (m + 1) (sign_order_data r (m + 1) (recursive_weight_bound U)) (eq_zero_of_forall_lie_eq_zero c U) := by
    have h := residue_pairing_compare S hUT ha hfU hfc int_109 (u := some 1) (v := some 0)
      (by simp [marked_geometric_fiber.exists_multiple_of_eigenvalue_mem])
    simpa [optional_residue_weight, measure_of_coefficients] using h
  have polynomial_degree_condition_holds_11 : matrix_family_bilinear_form (theta_signed_value S (m + 1) (bounded_evaluation_span r (m + 1) (recursive_weight_bound U)) Z 0) (measure_of_coefficients (U := U) (m := m) S ι c) =
      sign_order_distance p (m + 1) (bounded_evaluation_span r (m + 1) (recursive_weight_bound U)) (eq_zero_of_forall_lie_eq_zero c U) := by
    have h0 := residue_weight_eq_of_constant_order S h_mem_1980 (fun _ => rfl) int_109 (some 0)
    have h1 := residue_weight_eq_of_constant_order S h_mem_1980 (fun _ => rfl) int_109 (some 1)
    have h := pairing_residue_weights S h_mem_1980 ha int_109 (some 1)
    simp only [optional_residue_weight] at h0 h1 h
    rw [h0, ← h1]
    simpa [measure_of_coefficients] using h
  have hgr := PrimeDensity.sign_order_distance_pairing_identity (p := p) (m + 1) (recursive_weight_bound U) (eq_zero_of_forall_lie_eq_zero c U)
  have height_linear_forms_le := level_estimate_of_denominator_growth S ι hφ hU hUI ok hX hc hfc
  rw [matrix_family_pairing_comm] at h_loc_20638 h_mem_1629 polynomial_degree_condition_holds_11
  rw [height_linear_forms_le, matrix_family_pairing_comm]
  linarith

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeDistribution_11.PrimeMeasure_8
