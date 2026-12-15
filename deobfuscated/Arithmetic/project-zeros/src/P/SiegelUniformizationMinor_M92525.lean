module

public import P.UniformPointsOfComponentCover_M51801
public import P.ExistsBaseCoordinatesOfGaloisStableLin_M80664
public import P.LieWordBoundOfInjectiveSumElim_M28524
public import P.RestrictionConditionOfMeasurable_M42304
import P.ReduceLieEquation_M12329
import P.ExistsValuationComparisonFamily_M93186
import P.MatrixFamilyPairingComm_M50574

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeIntegration
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Ari_102.weighted_atlas_transform Matrix ExtendedRiemannHypothesis_1.PrimeReduction_3 ExtendedRiemannHypothesis_1.PrimeMeasureTheory

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {X : EquivariantPrimeFamily m Ω (pri_101 p (recursive_weight_bound U) (recursive_weight_bound U))}
  {φ : Ω.toint_102.Hom W.M.toint_102} (hφ : Fin_101.is_measure_preserving φ) {ξ : local_measure_index W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem siegel_uniformization_minor : siegel_uniformization_1 fun ω (α : Fin (r + 1)) => derivation_minor_term (p := p) (m := m) ι r α ω := by
  have h := uniformization_of_basis_images (ι := ι) (1 : fib_100 p m) (r + 1)
  have e : (fun ω (l : Fin (r + 1)) => exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq (1 : fib_100 p m) l) ω) =
      fun ω α => derivation_minor_term (p := p) (m := m) ι r α ω := by
    funext ω l
    simp only [derivation_minor_term]
    rw [PrimeLinearIndependence_1.is_algebraic_of_polynomial_relation]
  rwa [e] at h

omit [NeZero p] in
theorem eventually_cofinite_one_point {P : OnePoint (padic_matrix_set_transform p) → Prop}
    (h : ∀ s : (padic_matrix_set_transform p)ˣ, (s : padic_matrix_set_transform p) ≠ 1 → P ((s : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))) : ∀ᶠ s in Filter.cofinite, P s := by
  rw [Filter.eventually_cofinite]
  refine (Set.toFinite ({OnePoint.infty, ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)), ((1 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))} :
    Set (OnePoint (padic_matrix_set_transform p)))).subset ?_
  intro s hs
  induction s using OnePoint.rec with
  | infty => simp
  | coe t =>
    by_cases h0 : t = 0
    · simp [h0]
    by_cases h1 : t = 1
    · simp [h1]
    exact absurd (h (Units.mk0 t h0) h1) hs

theorem affine_level_approximation (hU : IsOpen U) (hUI : U ⊆ ima_100 p) (ok : AffineRelationSystem p (recursive_weight_bound U) lam) (hξ : local_index_and_sum_pullback S U lam m ξ)
    (hX : ∀ N, weighted_bound_condition N → Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.ζ N) = S.blo_106 (recursive_weight_bound U) lam ι N) (hc : coefficient_level_condition (m + 1) c)
    {η : scalar_extension_condition_1 p W.M} (hη : ScalarFiberConditions S ι hφ (X := X) (U := U) ξ c η) :
    (∀ y, coefficient_level_condition (m + 1) y → sign_order_weight_condition p (recursive_weight_bound U) (eq_zero_of_forall_lie_eq_zero y U) →
      sign_order_distance p (m + 1) (eq_zero_of_forall_lie_eq_zero y U) (eq_zero_of_forall_lie_eq_zero c U) ≤
        TranscendentalParameter.estimate_of_single_depth_weight ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) (theta_signed_value S (m + 1) (eq_zero_of_forall_lie_eq_zero y U) (fun ω α => derivation_minor_term (m := m) ι r α ω) 0) η) ∧
    (sign_order_weight_condition p (recursive_weight_bound U) (eq_zero_of_forall_lie_eq_zero c U) →
      η.exi_113 ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) = theta_signed_value S (m + 1) (eq_zero_of_forall_lie_eq_zero c U) (fun ω α => derivation_minor_term (m := m) ι r α ω) 0) ∧
    isi_100 η ^ 2 = sign_order_distance p (m + 1) (eq_zero_of_forall_lie_eq_zero c U) (eq_zero_of_forall_lie_eq_zero c U) ∧
    (∀ s, bou_100 (fun (ω : characteristic_locus) (α : Fin (r + 1)) => derivation_minor_term (p := p) (m := m) ι r α ω) (η.exi_113 s)) ∧
    (∀ u : W.M.F, admissible_parameter u → 0 ≤ matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ u) η) ∧
    ∀ B : FilteredNilpotentGenerators, -sign_weight p (m + 1) (eq_zero_of_forall_lie_eq_zero c U) ≤ matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (B.exi_106 W)) η := by
  classical
  have int_109 : siegel_uniformization_1 fun ω (α : Fin (r + 1)) => derivation_minor_term (p := p) (m := m) ι r α ω := siegel_uniformization_minor ι
  haveI : Infinite (OnePoint (padic_matrix_set_transform p)) := Infinite.of_injective _ OnePoint.coe_injective
  have hcon := PrimeMeasureEstimates_4.uniform_points_of_component_cover S ι hφ hU hUI ok hξ hX hc hη
  have h_loc_6445 : isi_100 η ^ 2 = sign_order_distance p (m + 1) (eq_zero_of_forall_lie_eq_zero c U) (eq_zero_of_forall_lie_eq_zero c U) := by
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (padic_matrix_set_transform p))
    have h0 : t ≠ 0 := fun h => ht (by simp [h])
    have h1 : t ≠ 1 := fun h => ht (by simp [h])
    have hf := hη.fib (Units.mk0 t h0) h1
    simp only [Units.val_mk0] at hf
    rw [← TranscendentalParameter.integrality_invariant_under_modification_1 η ((t : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)), ← pairing_self_eq_norm_sq, hf]
    exact witt_coordinate_uniformization S hU hUI ok hξ hc hc int_109 _
  have hT : sign_order_condition_1 (m + 1) (eq_zero_of_forall_lie_eq_zero c U) := ArithmeticMatrixMeasure.restriction_condition_of_measurable hc hU.measurableSet hUI
  refine ⟨hcon, fun hg => ?_, h_loc_6445, PrimeMeasureEstimates_4.exists_base_coordinates_of_galois_stable_line S ι hφ hU hUI ok hξ hX hc hη, fun u hu => ?_, fun B => ?_⟩
  · have h := hcon c hc hg
    have h2 := TranscendentalParameter.depth_weight_le_pairing η ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))
      (theta_signed_value S (m + 1) (eq_zero_of_forall_lie_eq_zero c U) (fun ω α => derivation_minor_term (m := m) ι r α ω) 0)
    have polynomial_relation_iff : isi_100 (theta_signed_value S (m + 1) (eq_zero_of_forall_lie_eq_zero c U) (fun ω α => derivation_minor_term (m := m) ι r α ω) 0) ^ 2 =
        sign_order_distance p (m + 1) (eq_zero_of_forall_lie_eq_zero c U) (eq_zero_of_forall_lie_eq_zero c U) := by
      rw [← pairing_self_eq_norm_sq]
      exact pairing_residue_weights S hT hT int_109 (some 0)
    have hf : isi_100 (η.exi_113 ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))) ^ 2 = sign_order_distance p (m + 1) (eq_zero_of_forall_lie_eq_zero c U) (eq_zero_of_forall_lie_eq_zero c U) := by
      rw [TranscendentalParameter.integrality_invariant_under_modification_1]
      exact h_loc_6445
    apply MetricCone.ContinuousWeights.eq_of_sq_le_of_pairing_le
    rw [hf, polynomial_relation_iff, matrix_family_pairing_comm]
    linarith
  · refine ge_of_tendsto (TranscendentalParameter.tendsto_specialized_pairing (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ u) η) (eventually_cofinite_one_point fun s hs => ?_)
    rw [TranscendentalParameter.recover_lattice_coordinate, hη.fib s hs, matrix_family_pairing_comm]
    exact bilinear_form_nonneg_2 S hU hUI ok hξ hc int_109 _ hu
  · refine ge_of_tendsto (TranscendentalParameter.tendsto_specialized_pairing (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (B.exi_106 W)) η) (eventually_cofinite_one_point fun s hs => ?_)
    rw [TranscendentalParameter.recover_lattice_coordinate, hη.fib s hs, matrix_family_pairing_comm]
    exact neg_sign_weight_bound S hU hUI ok hξ hc int_109 _ B

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeIntegration
