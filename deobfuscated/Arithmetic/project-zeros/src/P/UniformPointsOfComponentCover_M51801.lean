module
public import P.ScalarFiberConditions_M61046
public import P.RestrictionConditionOfMeasurable_M42304
public import P.WeightedIntegerAdmissible_M37931
public import P.RelationRowRecoversCoeff_M54352
import P.ReduceLieEquation_M12329
import P.InnerProductBoundAdd_M21425

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeIntegration.PrimeMeasureEstimates_4
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Ari_102.weighted_atlas_transform Matrix ExtendedRiemannHypothesis_1.PrimeReduction_3 ExtendedRiemannHypothesis_1.PrimeMeasureTheory

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {X : EquivariantPrimeFamily m Ω (pri_101 p (recursive_weight_bound U) (recursive_weight_bound U))}
  {φ : Ω.toint_102.Hom W.M.toint_102} (hφ : Fin_101.is_measure_preserving φ) {ξ : local_measure_index W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

private theorem minor_term_family_bound : siegel_uniformization_1 fun ω (α : Fin (r + 1)) => derivation_minor_term (p := p) (m := m) ι r α ω := by
  have h := uniformization_of_basis_images (ι := ι) (1 : fib_100 p m) (r + 1)
  have e : (fun ω (l : Fin (r + 1)) => exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq (1 : fib_100 p m) l) ω) =
      fun ω α => derivation_minor_term (p := p) (m := m) ι r α ω := by
    funext ω l
    simp only [derivation_minor_term]
    rw [PrimeLinearIndependence_1.is_algebraic_of_polynomial_relation]
  rwa [e] at h

omit [NeZero p] in
private theorem eventually_cofinite_of_index_transform {P : OnePoint (padic_matrix_set_transform p) → Prop}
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

private theorem scaled_projection_eq_truncated_weight (k : Fin (r + 1) → ℕ) (n : ℕ) (U : Set ℝ) :
    (fun i => k i • com_125.Cone.pri_103 n (recursive_weight_bound U)) =
      eq_zero_of_forall_lie_eq_zero (fun i j => if j < n then (k i : ℝ≥0) else 0) U := by
  funext i j μ
  simp only [eq_zero_of_forall_lie_eq_zero, com_125.Cone.pri_103, Pi.smul_apply]
  split_ifs <;> simp [nsmul_eq_mul]

private theorem truncated_weights_satisfy_levels (k : Fin (r + 1) → ℕ) (n : ℕ) :
    coefficient_level_condition n (fun i j => if j < n then (k i : ℝ≥0) else 0) := by
  refine ⟨fun i a b hab => ?_, fun i j hj => by simp [not_lt.2 hj]⟩
  by_cases hb : b < n
  · have ha : a < n := lt_of_le_of_lt hab hb
    simp [ha, hb]
  · simp [hb]

private theorem indexed_projection_condition (n : ℕ) (U : Set ℝ) :
    sign_order_condition_2 p (fun i : Fin (r + 1) => (i : ℕ) • com_125.Cone.pri_103 n (recursive_weight_bound U)) := by
  intro i j μ _
  simp only [Pi.smul_apply, Fin.coe_castSucc, Fin.val_succ]
  exact nsmul_le_nsmul_left zero_le (Nat.le_succ _)

private theorem sign_distance_triangle {n : ℕ} {a b b' : SignOrderData r} (ha : sign_order_condition_1 n a) (hb : sign_order_condition_1 n b)
    (hb' : sign_order_condition_1 n b') : sign_order_distance p n (b + b') a = sign_order_distance p n b a + sign_order_distance p n b' a := by
  unfold sign_order_distance
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => com_125.inner_product_bound_add (hb i) (hb' i) (ha i)

theorem uniform_points_of_component_cover (hU : IsOpen U) (hUI : U ⊆ ima_100 p) (ok : AffineRelationSystem p (recursive_weight_bound U) lam) (hξ : local_index_and_sum_pullback S U lam m ξ)
    (hX : ∀ N, weighted_bound_condition N → Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.ζ N) = S.blo_106 (recursive_weight_bound U) lam ι N) (hc : coefficient_level_condition (m + 1) c)
    {η : scalar_extension_condition_1 p W.M} (hη : ScalarFiberConditions S ι hφ (X := X) (U := U) ξ c η) :
    ∀ y, coefficient_level_condition (m + 1) y → sign_order_weight_condition p (recursive_weight_bound U) (eq_zero_of_forall_lie_eq_zero y U) →
      sign_order_distance p (m + 1) (eq_zero_of_forall_lie_eq_zero y U) (eq_zero_of_forall_lie_eq_zero c U) ≤
        TranscendentalParameter.estimate_of_single_depth_weight ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) (theta_signed_value S (m + 1) (eq_zero_of_forall_lie_eq_zero y U) (fun ω α => derivation_minor_term (m := m) ι r α ω) 0) η := by
  classical
  intro y hy hgy
  have int_109 : siegel_uniformization_1 fun ω (α : Fin (r + 1)) => derivation_minor_term (p := p) (m := m) ι r α ω := minor_term_family_bound ι
  have h_loc_6669 : MeasurableSet U := hU.measurableSet
  have hk : coefficient_level_condition (m + 1) (fun (i : Fin (r + 1)) (j : ℕ) => if j < m + 1 then ((i : ℕ) : ℝ≥0) else 0) := truncated_weights_satisfy_levels (fun i : Fin (r + 1) => (i : ℕ)) (m + 1)
  have h_mem_2404 : (fun i : Fin (r + 1) => (i : ℕ) • com_125.Cone.pri_103 (m + 1) (recursive_weight_bound U)) = eq_zero_of_forall_lie_eq_zero (fun (i : Fin (r + 1)) (j : ℕ) => if j < m + 1 then ((i : ℕ) : ℝ≥0) else 0) U := scaled_projection_eq_truncated_weight (fun i : Fin (r + 1) => (i : ℕ)) (m + 1) U
  have hy2 : coefficient_level_condition (m + 1) (fun (i : Fin (r + 1)) (j : ℕ) => y i j + if j < m + 1 then ((i : ℕ) : ℝ≥0) else 0) := by
    refine ⟨fun i => (hy.1 i).add (hk.1 i), fun i j hj => ?_⟩
    simp [hy.2 i j hj, not_lt.2 hj]
  have hsum : eq_zero_of_forall_lie_eq_zero (fun (i : Fin (r + 1)) (j : ℕ) => y i j + if j < m + 1 then ((i : ℕ) : ℝ≥0) else 0) U = (eq_zero_of_forall_lie_eq_zero y U + (fun i : Fin (r + 1) => (i : ℕ) • com_125.Cone.pri_103 (m + 1) (recursive_weight_bound U))) := by
    rw [h_mem_2404]
    funext i j μ
    simp only [eq_zero_of_forall_lie_eq_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp [add_mul]
  have h_loc_2078 : sign_order_condition_1 (m + 1) (eq_zero_of_forall_lie_eq_zero y U) := ArithmeticMatrixMeasure.restriction_condition_of_measurable hy h_loc_6669 hUI
  have hme_102 : sign_order_condition_1 (m + 1) (eq_zero_of_forall_lie_eq_zero c U) := ArithmeticMatrixMeasure.restriction_condition_of_measurable hc h_loc_6669 hUI
  have hTi : sign_order_condition_1 (m + 1) (fun i : Fin (r + 1) => (i : ℕ) • com_125.Cone.pri_103 (m + 1) (recursive_weight_bound U)) := by
    rw [h_mem_2404]
    exact ArithmeticMatrixMeasure.restriction_condition_of_measurable hk h_loc_6669 hUI
  have hTs : sign_order_condition_1 (m + 1) (eq_zero_of_forall_lie_eq_zero y U + (fun i : Fin (r + 1) => (i : ℕ) • com_125.Cone.pri_103 (m + 1) (recursive_weight_bound U))) := by
    rw [← hsum]
    exact ArithmeticMatrixMeasure.restriction_condition_of_measurable hy2 h_loc_6669 hUI
  have h_loc_1293 : sign_order_condition_2 p (eq_zero_of_forall_lie_eq_zero (fun (i : Fin (r + 1)) (j : ℕ) => y i j + if j < m + 1 then ((i : ℕ) : ℝ≥0) else 0) U) := by
    intro i j μ hμ
    have hg := hgy i j μ hμ
    simp only [eq_zero_of_forall_lie_eq_zero, Pi.smul_apply, smul_eq_mul] at hg ⊢
    split_ifs with hj
    · rw [← NNReal.coe_le_coe] at hg ⊢
      push_cast [Fin.coe_castSucc, Fin.val_succ] at hg ⊢
      nlinarith [hg]
    · simp [hy.2 _ j (not_lt.1 hj)]
  have h_loc_17654 : sign_order_condition_2 p (eq_zero_of_forall_lie_eq_zero y U + (fun i : Fin (r + 1) => (i : ℕ) • com_125.Cone.pri_103 (m + 1) (recursive_weight_bound U))) := by
    rw [← hsum]
    exact h_loc_1293
  have h_loc_2724 : theta_signed_value S (m + 1) (eq_zero_of_forall_lie_eq_zero y U + (fun i : Fin (r + 1) => (i : ℕ) • com_125.Cone.pri_103 (m + 1) (recursive_weight_bound U))) (fun ω α => derivation_minor_term (m := m) ι r α ω) 0 =
      theta_signed_value S (m + 1) (eq_zero_of_forall_lie_eq_zero y U) (fun ω α => derivation_minor_term (m := m) ι r α ω) 0 ⊞₂ theta_signed_value S (m + 1) (fun i : Fin (r + 1) => (i : ℕ) • com_125.Cone.pri_103 (m + 1) (recursive_weight_bound U)) (fun ω α => derivation_minor_term (m := m) ι r α ω) 0 :=
    optional_residue_weight_add_1 S h_loc_2078 hTi int_109 (some 0)
  have h_le_4599 := (signed_level_block_lift S ι hφ (r := r) hU hUI ok hX).1
  have h_le_267 := ModularMatrixSupport.affine_coefficient_level_step S ι hφ hU hUI ok hX hy
  have h_mem_1528 : (indexed_signed_level_realization hφ (X := X) r).up ⊞₂ theta_signed_value S (m + 1) (eq_zero_of_forall_lie_eq_zero y U + (fun i : Fin (r + 1) => (i : ℕ) • com_125.Cone.pri_103 (m + 1) (recursive_weight_bound U))) (fun ω α => derivation_minor_term (m := m) ι r α ω) 0 =
      theta_signed_value S (m + 1) (eq_zero_of_forall_lie_eq_zero y U) (fun ω α => derivation_minor_term (m := m) ι r α ω) 0 := by
    have hcan := (indexed_signed_level_realization hφ (X := X) r).adj_100.symm.double_translate_eq_self h_le_267.symm
    rw [h_loc_2724, ← h_le_4599, binary_sum_comm]
    exact hcan
  have h_loc_8187 : ∀ s : (padic_matrix_set_transform p)ˣ, (s : padic_matrix_set_transform p) ≠ 1 →
      matrix_family_bilinear_form (theta_signed_value S (m + 1) (eq_zero_of_forall_lie_eq_zero y U + (fun i : Fin (r + 1) => (i : ℕ) • com_125.Cone.pri_103 (m + 1) (recursive_weight_bound U))) (fun ω α => derivation_minor_term (m := m) ι r α ω) 0) (η.exi_113 ((s : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))) =
        sign_order_distance p (m + 1) (eq_zero_of_forall_lie_eq_zero y U + (fun i : Fin (r + 1) => (i : ℕ) • com_125.Cone.pri_103 (m + 1) (recursive_weight_bound U))) (eq_zero_of_forall_lie_eq_zero c U) := by
    intro s hs
    rw [hη.fib s hs, ← hsum]
    exact PrimeWeight.interpolation_of_vanishing_lie S hU hUI ok hξ hc hy2 h_loc_1293 int_109
      (s.isUnit.map (WittVector.teichmuller p)) 0
  have hlim := TranscendentalParameter.tendsto_specialized_pairing (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (theta_signed_value S (m + 1) (eq_zero_of_forall_lie_eq_zero y U + (fun i : Fin (r + 1) => (i : ℕ) • com_125.Cone.pri_103 (m + 1) (recursive_weight_bound U))) (fun ω α => derivation_minor_term (m := m) ι r α ω) 0)) η
  simp only [TranscendentalParameter.recover_lattice_coordinate] at hlim
  have exi_115 : ∀ᶠ t in Filter.cofinite,
      matrix_family_bilinear_form (theta_signed_value S (m + 1) (eq_zero_of_forall_lie_eq_zero y U + (fun i : Fin (r + 1) => (i : ℕ) • com_125.Cone.pri_103 (m + 1) (recursive_weight_bound U))) (fun ω α => derivation_minor_term (m := m) ι r α ω) 0) (η.exi_113 t) = sign_order_distance p (m + 1) (eq_zero_of_forall_lie_eq_zero y U + (fun i : Fin (r + 1) => (i : ℕ) • com_125.Cone.pri_103 (m + 1) (recursive_weight_bound U))) (eq_zero_of_forall_lie_eq_zero c U) :=
    eventually_cofinite_of_index_transform h_loc_8187
  have h_loc_19887 : matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (theta_signed_value S (m + 1) (eq_zero_of_forall_lie_eq_zero y U + (fun i : Fin (r + 1) => (i : ℕ) • com_125.Cone.pri_103 (m + 1) (recursive_weight_bound U))) (fun ω α => derivation_minor_term (m := m) ι r α ω) 0)) η = sign_order_distance p (m + 1) (eq_zero_of_forall_lie_eq_zero y U + (fun i : Fin (r + 1) => (i : ℕ) • com_125.Cone.pri_103 (m + 1) (recursive_weight_bound U))) (eq_zero_of_forall_lie_eq_zero c U) :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (exi_115.mono fun s h => h.symm))
  have hdn : matrix_family_bilinear_form (indexed_signed_level_realization hφ (X := X) r).exi_145 (measure_of_coefficients (U := U) (m := m) S ι c) = sign_order_distance p (m + 1) (fun i : Fin (r + 1) => (i : ℕ) • com_125.Cone.pri_103 (m + 1) (recursive_weight_bound U)) (eq_zero_of_forall_lie_eq_zero c U) := by
    rw [h_le_4599, measure_of_coefficients, ← signed_theta_eq_zero_shift S hTi (indexed_projection_condition (m + 1) U) int_109 1]
    exact pairing_residue_weights S hTi hme_102 int_109 (some 1)
  have h_loc_6579 := sign_distance_triangle (p := p) hme_102 h_loc_2078 hTi
  have height_bound_scaled_monomial := TranscendentalParameter.estimate_add_limit_le_translate η ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) (indexed_signed_level_realization hφ (X := X) r).up
    (theta_signed_value S (m + 1) (eq_zero_of_forall_lie_eq_zero y U + (fun i : Fin (r + 1) => (i : ℕ) • com_125.Cone.pri_103 (m + 1) (recursive_weight_bound U))) (fun ω α => derivation_minor_term (m := m) ι r α ω) 0)
  rw [h_mem_1528, hη.uniform_points_of_component_cover, h_loc_19887, hdn, h_loc_6579] at height_bound_scaled_monomial
  linarith

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeIntegration.PrimeMeasureEstimates_4
