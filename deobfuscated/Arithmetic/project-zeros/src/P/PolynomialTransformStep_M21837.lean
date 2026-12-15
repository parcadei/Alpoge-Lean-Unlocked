module
public import P.PolynomialPairIndexLift_M24901
public import P.MeasurableStepComp_M58672
public import P.ReQuadraticFormPos_M67200
public import P.FiltrationDegreeEqIntegral_M03533
public import P.FiltrationDegreeResidual_M68759
public import P.ResidueWeightEqSucc_M71103
public import P.MulVolumeBallLeLintegralOfCircleAverag_M17602

@[expose] public section

open Polynomial Filter MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.ring_lift_compatible
open Ari_102 Ari_102.weighted_atlas_transform Ari_102.PrimeLocalAnalysis MetricCone

variable {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} (padic_matrix_set_transform p)} (f g : (ZMod p)[X]) (hfg : IsCoprime f g)
  (hδ : 1 ≤ polynomial_pair_index f g)

theorem polynomial_transform_step (ξ : scalar_extension_condition_1 p M) (a : ℝ) :
    (extend_scalar_point f g hfg hδ ξ).step a = iterate_growth_transform f g hfg hδ (ξ.step a) := by
  simp [extend_scalar_point]

theorem exceptional_cutoff_factorization (ξ : scalar_extension_condition_1 p M) (s : OnePoint (padic_matrix_set_transform p)) :
    (extend_scalar_point f g hfg hδ ξ).exi_113 s = ξ.exi_113 (factorization_residue_coordinates f g s) := by
  ext a
  simp only [TranscendentalParameter.exi_113, polynomial_transform_step]
  rfl

theorem ideal_tuple_le_mul (ξ : scalar_extension_condition_1 p M) :
    (extend_scalar_point f g hfg hδ ξ).ideal_tuple_condition ≤ (polynomial_pair_index f g : ℝ≥0∞) * ξ.ideal_tuple_condition := by
  simp only [TranscendentalParameter.ideal_tuple_condition, polynomial_transform_step]
  rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  exact lintegral_mono fun a => coefficient_bound_map_ennreal f g hfg hδ _

theorem transcendental_condition_map {ξ : scalar_extension_condition_1 p M} (hξ : ξ.transcendental_parameter_condition) : (extend_scalar_point f g hfg hδ ξ).transcendental_parameter_condition :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hξ) (ideal_tuple_le_mul f g hfg hδ ξ)

theorem coefficient_bound_map_le_1 {ξ : scalar_extension_condition_1 p M} (hξ : ξ.transcendental_parameter_condition) : (extend_scalar_point f g hfg hδ ξ).coefficient_bound_of_algebraic_independence ≤ polynomial_pair_index f g * ξ.coefficient_bound_of_algebraic_independence := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hξ)
    (ideal_tuple_le_mul f g hfg hδ ξ)
  simpa [TranscendentalParameter.coefficient_bound_of_algebraic_independence, ENNReal.toReal_mul] using h

theorem local_order_smul_map {ξ : scalar_extension_condition_1 p M} (hξ : ξ.transcendental_parameter_condition) (s : OnePoint (padic_matrix_set_transform p)) (z : M.F) :
    (local_polynomial_order f g s : ℝ) * TranscendentalParameter.estimate_of_single_depth_weight (factorization_residue_coordinates f g s) z ξ ≤ TranscendentalParameter.estimate_of_single_depth_weight s ((local_polynomial_order f g s : ℝ≥0) • z) (extend_scalar_point f g hfg hδ ξ) := by
  have hl := PolynomialMeasures.cell_scale_weight_bound ξ (factorization_residue_coordinates f g s) z
  have hr := PolynomialMeasures.cell_scale_weight_bound (extend_scalar_point f g hfg hδ ξ) s ((local_polynomial_order f g s : ℝ≥0) • z)
  have key : ∀ a, Mri_100.cell_scale_weight (fun S => (local_polynomial_order f g s : ℝ) * IterateGrowthBounds.estimate_of_single_depth_weight (factorization_residue_coordinates f g s) z S) ξ a =
      (local_polynomial_order f g s : ℝ) * Mri_100.cell_scale_weight (IterateGrowthBounds.estimate_of_single_depth_weight (factorization_residue_coordinates f g s) z) ξ a := by
    intro a
    simp only [Mri_100.cell_scale_weight]
    split_ifs <;> ring
  have hl' : Integrable (Mri_100.cell_scale_weight (fun S => (local_polynomial_order f g s : ℝ) * IterateGrowthBounds.estimate_of_single_depth_weight (factorization_residue_coordinates f g s) z S) ξ) :=
    (hl.const_mul (local_polynomial_order f g s : ℝ)).congr (ae_of_all _ fun a => (key a).symm)
  have htop : (local_polynomial_order f g s : ℝ) * IterateGrowthBounds.estimate_of_single_depth_weight (factorization_residue_coordinates f g s) z (⊤ : IterateGrowthBounds (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) M) =
      IterateGrowthBounds.estimate_of_single_depth_weight s ((local_polynomial_order f g s : ℝ≥0) • z) (⊤ : IterateGrowthBounds (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) M) := by
    rw [PolynomialMeasures.estimate_top_eq_projection, PolynomialMeasures.estimate_top_eq_projection, Mri_100.residue_weight_eq_succ]
    simp
  unfold TranscendentalParameter.estimate_of_single_depth_weight
  rw [← Mri_100.filtration_degree_const_mul, Mri_100.filtration_degree_eq_integral hl', Mri_100.filtration_degree_eq_integral hr]
  refine integral_mono hl' hr fun a => ?_
  have h1 := local_order_depth_estimate f g hfg hδ (ξ.step a) s z
  simp only [Mri_100.cell_scale_weight, polynomial_transform_step]
  split_ifs <;> linarith

include hfg hδ in
theorem lifted_polynomial_combination_ne_zero (t : OnePoint (padic_matrix_set_transform p)) : projective_polynomial_combination t (lift_residue_polynomial f) (lift_residue_polynomial g) ≠ 0 := by
  intro h0
  have hc : IsCoprime (lift_residue_polynomial f) (lift_residue_polynomial g) := hfg.map (Polynomial.mapRingHom (algebraMap (ZMod p) (padic_matrix_set_transform p)))
  have hF : (lift_residue_polynomial f).natDegree = f.natDegree := natDegree_map _
  have hG : (lift_residue_polynomial g).natDegree = g.natDegree := natDegree_map _
  have exists_weighted_homogeneous_monic_relation : (lift_residue_polynomial f).natDegree = 0 ∧ (lift_residue_polynomial g).natDegree = 0 := by
    induction t using OnePoint.rec with
    | infty =>
      have h_loc_23187 : lift_residue_polynomial f = 0 := h0
      rw [h_loc_23187] at hc ⊢
      exact ⟨natDegree_zero, natDegree_eq_zero_of_isUnit (isCoprime_zero_left.1 hc)⟩
    | coe w =>
      have h_loc_23187 : lift_residue_polynomial g - C w * lift_residue_polynomial f = 0 := h0
      have h_loc_23403 : lift_residue_polynomial g = C w * lift_residue_polynomial f := sub_eq_zero.1 h_loc_23187
      have hu : IsUnit (lift_residue_polynomial f) := hc.isUnit_of_dvd' (dvd_refl _) ⟨C w, by rw [h_loc_23403, mul_comm]⟩
      have eq_zero_of_rat_mul_integral := natDegree_eq_zero_of_isUnit hu
      refine ⟨eq_zero_of_rat_mul_integral, ?_⟩
      rw [h_loc_23403]
      exact Nat.le_zero.1 (eq_zero_of_rat_mul_integral ▸ natDegree_C_mul_le w _)
  have : polynomial_pair_index f g = 0 := by
    unfold polynomial_pair_index
    rw [← hF, ← hG, exists_weighted_homogeneous_monic_relation.1, exists_weighted_homogeneous_monic_relation.2]
    rfl
  omega

include hfg hδ in
theorem finite_fiber_residue_coordinates (t : OnePoint (padic_matrix_set_transform p)) : (factorization_residue_coordinates f g ⁻¹' {t}).Finite := by
  have hq := lifted_polynomial_combination_ne_zero f g hfg hδ t
  refine (((Polynomial.finite_setOf_isRoot hq).image ((↑) : padic_matrix_set_transform p → OnePoint (padic_matrix_set_transform p))).insert
    OnePoint.infty).subset ?_
  intro s hs
  induction s using OnePoint.rec with
  | infty => exact Set.mem_insert _ _
  | coe v =>
    refine Set.mem_insert_of_mem _ ⟨v, ?_, rfl⟩
    have hs' : tangent_minor_cross_identity ((lift_residue_polynomial f).eval v) ((lift_residue_polynomial g).eval v) = t := hs
    show (projective_polynomial_combination t (lift_residue_polynomial f) (lift_residue_polynomial g)).IsRoot v
    induction t using OnePoint.rec with
    | infty =>
      unfold tangent_minor_cross_identity at hs'
      split_ifs at hs' with h
      · exact h
      · exact absurd hs' (OnePoint.coe_ne_infty _)
    | coe w =>
      unfold tangent_minor_cross_identity at hs'
      split_ifs at hs' with h
      · exact absurd hs' (OnePoint.infty_ne_coe _)
      · have hw : (lift_residue_polynomial g).eval v / (lift_residue_polynomial f).eval v = w := OnePoint.coe_injective hs'
        show (lift_residue_polynomial g - C w * lift_residue_polynomial f).eval v = 0
        rw [eval_sub, eval_mul, eval_C, ← hw, div_mul_cancel₀ _ h, sub_self]

include hfg hδ in
theorem tendsto_residue_coordinates_cofinite : Tendsto (factorization_residue_coordinates f g) cofinite cofinite :=
  Tendsto.cofinite_of_finite_preimage_singleton fun t => finite_fiber_residue_coordinates f g hfg hδ t

theorem polynomial_parameter_map_apply (ξ : scalar_extension_condition_1 p M) (u : M.F) :
    matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ u) (extend_scalar_point f g hfg hδ ξ) = matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ u) ξ := by
  haveI : Infinite (OnePoint (padic_matrix_set_transform p)) := Infinite.of_injective _ OnePoint.coe_injective
  have h1 := TranscendentalParameter.tendsto_specialized_pairing (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) u) (extend_scalar_point f g hfg hδ ξ)
  have h2 := (TranscendentalParameter.tendsto_specialized_pairing (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) u) ξ).comp (tendsto_residue_coordinates_cofinite f g hfg hδ)
  simp only [exceptional_cutoff_factorization, TranscendentalParameter.recover_lattice_coordinate, Function.comp_def] at h1 h2
  exact tendsto_nhds_unique h1 h2

theorem integral_test_map (ξ : scalar_extension_condition_1 p M) : isi_100 (extend_scalar_point f g hfg hδ ξ) = isi_100 ξ := by
  unfold extend_scalar_point
  exact (Mri_100.pairing_le_and_norm_eq _ _ _ ξ ξ).2

end ExtendedRiemannHypothesis_1.ring_lift_compatible
