module

public import P.MinpolyEqOfMonicIrreducible_M26907
public import P.GaloisFieldMeasureCondition_M09036
public import P.MaximalIdealMapFixed_M66853
public import P.ResidueWeightEqSucc_M71103
public import P.Place_M18843
public import P.NormalizeEqSelfOfZero_M27767

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.GaloisCompositum

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem auxiliary_galois_estimate (hH : com_125.Field.Quantitative_1.galois_field_measure_condition L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_arg_5990 : ℕ, c₀ ≤ h_arg_5990 → ∀ (eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1), x₀ ≤ GeneratedFunctionAlgebra.x →
    ∀ v : R.supp → Fin GeneratedFunctionAlgebra.I → BlowupSequenceOpenCover.PrimeSumParameters_1 L, (∀ p b, (R.L' p).witt_root_prime_sum_condition GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible (GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1) (v p b)) →
    ∀ (X : R.FinitePadicDifferentialData → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q) (SiegelGeometryCoreHypotheses : Fin GeneratedFunctionAlgebra.I → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D R.q'), R.padic_coordinate_compatibility X SiegelGeometryCoreHypotheses →
      ∀ p ∈ R.selected_support, GeneratedFunctionAlgebra.etale_solution_of_mem_span_pow_mul * R.log_q_card_factor - GeneratedFunctionAlgebra.etale_solution_of_mem_span_pow_mul * GeneratedFunctionAlgebra.x ^ (-8 : ℝ) ≤
        (R.equivariant_residue_model p.1).b (R.differential_coordinate_value X SiegelGeometryCoreHypotheses) ((R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.generated_coordinate_element X SiegelGeometryCoreHypotheses)) := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun h_arg_5990 _ eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B => ⟨1, fun GeneratedFunctionAlgebra R hx v _ X SiegelGeometryCoreHypotheses hU p _ => ?_⟩⟩
  haveI := GeneratedFunctionAlgebra.modulus_ne_zero
  have h_diff : (0 : ℝ) < R.Z := by linarith [R.number_field_measure_eq]
  have hh : 0 < GeneratedFunctionAlgebra.h := lt_of_lt_of_le (by positivity) R.scale_pow_le_height
  have hx0 : 0 < GeneratedFunctionAlgebra.x := by linarith
  have ht : 0 ≤ GeneratedFunctionAlgebra.etale_solution_of_mem_span_pow_mul := by unfold ArithmeticEstimateData.etale_solution_of_mem_span_pow_mul ArithmeticEstimateData.a₀; positivity
  let e : (R.FinitePadicDifferentialData → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q) × (Fin GeneratedFunctionAlgebra.I → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D R.q') ≃
      (R.FinitePadicDifferentialData → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q) × (Fin GeneratedFunctionAlgebra.I → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D R.q') :=
    { toFun := fun z => (fun k => z.1 k + basis_coordinates_mod (GeneratedFunctionAlgebra.w.is_transcendence_basis_sum_elim 1) GeneratedFunctionAlgebra.q (-exists_uniform_adjoint_residual_bound (GeneratedFunctionAlgebra.w.is_transcendence_basis_sum_elim 1) (z.2 (R.differential_coordinate_index k))), z.2)
      invFun := fun z => (fun k => z.1 k - basis_coordinates_mod (GeneratedFunctionAlgebra.w.is_transcendence_basis_sum_elim 1) GeneratedFunctionAlgebra.q (-exists_uniform_adjoint_residual_bound (GeneratedFunctionAlgebra.w.is_transcendence_basis_sum_elim 1) (z.2 (R.differential_coordinate_index k))), z.2)
      left_inv := fun z => Prod.ext (funext fun k => add_sub_cancel_right _ _) rfl
      right_inv := fun z => Prod.ext (funext fun k => sub_add_cancel _ _) rfl }
  have hU' : siegel_uniformization_1 fun o => ((fun k => X k o), fun b => SiegelGeometryCoreHypotheses b o) := hU
  have h_mem_1269 : siegel_uniformization_1 (exi_114 (fun o k => R.characteristic_coordinate_family X SiegelGeometryCoreHypotheses k o) (fun o b => SiegelGeometryCoreHypotheses b o)) := siegel_uniformization_comp_equiv hU' e
  have hme_110 : siegel_uniformization_1 (fun o k => R.characteristic_coordinate_family X SiegelGeometryCoreHypotheses k o) := siegel_uniformization_fst_of_prod_1 h_mem_1269
  have hL2 : Loc (fun o => ((fun b => basis_coordinates_mod (GeneratedFunctionAlgebra.w.is_transcendence_basis_sum_elim 1) (Q ^ R.r') (GeneratedFunctionAlgebra.w.conjugate_integer_family 1 (SiegelGeometryCoreHypotheses b) o)),
      fun k => R.characteristic_coordinate_family X SiegelGeometryCoreHypotheses k o)) := by
    obtain ⟨I, hI⟩ := hU'.1
    refine ⟨I, fun ω ω' hω => ?_⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hI hω)
    have hX : ∀ k, X k ω = X k ω' := fun k => congrFun h1 k
    have h_le_6741 : ∀ b, SiegelGeometryCoreHypotheses b ω = SiegelGeometryCoreHypotheses b ω' := fun b => congrFun h2 b
    simp only [AuxiliaryParameterBounds.characteristic_coordinate_family, com_125.Field.Quantitative_1.FlatUltrafilterModel.galois_translate, com_125.Field.Quantitative_1.FlatUltrafilterModel.conjugate_integer_family, hX, h_le_6741]
  have h_loc_22143 : (R.differential_coordinate_value X SiegelGeometryCoreHypotheses).mul_volume_ball_le_lintegral_of_circle_average = 0 := (mem_polar_cone_of_local hme_110.1).mul_volume_ball_le_lintegral_of_circle_average
  have h_loc_6916 : (GeneratedFunctionAlgebra.etale_solution_of_mem_span_pow_mul.toNNReal • R.joint_observable_filtration X SiegelGeometryCoreHypotheses).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    rw [Mri_100.residue_weight_eq_succ]
    unfold AuxiliaryParameterBounds.joint_observable_filtration
    rw [(mem_polar_cone_of_local hL2).mul_volume_ball_le_lintegral_of_circle_average, mul_zero]
  have hb := ((R.equivariant_residue_model p.1).exists_alg_closed_valuation_extension.pairing_le_and_dist_sq_le (R.differential_coordinate_value X SiegelGeometryCoreHypotheses) (GeneratedFunctionAlgebra.etale_solution_of_mem_span_pow_mul.toNNReal • R.joint_observable_filtration X SiegelGeometryCoreHypotheses)).1
  have hip : matrix_family_bilinear_form (R.differential_coordinate_value X SiegelGeometryCoreHypotheses) (R.joint_observable_filtration X SiegelGeometryCoreHypotheses) = R.log_q_card_factor := by
    rw [matrix_family_pairing_comm]
    unfold AuxiliaryParameterBounds.joint_observable_filtration AuxiliaryParameterBounds.differential_coordinate_value
    rw [pairing_eq_entropy_of_observable hL2 (coordinate_pair_relation (fun o b => basis_coordinates_mod (GeneratedFunctionAlgebra.w.is_transcendence_basis_sum_elim 1) (Q ^ R.r') (GeneratedFunctionAlgebra.w.conjugate_integer_family 1 (SiegelGeometryCoreHypotheses b) o))
      (fun o k => R.characteristic_coordinate_family X SiegelGeometryCoreHypotheses k o)), entropy_uniform hme_110]
    unfold AuxiliaryParameterBounds.log_q_card_factor
    simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    ring
  rw [com_125.normalize_eq_self_of_zero h_loc_22143, com_125.normalize_eq_self_of_zero h_loc_6916, matrix_family_bilinear_form_smul_right, hip, Real.coe_toNNReal _ ht] at hb
  have h_le_3716 : 0 ≤ GeneratedFunctionAlgebra.etale_solution_of_mem_span_pow_mul * GeneratedFunctionAlgebra.x ^ (-8 : ℝ) := mul_nonneg ht (Real.rpow_nonneg hx0.le _)
  show GeneratedFunctionAlgebra.etale_solution_of_mem_span_pow_mul * R.log_q_card_factor - GeneratedFunctionAlgebra.etale_solution_of_mem_span_pow_mul * GeneratedFunctionAlgebra.x ^ (-8 : ℝ) ≤
    (R.equivariant_residue_model p.1).exists_alg_closed_valuation_extension.b (R.differential_coordinate_value X SiegelGeometryCoreHypotheses) ((R.equivariant_residue_model p.1).exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent (GeneratedFunctionAlgebra.etale_solution_of_mem_span_pow_mul.toNNReal • R.joint_observable_filtration X SiegelGeometryCoreHypotheses))
  linarith

end ExtendedRiemannHypothesis_1.GaloisCompositum
