module

public import P.HypersurfacePresentationInr_M57269
public import P.ObservableRelationPrimePowerZeroOne_M31879
public import P.ConfigurationMapNormalization_M39691
public import P.BoundedAndZeroSmul_M52753
public import P.LogPlaceWeightNonneg_M77177
public import P.ValuationBoundOfCanonicalData_M60014
public import P.CardBasisEqCardAut_M09991
public import P.MaximalIdealMapFixed_M66853
public import P.PadicCoefficientProj_M06874
public import P.ReduceCoordinatesApply_M41598

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace LocalFieldMeasures

open Ari_102.PrimeLocalAnalysis.FiniteMeasureModels

set_option maxHeartbeats 800000 in
theorem generated_function_algebra_bound :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_arg_5990 : ℕ, c₀ ≤ h_arg_5990 → ∀ (eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1), x₀ ≤ GeneratedFunctionAlgebra.x →
    ∀ (X : R.FinitePadicDifferentialData → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q) (SiegelGeometryCoreHypotheses : Fin GeneratedFunctionAlgebra.I → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D R.q'), R.padic_coordinate_compatibility X SiegelGeometryCoreHypotheses →
    haveI := GeneratedFunctionAlgebra.modulus_ne_zero
    haveI : NeZero (Q ^ R.r') := ⟨pow_ne_zero _ R.q_prime.ne_zero⟩
    siegel_uniformization_1 (padic_differential_extension R X SiegelGeometryCoreHypotheses) ∧ siegel_uniformization_1 (paired_coordinate_map_2 R X SiegelGeometryCoreHypotheses) ∧ Real.log (Fintype.card (R.FinitePadicDifferentialData → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q)) ≤ R.Z ∧
      Real.log (Fintype.card ((Fin GeneratedFunctionAlgebra.I → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D (Q ^ R.r')) × (R.FinitePadicDifferentialData → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q))) ≤ R.Z := by
  intro β₀ A a K₀ Q cH
  obtain ⟨curve_point_bound_of_auxiliary_bounds, h_loc_9592⟩ := AuxiliaryParameterBounds.configuration_map_normalization (L := L) β₀ A a K₀ Q cH
  refine ⟨curve_point_bound_of_auxiliary_bounds, fun h_arg_5990 h_arg_5637 eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B => ?_⟩
  obtain ⟨differential_criterion_of_chordal_bounds, h_loc_6051⟩ := h_loc_9592 h_arg_5990 h_arg_5637 eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) := ⟨_, rfl⟩
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ d := by rw [hd]; exact_mod_cast Fintype.card_pos
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := by linarith
  obtain ⟨inverse_matrix_relations, h_loc_1940⟩ : ∃ inverse_matrix_relations : ℝ, inverse_matrix_relations = (a + 12) * cH + 10 * (a + 8) := ⟨_, rfl⟩
  refine ⟨max differential_criterion_of_chordal_bounds 16, fun GeneratedFunctionAlgebra R hx X SiegelGeometryCoreHypotheses h_le_664 => ?_⟩
  haveI := GeneratedFunctionAlgebra.modulus_ne_zero
  haveI : NeZero (Q ^ R.r') := ⟨pow_ne_zero _ R.q_prime.ne_zero⟩
  have h_loc_22074 : (16 : ℝ) ≤ GeneratedFunctionAlgebra.x := le_trans (le_max_right _ _) hx
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h_loc_12374⟩ := h_loc_6051 GeneratedFunctionAlgebra R (le_trans (le_max_left _ _) hx)
  have hx1 : (1 : ℝ) ≤ GeneratedFunctionAlgebra.x := by linarith
  have hx0 : (0 : ℝ) < GeneratedFunctionAlgebra.x := by linarith
  have h_le_2021 : 0 ≤ Real.log GeneratedFunctionAlgebra.x := Real.log_nonneg hx1
  have h_lt_256 : 0 < Real.log GeneratedFunctionAlgebra.x := Real.log_pos (by linarith)
  have h_le_2154 : Real.log GeneratedFunctionAlgebra.x ≤ GeneratedFunctionAlgebra.x := by have := Real.log_le_sub_one_of_pos hx0; linarith
  have hcc : 1 ≤ c := le_trans R.one_le_height_constant R.height_constant_le
  have hT : (100 : ℝ) ≤ GeneratedFunctionAlgebra.sc.T := GeneratedFunctionAlgebra.sc.hundred_le_thirtieth_power
  have hme_102 : GeneratedFunctionAlgebra.sc.T ≤ GeneratedFunctionAlgebra.sc.T ^ c := le_self_pow₀ (by linarith) (by omega)
  have h_le_5646 : GeneratedFunctionAlgebra.sc.T ≤ GeneratedFunctionAlgebra.h := le_trans hme_102 GeneratedFunctionAlgebra.exists_normal_closure_valuations.scale_pow_le_2
  have hh : 0 < GeneratedFunctionAlgebra.h := by linarith
  have h_loc_16353 : GeneratedFunctionAlgebra.h ≤ GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.sc.T := le_mul_of_one_le_right (by linarith) (by linarith)
  have h_le_7992 : GeneratedFunctionAlgebra.h ≤ GeneratedFunctionAlgebra.sc.lo :=
    le_trans h_loc_16353 (le_trans (le_self_pow₀ (by nlinarith) (by omega)) GeneratedFunctionAlgebra.exists_normal_closure_valuations.lower_scale_ge)
  have h_le_1780 : (1 : ℝ) ≤ GeneratedFunctionAlgebra.sc.lo := by linarith
  have ha0 : 0 < GeneratedFunctionAlgebra.a₀ := by show 0 < GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x; exact mul_pos hh hx0
  have h_lt_1326 : (0 : ℝ) < R.q₀ := by exact_mod_cast R.base_prime.pos
  have h_loc_14010 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.base_prime.one_lt.le
  have number_field_polynomial_4 : 1 ≤ inverse_matrix_relations := by
    have ha := R.parameter_nonneg
    have h_mem_1800 : (1 : ℝ) ≤ cH := by exact_mod_cast R.one_le_height_constant
    rw [h_loc_1940]; nlinarith
  have hxq : GeneratedFunctionAlgebra.x ≤ (R.q₀ : ℝ) :=
    calc GeneratedFunctionAlgebra.x = GeneratedFunctionAlgebra.x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ GeneratedFunctionAlgebra.x ^ inverse_matrix_relations := Real.rpow_le_rpow_of_exponent_le hx1 number_field_polynomial_4
      _ ≤ R.q₀ := by rw [h_loc_1940]; exact R.generator_pow_le_threshold
  have h_le_5399 : 2 ≤ Real.log R.q₀ := by
    rw [Real.le_log_iff_exp_le h_lt_1326]
    have he := Real.exp_one_lt_d9
    have he0 := Real.exp_pos 1
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have h_lt_1202 : 0 ≤ Real.log R.q₀ := by linarith
  have h_loc_816 : (R.q' : ℝ) = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ GeneratedFunctionAlgebra.sc.n := by simp [AuxiliaryParameterBounds.q']
  have h_loc_12463 : (0 : ℝ) < R.q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne R.q')
  have h_loc_1238 : (1 : ℝ) ≤ GeneratedFunctionAlgebra.sc.lo ^ 3 := one_le_pow₀ h_le_1780
  have h_loc_10235 : (R.q' : ℝ) * GeneratedFunctionAlgebra.sc.lo ^ 3 ≤ GeneratedFunctionAlgebra.q := by rw [h_loc_816]; exact R.scale_product_le
  have h_le_5184 : (R.q' : ℝ) ≤ GeneratedFunctionAlgebra.q := by nlinarith
  have h_le_4629 : Real.log R.q' ≤ Real.log GeneratedFunctionAlgebra.q := Real.log_le_log h_loc_12463 h_le_5184
  have h_loc_3603 : Real.log GeneratedFunctionAlgebra.q ≤ 2 * GeneratedFunctionAlgebra.x ^ 2 := GeneratedFunctionAlgebra.log_modulus_le
  have hN : (GeneratedFunctionAlgebra.N : ℝ) ≤ GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.x := by
    have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin GeneratedFunctionAlgebra.N)))
      (t := (Finset.univ : Finset (Fin GeneratedFunctionAlgebra.I))) (f := GeneratedFunctionAlgebra.eval_sum_elim_eq_algebra_map_mul) (by intro x _; exact Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at h
    have h' : (GeneratedFunctionAlgebra.N : ℝ) = ∑ b : Fin GeneratedFunctionAlgebra.I,
        (((Finset.univ.filter fun ν => GeneratedFunctionAlgebra.eval_sum_elim_eq_algebra_map_mul ν = b).card : ℕ) : ℝ) := by exact_mod_cast h
    rw [h']
    calc ∑ b : Fin GeneratedFunctionAlgebra.I, (((Finset.univ.filter fun ν => GeneratedFunctionAlgebra.eval_sum_elim_eq_algebra_map_mul ν = b).card : ℕ) : ℝ)
        ≤ ∑ _b : Fin GeneratedFunctionAlgebra.I, GeneratedFunctionAlgebra.x := Finset.sum_le_sum fun b _ => GeneratedFunctionAlgebra.fiber_card_le_1 b
      _ = GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.x := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpc : (R.exists_denominator_dual_derivation_basis : ℝ) ≤ 3 * Real.log R.q₀ := by
    unfold AuxiliaryParameterBounds.exists_denominator_dual_derivation_basis AuxiliaryParameterBounds.section_induced_morphism AuxiliaryParameterBounds.exists_integral_tuple_of_valuation_bound
    have hη : 0 < GeneratedFunctionAlgebra.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) GeneratedFunctionAlgebra.log_bound_6
    have hM : (1 : ℝ) ≤ R.M₀ := by exact_mod_cast R.initial_bound_pos_1
    exact integrable_scale_le_three_mul (div_pos hη (by linarith))
      (le_trans (div_le_self hη.le hM) (le_trans GeneratedFunctionAlgebra.scale_eq_4 (by norm_num))) h_le_5399
  have hI0 : (0 : ℝ) ≤ GeneratedFunctionAlgebra.I := Nat.cast_nonneg _
  have h_le_5228 : (Fintype.card R.FinitePadicDifferentialData : ℝ) + GeneratedFunctionAlgebra.I ≤ GeneratedFunctionAlgebra.I * (GeneratedFunctionAlgebra.x + 3 * Real.log R.q₀ + 1) := by
    have : Fintype.card R.FinitePadicDifferentialData = GeneratedFunctionAlgebra.N + GeneratedFunctionAlgebra.I * R.exists_denominator_dual_derivation_basis := by
      simp [AuxiliaryParameterBounds.FinitePadicDifferentialData, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    rw [this]
    push_cast
    have h1 := mul_le_mul_of_nonneg_left hpc hI0
    linarith
  have h_loc_20489 : (Fintype.card GeneratedFunctionAlgebra.w.D : ℝ) = d := by rw [hd, GaloisIntegers.card_basis_eq_card_aut GeneratedFunctionAlgebra.w.toMaskedCoefficientBounds]
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = 2 * d * (GeneratedFunctionAlgebra.x + 3 * Real.log R.q₀ + 1) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hS]; have := mul_nonneg has_matrix_derivative_at_ratio (by linarith : (0 : ℝ) ≤ GeneratedFunctionAlgebra.x + 3 * Real.log R.q₀ + 1); linarith
  have h_loc_15676 : ((Fintype.card R.FinitePadicDifferentialData : ℝ) + GeneratedFunctionAlgebra.I) * (d * (2 * GeneratedFunctionAlgebra.x ^ 2)) ≤ GeneratedFunctionAlgebra.I * (GeneratedFunctionAlgebra.x ^ 2 * S) := by
    have := mul_le_mul_of_nonneg_right h_le_5228 (mul_nonneg has_matrix_derivative_at_ratio (by positivity : (0 : ℝ) ≤ 2 * GeneratedFunctionAlgebra.x ^ 2))
    rw [hS]; linarith
  have hP0 : (0 : ℝ) ≤ Fintype.card R.FinitePadicDifferentialData := Nat.cast_nonneg _
  have hUp : siegel_uniformization_1 fun o => ((fun k => X k o), fun b => SiegelGeometryCoreHypotheses b o) := h_le_664
  have h_mem_1589 : siegel_uniformization_1 (fun o b => SiegelGeometryCoreHypotheses b o) := uniformization_right (E := fun o k => X k o) hUp
  have h_loc_252 : ∀ b, siegel_uniformization_1 (SiegelGeometryCoreHypotheses b) := fun b => ((joint_iff_marginals_and_independence (E := fun b o => SiegelGeometryCoreHypotheses b o)).1 h_mem_1589).1 b
  let e : (R.FinitePadicDifferentialData → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q) × (Fin GeneratedFunctionAlgebra.I → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D R.q') ≃
      (R.FinitePadicDifferentialData → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q) × (Fin GeneratedFunctionAlgebra.I → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D R.q') :=
    { toFun := fun z => (fun k => z.1 k + basis_coordinates_mod (GeneratedFunctionAlgebra.w.is_transcendence_basis_sum_elim 1) GeneratedFunctionAlgebra.q (-exists_uniform_adjoint_residual_bound (GeneratedFunctionAlgebra.w.is_transcendence_basis_sum_elim 1) (z.2 (R.differential_coordinate_index k))), z.2)
      invFun := fun z => (fun k => z.1 k - basis_coordinates_mod (GeneratedFunctionAlgebra.w.is_transcendence_basis_sum_elim 1) GeneratedFunctionAlgebra.q (-exists_uniform_adjoint_residual_bound (GeneratedFunctionAlgebra.w.is_transcendence_basis_sum_elim 1) (z.2 (R.differential_coordinate_index k))), z.2)
      left_inv := fun z => Prod.ext (funext fun k => add_sub_cancel_right _ _) rfl
      right_inv := fun z => Prod.ext (funext fun k => sub_add_cancel _ _) rfl }
  have h_mem_1269 : siegel_uniformization_1 (exi_114 (fun o k => R.characteristic_coordinate_family X SiegelGeometryCoreHypotheses k o) (fun o b => SiegelGeometryCoreHypotheses b o)) := siegel_uniformization_comp_equiv hUp e
  have hme_110 : siegel_uniformization_1 (fun o k => R.characteristic_coordinate_family X SiegelGeometryCoreHypotheses k o) := siegel_uniformization_fst_of_prod_1 h_mem_1269
  refine ⟨hme_110, ?_, ?_, ?_⟩
  ·
    have hdvd : Q ^ R.r' ∣ R.q' := by unfold AuxiliaryParameterBounds.q'; exact Dvd.intro _ rfl
    let φ : ZMod R.q' →+ ZMod (Q ^ R.r') := (ZMod.castHom hdvd (ZMod (Q ^ R.r'))).toAddMonoidHom
    have hφ : Function.Surjective φ := ZMod.ringHom_surjective (ZMod.castHom hdvd (ZMod (Q ^ R.r')))
    let f : (Fin GeneratedFunctionAlgebra.I → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D R.q') →+ (Fin GeneratedFunctionAlgebra.I → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D (Q ^ R.r')) :=
      AddMonoidHom.compLeft (AddMonoidHom.compLeft φ GeneratedFunctionAlgebra.w.D) (Fin GeneratedFunctionAlgebra.I)
    have pairing_sub_left : Function.Surjective f := fun y =>
      ⟨fun b j => (hφ (y b j)).choose, funext fun b => funext fun j => (hφ (y b j)).choose_spec⟩
    have h_loc_19390 : padic_coefficient_condition f := ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.PrimeResidues_9.padic_condition_of_surjective_1 f pairing_sub_left
    have hlo_119 := Ari_102.PrimeLocalAnalysis.siegel_uniformization_1.swap h_mem_1269
    have h2 := Ari_102.PrimeLocalAnalysis.PrimeAverages.uniformization_comp hlo_119 h_loc_19390 (Ari_102.PrimeLocalAnalysis.uniform_fibers_of_equiv (Equiv.refl _))
    convert h2 using 1
    funext o
    refine Prod.ext ?_ rfl
    funext b j
    show basis_coordinates_mod (GeneratedFunctionAlgebra.w.is_transcendence_basis_sum_elim 1) (Q ^ R.r') (GeneratedFunctionAlgebra.w.conjugate_integer_family 1 (SiegelGeometryCoreHypotheses b) o) j = φ (SiegelGeometryCoreHypotheses b o j)
    simp only [com_125.Field.Quantitative_1.FlatUltrafilterModel.conjugate_integer_family]
    rw [ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.PlaceMeasure_7.reduce_coordinates_apply]
    simp only [φ, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, ZMod.castHom_apply, ZMod.cast_eq_val]
  ·
    have hc1 : Real.log (Fintype.card (R.FinitePadicDifferentialData → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q)) = R.log_q_card_factor := by
      unfold AuxiliaryParameterBounds.log_q_card_factor
      simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
      ring
    rw [hc1]; exact h_loc_12374
  ·
    have nor_101 : Real.log (Fintype.card ((Fin GeneratedFunctionAlgebra.I → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D (Q ^ R.r')) × (R.FinitePadicDifferentialData → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q))) =
        GeneratedFunctionAlgebra.I * (Fintype.card GeneratedFunctionAlgebra.w.D * (R.r' * Real.log Q)) + R.log_q_card_factor := by
      rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
      unfold AuxiliaryParameterBounds.log_q_card_factor
      simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow, Fintype.card_fin]
      ring
    rw [nor_101]
    have h_lt_421 : (0 : ℝ) < Q := by exact_mod_cast R.q_prime.pos
    have h_loc_16921 : (Q : ℝ) ^ R.r' ≤ R.q' := by
      rw [h_loc_816]; exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ h_loc_14010)
    have h_le_5163 : R.r' * Real.log Q ≤ Real.log GeneratedFunctionAlgebra.q := by
      rw [← Real.log_pow]; exact (Real.log_le_log (by positivity) h_loc_16921).trans h_le_4629
    have h_le_3345 : 0 ≤ Real.log GeneratedFunctionAlgebra.q := by linarith [GeneratedFunctionAlgebra.sq_le_log, sq_nonneg GeneratedFunctionAlgebra.x]
    have h_mem_1351 : R.log_q_card_factor = Fintype.card R.FinitePadicDifferentialData * (Fintype.card GeneratedFunctionAlgebra.w.D * Real.log GeneratedFunctionAlgebra.q) := by
      unfold AuxiliaryParameterBounds.log_q_card_factor; ring
    have hD0 : (0 : ℝ) ≤ Fintype.card GeneratedFunctionAlgebra.w.D := Nat.cast_nonneg _
    have hsum : GeneratedFunctionAlgebra.I * (Fintype.card GeneratedFunctionAlgebra.w.D * (R.r' * Real.log Q)) + R.log_q_card_factor ≤
        ((Fintype.card R.FinitePadicDifferentialData : ℝ) + GeneratedFunctionAlgebra.I) * (d * (2 * GeneratedFunctionAlgebra.x ^ 2)) := by
      rw [h_mem_1351, h_loc_20489]
      have h1 : GeneratedFunctionAlgebra.I * (d * (R.r' * Real.log Q)) ≤ GeneratedFunctionAlgebra.I * (d * (2 * GeneratedFunctionAlgebra.x ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h_le_5163.trans h_loc_3603) has_matrix_derivative_at_ratio) hI0
      have h2 : (Fintype.card R.FinitePadicDifferentialData : ℝ) * (d * Real.log GeneratedFunctionAlgebra.q) ≤ Fintype.card R.FinitePadicDifferentialData * (d * (2 * GeneratedFunctionAlgebra.x ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_loc_3603 has_matrix_derivative_at_ratio) hP0
      linarith
    refine hsum.trans (h_loc_15676.trans ?_)
    obtain ⟨G, hG⟩ : ∃ G : ℕ, G = Fintype.card (L ≃ₐ[ℚ] L) := ⟨_, rfl⟩
    have continuous_matrix_eq : 1 ≤ G := by rw [hG]; exact Fintype.card_pos
    have rat_norm_inv_two_le_one : (2 : ℝ) ≤ R.q₀ := by exact_mod_cast R.base_prime.two_le
    have h_le_7014 : d ≤ (R.q₀ : ℝ) ^ G := by
      rw [hd, ← hG]
      calc (G : ℝ) ≤ 2 ^ G := by exact_mod_cast (Nat.lt_two_pow_self).le
        _ ≤ (R.q₀ : ℝ) ^ G := pow_le_pow_left₀ (by norm_num) rat_norm_inv_two_le_one G
    have h_le_5005 : Real.log R.q₀ ≤ R.q₀ := (Real.log_le_sub_one_of_pos h_lt_1326).trans (by linarith)
    have polynomial_field_data : S ≤ 2 * d * (5 * R.q₀) := by
      have combine_arithmetic_bounds : GeneratedFunctionAlgebra.x + 3 * Real.log R.q₀ + 1 ≤ 5 * R.q₀ := by linarith
      rw [hS]; exact mul_le_mul_of_nonneg_left combine_arithmetic_bounds (by linarith)
    have hxa : GeneratedFunctionAlgebra.x ^ a * GeneratedFunctionAlgebra.x ^ 2 ≤ GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hx0]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith [R.parameter_nonneg])
    have h_ne_zero_646 : 10 * (R.q₀ : ℝ) ^ (G + 1) ≤ (R.q₀ : ℝ) ^ (10 * G) := by
      have h_loc_9582 : (2 : ℝ) ^ 8 ≤ (R.q₀ : ℝ) ^ (9 * G - 1) :=
        (pow_le_pow_left₀ (by norm_num) rat_norm_inv_two_le_one 8).trans (pow_le_pow_right₀ (by linarith) (by omega))
      have he : (R.q₀ : ℝ) ^ (10 * G) = (R.q₀ : ℝ) ^ (G + 1) * (R.q₀ : ℝ) ^ (9 * G - 1) := by
        rw [← pow_add]; congr 1; omega
      rw [he]
      have : (0 : ℝ) ≤ (R.q₀ : ℝ) ^ (G + 1) := by positivity
      nlinarith
    have h_ne_zero_950 : 0 ≤ GeneratedFunctionAlgebra.x ^ a := Real.rpow_nonneg hx0.le _
    have h_le_6490 : 0 ≤ GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
    have int_109 := R.power_product_le_z
    rw [← hG] at int_109
    calc (GeneratedFunctionAlgebra.I : ℝ) * (GeneratedFunctionAlgebra.x ^ 2 * S) ≤ GeneratedFunctionAlgebra.x ^ a * (GeneratedFunctionAlgebra.x ^ 2 * (2 * d * (5 * R.q₀))) :=
          mul_le_mul GeneratedFunctionAlgebra.mem_section_of_mem_ideal (mul_le_mul_of_nonneg_left polynomial_field_data (by positivity)) (by positivity) h_ne_zero_950
      _ = 10 * (d * R.q₀) * (GeneratedFunctionAlgebra.x ^ a * GeneratedFunctionAlgebra.x ^ 2) := by ring
      _ ≤ 10 * ((R.q₀ : ℝ) ^ G * R.q₀) * GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_le_7014 (by linarith)) (by norm_num))
            hxa (by positivity) (by positivity)
      _ = 10 * (R.q₀ : ℝ) ^ (G + 1) * GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) := by ring
      _ ≤ (R.q₀ : ℝ) ^ (10 * G) * GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) := mul_le_mul_of_nonneg_right h_ne_zero_646 h_le_6490
      _ ≤ R.Z := int_109

end LocalFieldMeasures

end ExtendedRiemannHypothesis_1
