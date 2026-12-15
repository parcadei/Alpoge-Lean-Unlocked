module

public import P.MinpolyEqOfMonicIrreducible_M26907
public import P.BoundedAndZeroSmul_M52753
public import P.LogPlaceWeightNonneg_M77177
public import P.MonodromyComparisonBound_M77629
public import P.ValuationBoundOfCanonicalData_M60014
public import P.CardBasisEqCardAut_M09991
public import P.MaximalIdealMapFixed_M66853

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.GaloisLogMeasure

theorem le_of_sq_le_sq_of_nonneg {u v : ℝ} (wed_100 : 0 ≤ v) (h : u ^ 2 ≤ v ^ 2) : u ≤ v := by
  by_contra hc
  push_neg at hc
  nlinarith [mul_pos (sub_pos.2 hc) (by linarith : (0 : ℝ) < u + v)]

theorem sqrt_le_mul_sqrt {t I x S : ℝ} (hI : 0 ≤ I) (hx : 0 ≤ x) (h : t ≤ I * (x ^ 2 * S)) :
    Real.sqrt t ≤ Real.sqrt I * (x * Real.sqrt S) := by
  have e : Real.sqrt I * (x * Real.sqrt S) = Real.sqrt (I * (x ^ 2 * S)) := by
    rw [Real.sqrt_mul hI, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hx]
  rw [e]
  exact Real.sqrt_le_sqrt h

end ExtendedRiemannHypothesis_1.GaloisLogMeasure

namespace ExtendedRiemannHypothesis_1

open MeasureTheory
open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem AuxiliaryParameterBounds.exists_generated_algebra_threshold_1 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_arg_5990 : ℕ, c₀ ≤ h_arg_5990 → ∀ (eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1), x₀ ≤ GeneratedFunctionAlgebra.x →
    ∀ v : R.supp → Fin GeneratedFunctionAlgebra.I → BlowupSequenceOpenCover.PrimeSumParameters_1 L, (∀ p b, (R.L' p).witt_root_prime_sum_condition GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible (GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1) (v p b)) →
    ∀ (X : R.FinitePadicDifferentialData → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q) (SiegelGeometryCoreHypotheses : Fin GeneratedFunctionAlgebra.I → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D R.q'), R.padic_coordinate_compatibility X SiegelGeometryCoreHypotheses →
      ∑ p ∈ R.lie_102, GeneratedFunctionAlgebra.w.log_place_weight p.1 * isi_100 (R.local_differential_average p.1 p.2 (v p) X SiegelGeometryCoreHypotheses) +
          ∑ p ∈ R.selected_support, GeneratedFunctionAlgebra.w.log_place_weight p.1 * isi_100 (R.generated_coordinate_element X SiegelGeometryCoreHypotheses) ≤
        GeneratedFunctionAlgebra.a₀ * GeneratedFunctionAlgebra.x ^ 5 * Real.sqrt GeneratedFunctionAlgebra.I := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c2, nor_101⟩ := GaloisAction_2.valuation_bound_of_canonical_data (L := L) β₀ A a K₀ Q cH
  refine ⟨max 4 c2, fun h_arg_5990 h_arg_5637 eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B => ?_⟩
  have hlo_110 : 4 ≤ h_arg_5990 := le_trans (le_max_left _ _) h_arg_5637
  obtain ⟨deformed_anticommutator, hx2⟩ := nor_101 h_arg_5990 (le_trans (le_max_right _ _) h_arg_5637) eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) := ⟨_, rfl⟩
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ d := by rw [hd]; exact_mod_cast Fintype.card_pos
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := by linarith
  obtain ⟨inverse_matrix_relations, h_loc_1940⟩ : ∃ inverse_matrix_relations : ℝ, inverse_matrix_relations = (a + 12) * cH + 10 * (a + 8) := ⟨_, rfl⟩
  obtain ⟨ScaledDerivationConditions, h_diff⟩ : ∃ ScaledDerivationConditions : ℝ,
      ScaledDerivationConditions = 40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31)) := ⟨_, rfl⟩
  obtain ⟨cubic_parameter_bound, -, hx3⟩ := GaloisLogMeasure.monodromy_comparison_bound d (max 1 inverse_matrix_relations) (max 1 ScaledDerivationConditions) (Real.log K₀) exists_normalized_moment_derivative
    (le_max_left _ _) (le_max_left _ _) (Real.log_natCast_nonneg K₀)
  refine ⟨max (max deformed_anticommutator cubic_parameter_bound) 16, fun GeneratedFunctionAlgebra R hx v wed_100 X SiegelGeometryCoreHypotheses h_le_664 => ?_⟩
  haveI := GeneratedFunctionAlgebra.modulus_ne_zero
  have h_le_4864 : deformed_anticommutator ≤ GeneratedFunctionAlgebra.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have h_le_2052 : cubic_parameter_bound ≤ GeneratedFunctionAlgebra.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have h_loc_22074 : (16 : ℝ) ≤ GeneratedFunctionAlgebra.x := le_trans (le_max_right _ _) hx
  obtain ⟨-, h_arg_13441, -⟩ := hx2 GeneratedFunctionAlgebra R h_le_4864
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
  have h_loc_8350 : (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : ℝ) ≤ GeneratedFunctionAlgebra.x * Real.log GeneratedFunctionAlgebra.x ^ 2 + 1 := by
    unfold ArithmeticEstimateData.minpoly_eq_of_monic_irreducible; exact (Nat.ceil_lt_add_one (mul_nonneg hx0.le (sq_nonneg _))).le
  have h_le_2206 : 1 ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible := by unfold ArithmeticEstimateData.minpoly_eq_of_monic_irreducible; exact Nat.ceil_pos.mpr (mul_pos hx0 (pow_pos h_lt_256 2))
  have h_loc_4148 : (1 : ℝ) ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible := by exact_mod_cast h_le_2206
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
  have h_le_5436 : Real.log R.q₀ ≤ Real.log 2 + max 1 inverse_matrix_relations * Real.log GeneratedFunctionAlgebra.x := by
    have h1 : Real.log R.q₀ ≤ Real.log (2 * GeneratedFunctionAlgebra.x ^ inverse_matrix_relations) :=
      Real.log_le_log h_lt_1326 (by rw [h_loc_1940]; exact R.modulus_le_two_mul_pow)
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 _).ne', Real.log_rpow hx0] at h1
    have := mul_le_mul_of_nonneg_right (le_max_right 1 inverse_matrix_relations) h_le_2021
    linarith
  have h_le_5451 : (100 : ℝ) ≤ R.Z := R.number_field_measure_eq
  have h_le_6111 : 0 ≤ Real.log R.Z := Real.log_nonneg (by linarith)
  have h_le_7398 : Real.log R.Z ≤ max 1 ScaledDerivationConditions * Real.log GeneratedFunctionAlgebra.x := by
    have h1 := Real.log_le_log (by linarith) R.generated_space_le_of_mem
    rw [Real.log_rpow hx0] at h1
    have h2 : (40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31))) * Real.log GeneratedFunctionAlgebra.x ≤
        max 1 ScaledDerivationConditions * Real.log GeneratedFunctionAlgebra.x :=
      mul_le_mul_of_nonneg_right (by rw [← h_diff]; exact le_max_right 1 ScaledDerivationConditions) h_le_2021
    push_cast at h1 h2 ⊢
    linarith
  have h_le_238 : GeneratedFunctionAlgebra.x * Real.log GeneratedFunctionAlgebra.x ^ 2 ≤ R.Z := by
    have h3 : GeneratedFunctionAlgebra.x * Real.log GeneratedFunctionAlgebra.x ^ 2 ≤ GeneratedFunctionAlgebra.x ^ 3 := by
      have : Real.log GeneratedFunctionAlgebra.x ^ 2 ≤ GeneratedFunctionAlgebra.x ^ 2 := pow_le_pow_left₀ h_le_2021 h_le_2154 2
      calc GeneratedFunctionAlgebra.x * Real.log GeneratedFunctionAlgebra.x ^ 2 ≤ GeneratedFunctionAlgebra.x * GeneratedFunctionAlgebra.x ^ 2 := mul_le_mul_of_nonneg_left this hx0.le
        _ = GeneratedFunctionAlgebra.x ^ 3 := by ring
    have h4 : GeneratedFunctionAlgebra.x ^ (3 : ℕ) ≤ GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hx1
      have := R.parameter_nonneg
      push_cast
      linarith
    have h5 : GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) ≤ R.Z :=
      le_trans (le_mul_of_one_le_left (Real.rpow_pos_of_pos hx0 _).le (one_le_pow₀ h_loc_14010)) R.power_product_le_z
    linarith
  have h_lt_421 : (0 : ℝ) < Q := by exact_mod_cast R.q_prime.pos
  have h_le_8436 : 0 ≤ Real.log (Q : ℝ) := Real.log_natCast_nonneg Q
  have h_loc_18742 : Real.log (Q : ℝ) ≤ Real.log K₀ := Real.log_le_log h_lt_421 (by exact_mod_cast R.q_le_initial_bound)
  have h_loc_19016 := hx3 GeneratedFunctionAlgebra.x h_le_2052 (Real.log R.q₀) (Real.log R.Z) GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible (Real.log Q) h_lt_1202 h_le_5436 h_le_6111 h_le_7398
    (Nat.cast_nonneg _) h_loc_8350 h_le_8436 h_loc_18742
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
  have h_loc_11250 : isi_100 (R.differential_coordinate_value X SiegelGeometryCoreHypotheses) ^ 2 = R.log_q_card_factor := by
    unfold AuxiliaryParameterBounds.differential_coordinate_value
    rw [local_value_sq_eq hme_110.1, entropy_uniform hme_110]
    unfold AuxiliaryParameterBounds.log_q_card_factor
    simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    ring
  have h_loc_12374 : R.log_q_card_factor ≤ GeneratedFunctionAlgebra.I * (GeneratedFunctionAlgebra.x ^ 2 * S) := by
    unfold AuxiliaryParameterBounds.log_q_card_factor
    rw [h_loc_20489]
    have h1 := mul_le_mul_of_nonneg_left h_loc_3603 (mul_nonneg hP0 has_matrix_derivative_at_ratio)
    have h0 := mul_nonneg hI0 (mul_nonneg has_matrix_derivative_at_ratio (by positivity : (0 : ℝ) ≤ 2 * GeneratedFunctionAlgebra.x ^ 2))
    linarith
  have h_ne_zero_1014 : isi_100 (R.differential_coordinate_value X SiegelGeometryCoreHypotheses) ≤ Real.sqrt GeneratedFunctionAlgebra.I * (GeneratedFunctionAlgebra.x * Real.sqrt S) := by
    rw [← Real.sqrt_sq (matrix_norm_nonneg (R.differential_coordinate_value X SiegelGeometryCoreHypotheses))]
    exact GaloisLogMeasure.sqrt_le_mul_sqrt hI0 hx0.le (by rw [h_loc_11250]; exact h_loc_12374)
  have h_loc_24996 : observable_relation (fun o => ((fun b => basis_coordinates_mod (GeneratedFunctionAlgebra.w.is_transcendence_basis_sum_elim 1) (Q ^ R.r') (GeneratedFunctionAlgebra.w.conjugate_integer_family 1 (SiegelGeometryCoreHypotheses b) o)),
      fun k => R.characteristic_coordinate_family X SiegelGeometryCoreHypotheses k o)) (fun o => ((fun k => X k o), fun b => SiegelGeometryCoreHypotheses b o)) := by
    intro ω ω' hω
    obtain ⟨h1, h2⟩ := Prod.mk.inj hω
    have hX : ∀ k, X k ω = X k ω' := fun k => congrFun h1 k
    have h_le_6741 : ∀ b, SiegelGeometryCoreHypotheses b ω = SiegelGeometryCoreHypotheses b ω' := fun b => congrFun h2 b
    simp only [AuxiliaryParameterBounds.characteristic_coordinate_family, com_125.Field.Quantitative_1.FlatUltrafilterModel.galois_translate, com_125.Field.Quantitative_1.FlatUltrafilterModel.conjugate_integer_family, hX, h_le_6741]
  have hL2 : Loc (fun o => ((fun b => basis_coordinates_mod (GeneratedFunctionAlgebra.w.is_transcendence_basis_sum_elim 1) (Q ^ R.r') (GeneratedFunctionAlgebra.w.conjugate_integer_family 1 (SiegelGeometryCoreHypotheses b) o)),
      fun k => R.characteristic_coordinate_family X SiegelGeometryCoreHypotheses k o)) := by
    obtain ⟨I, hI⟩ := hUp.1
    exact ⟨I, fun ω ω' hω => h_loc_24996 ω ω' (hI hω)⟩
  have hcard : Real.log (Fintype.card ((R.FinitePadicDifferentialData → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q) × (Fin GeneratedFunctionAlgebra.I → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D R.q'))) =
      Fintype.card R.FinitePadicDifferentialData * (Fintype.card GeneratedFunctionAlgebra.w.D * Real.log GeneratedFunctionAlgebra.q) +
        GeneratedFunctionAlgebra.I * (Fintype.card GeneratedFunctionAlgebra.w.D * Real.log R.q') := by
    rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow, Fintype.card_fin]
    try ring
  have h_le_2745 : isi_100 (R.joint_observable_filtration X SiegelGeometryCoreHypotheses) ^ 2 ≤ GeneratedFunctionAlgebra.I * (GeneratedFunctionAlgebra.x ^ 2 * S) := by
    unfold AuxiliaryParameterBounds.joint_observable_filtration
    rw [local_value_sq_eq hL2]
    refine le_trans (entropy_le_of_observable hUp.1 h_loc_24996) ?_
    rw [entropy_uniform hUp, hcard, h_loc_20489]
    have e1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_loc_3603 has_matrix_derivative_at_ratio) hP0
    have e2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h_le_4629.trans h_loc_3603) has_matrix_derivative_at_ratio) hI0
    linarith only [e1, e2, h_loc_15676]
  have dimension_eq_1 : isi_100 (R.joint_observable_filtration X SiegelGeometryCoreHypotheses) ≤ Real.sqrt GeneratedFunctionAlgebra.I * (GeneratedFunctionAlgebra.x * Real.sqrt S) := by
    rw [← Real.sqrt_sq (matrix_norm_nonneg (R.joint_observable_filtration X SiegelGeometryCoreHypotheses))]
    exact GaloisLogMeasure.sqrt_le_mul_sqrt hI0 hx0.le h_le_2745
  have hwt : ∀ p : PadicComplexValuation L, 0 ≤ GeneratedFunctionAlgebra.w.log_place_weight p := fun p => by
    simp only [Ext.log_place_weight]
    exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have hle_118 : ∀ p ∈ R.lie_102, (p.1.1.P : ℕ) ≤ R.q₀ ^ 2 := by
    intro p hp
    have hK : K₀ < (p.1.1.P : ℕ) := (Finset.mem_filter.1 hp).2
    rcases (R.mem_supp p.1).1 p.2 with h | h
    · exact h.2
    · have := R.q_le_initial_bound; omega
  have hmn : GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible ≤ R.sc'.n := by rw [R.n'_eq]; unfold ArithmeticEstimateData.minpoly_eq_of_monic_irreducible; exact Nat.ceil_mono h_le_238
  obtain ⟨ReductionCompatible, h_loc_13445⟩ : ∃ ReductionCompatible : ℝ, ReductionCompatible = Real.sqrt (d * GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible * Real.log R.Z + 1) := ⟨_, rfl⟩
  have h_loc_2407 : 0 ≤ d * GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible * Real.log R.Z + 1 := by
    exact add_nonneg (mul_nonneg (mul_nonneg has_matrix_derivative_at_ratio (Nat.cast_nonneg GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible)) h_le_6111) zero_le_one
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ p ∈ R.lie_102, isi_100 (R.local_differential_average p.1 p.2 (v p) X SiegelGeometryCoreHypotheses) ≤
      GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 * (Real.sqrt GeneratedFunctionAlgebra.I * (ReductionCompatible + GeneratedFunctionAlgebra.x * Real.sqrt S)) := by
    intro p hp
    have h_loc_11658 : (5 : ℝ) ≤ (p.1.1.P : ℕ) := by exact_mod_cast (R.pl p.1 p.2).five_le_of_matrix_bound
    have hP0 : (0 : ℝ) < (p.1.1.P : ℕ) := by linarith only [h_loc_11658]
    have h_loc_12586 : 0 < GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 := by
      unfold ArithmeticEstimateData.eventual_branched_fiber_bound; exact div_pos (mul_pos (by linarith only [h_loc_4148]) ha0) hP0
    have h_loc_852 := R.local_affine_relations p.1 p.2
    have hZT : R.Z ≤ R.sc'.T :=
      le_trans (le_self_pow₀ (by linarith only [h_le_5451] : (1 : ℝ) ≤ R.Z) (by omega : h_arg_5990 ≠ 0)) h_loc_852.2.1
    have h_loc_19268 : (R.L' p).g.β ≤ GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 := by
      show (R.pl p.1 p.2).g.β ≤ _
      rw [R.place_beta_eq, R.β_eq]
      unfold ArithmeticEstimateData.eventual_branched_fiber_bound ArithmeticEstimateData.a₀
      have h_loc_3991 : ((p.1.1.P : ℕ) : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := by
        have : ((p.1.1.P : ℕ) : ℝ) ≤ (R.q₀ : ℝ) ^ 2 := by exact_mod_cast hle_118 p hp
        exact le_trans this (pow_le_pow_right₀ h_loc_14010 (by norm_num))
      have hhx : 0 < GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x := mul_pos hh hx0
      calc GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x / (R.q₀ : ℝ) ^ 3 ≤ GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x / ((p.1.1.P : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left hhx.le hP0 h_loc_3991
        _ ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible * (GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x) / ((p.1.1.P : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right (le_mul_of_one_le_left hhx.le h_loc_4148) hP0.le
    have global_bound_of_local_estimates : ∀ b, SublatticeShiftAndTailConditions GeneratedFunctionAlgebra.w R.sc' R.nat_matrix_to_real R.B' GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible ((R.L' p).frame_vanishing_and_independence (v p b)) := fun b => by
      obtain ⟨-, -, -, hon, -⟩ := wed_100 p b
      exact ⟨h_le_2206, hmn, (R.L' p).g, (R.L' p).log_terms_le_fractional_powers, (R.L' p).scaled_weight_le_bound, hon⟩
    have hb : ∀ b, isi_100 ((R.L' p).A • R.ℛ.pow_100 ((R.L' p).frame_vanishing_and_independence (v p b)) R.q' (SiegelGeometryCoreHypotheses b)) ^ 2 ≤
        GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 ^ 2 * (d * GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible * Real.log R.Z + 1) := by
      intro b
      obtain ⟨-, -, hAv, hon, -⟩ := wed_100 p b
      have := GaloisLogMeasure.frame_evaluation_bound (R.L' p) R.four_le_parameter hZT h_loc_12586 hon h_le_2206 hmn hAv h_loc_19268 h_arg_13441 (h_loc_252 b)
      rw [hd]; exact this
    have hy : ∀ b, mem_polar_cone_1 ((R.L' p).A • R.ℛ.pow_100 ((R.L' p).frame_vanishing_and_independence (v p b)) R.q' (SiegelGeometryCoreHypotheses b)) := fun b =>
      (R.ℛ.preserved_under_nonneg_shift (SiegelGeometryCoreHypotheses b) (global_bound_of_local_estimates b) h_arg_13441 (h_loc_252 b)).smul _
    have hf : ∀ b, bou_100 (SiegelGeometryCoreHypotheses b) ((R.L' p).A • R.ℛ.pow_100 ((R.L' p).frame_vanishing_and_independence (v p b)) R.q' (SiegelGeometryCoreHypotheses b)) := fun b =>
      GaloisLogMeasure.bounded_and_zero_smul GeneratedFunctionAlgebra.w (R.ℛ.fix (SiegelGeometryCoreHypotheses b) (global_bound_of_local_estimates b) h_arg_13441 (h_loc_252 b)) _
    have height_bound_scaled_monomial := GaloisLogMeasure.uniform_polar_family_estimate GeneratedFunctionAlgebra.w (X := SiegelGeometryCoreHypotheses) h_mem_1589
      (fun b => (R.L' p).A • R.ℛ.pow_100 ((R.L' p).frame_vanishing_and_independence (v p b)) R.q' (SiegelGeometryCoreHypotheses b)) hy hf
    have h_loc_6896 : isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ fun b => (R.L' p).A • R.ℛ.pow_100 ((R.L' p).frame_vanishing_and_independence (v p b)) R.q' (SiegelGeometryCoreHypotheses b)) ≤
        GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 * (Real.sqrt GeneratedFunctionAlgebra.I * ReductionCompatible) := by
      apply GaloisLogMeasure.le_of_sq_le_sq_of_nonneg
        (mul_nonneg h_loc_12586.le (mul_nonneg (Real.sqrt_nonneg _) (by rw [h_loc_13445]; exact Real.sqrt_nonneg _)))
      rw [height_bound_scaled_monomial]
      calc ∑ b, isi_100 ((R.L' p).A • R.ℛ.pow_100 ((R.L' p).frame_vanishing_and_independence (v p b)) R.q' (SiegelGeometryCoreHypotheses b)) ^ 2
          ≤ ∑ _b : Fin GeneratedFunctionAlgebra.I, GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 ^ 2 * (d * GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible * Real.log R.Z + 1) :=
            Finset.sum_le_sum fun b _ => hb b
        _ = (GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 * (Real.sqrt GeneratedFunctionAlgebra.I * ReductionCompatible)) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, mul_pow,
              Real.sq_sqrt hI0, h_loc_13445, Real.sq_sqrt h_loc_2407]
            ring
    calc isi_100 (R.local_differential_average p.1 p.2 (v p) X SiegelGeometryCoreHypotheses)
        ≤ isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ fun b => (R.L' p).A • R.ℛ.pow_100 ((R.L' p).frame_vanishing_and_independence (v p b)) R.q' (SiegelGeometryCoreHypotheses b)) +
            isi_100 ((GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1).toNNReal • R.differential_coordinate_value X SiegelGeometryCoreHypotheses) := GaloisLogMeasure.uniformization_weighted_bound _ _
      _ ≤ GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 * (Real.sqrt GeneratedFunctionAlgebra.I * ReductionCompatible) + GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 * (Real.sqrt GeneratedFunctionAlgebra.I * (GeneratedFunctionAlgebra.x * Real.sqrt S)) := by
            rw [gauss_valuation_smul, Real.coe_toNNReal _ h_loc_12586.le]
            exact add_le_add h_loc_6896 (mul_le_mul_of_nonneg_left h_ne_zero_1014 h_loc_12586.le)
      _ = GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 * (Real.sqrt GeneratedFunctionAlgebra.I * (ReductionCompatible + GeneratedFunctionAlgebra.x * Real.sqrt S)) := by ring
  have h_loc_8016 : ∑ p ∈ R.lie_102, GeneratedFunctionAlgebra.w.log_place_weight p.1 / ((p.1.1.P : ℕ) : ℝ) ≤
      2 * Real.log R.q₀ * (1 + 2 * Real.log R.q₀) := by
    have h := GaloisLogMeasure.sum_log_place_weight_div_prime_le GeneratedFunctionAlgebra.w (R.q₀ ^ 2) (R.lie_102.map (Function.Embedding.subtype _))
      (by
        intro p hp
        obtain ⟨p', hp', rfl⟩ := Finset.mem_map.1 hp
        exact hle_118 p' hp')
    rw [Finset.sum_map] at h
    have hl : Real.log (((R.q₀ ^ 2 : ℕ) : ℕ) : ℝ) = 2 * Real.log R.q₀ := by
      push_cast; rw [Real.log_pow]; norm_num
    rw [hl] at h
    exact h
  have h_loc_20749 : ∑ p ∈ R.selected_support, GeneratedFunctionAlgebra.w.log_place_weight p.1 ≤ Real.log (Q : ℝ) := by
    have h := GaloisLogMeasure.sum_log_place_weight_le_log GeneratedFunctionAlgebra.w Q (R.selected_support.map (Function.Embedding.subtype _))
      (by
        intro p hp
        obtain ⟨p', hp', rfl⟩ := Finset.mem_map.1 hp
        exact (Finset.mem_filter.1 hp').2)
    rw [Finset.sum_map] at h
    exact h
  have hK0 : 0 ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible * GeneratedFunctionAlgebra.a₀ * (Real.sqrt GeneratedFunctionAlgebra.I * (ReductionCompatible + GeneratedFunctionAlgebra.x * Real.sqrt S)) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ha0.le) (mul_nonneg (Real.sqrt_nonneg _)
      (add_nonneg (by rw [h_loc_13445]; exact Real.sqrt_nonneg _) (mul_nonneg hx0.le (Real.sqrt_nonneg _))))
  have h_loc_20465 : ∑ p ∈ R.lie_102, GeneratedFunctionAlgebra.w.log_place_weight p.1 * isi_100 (R.local_differential_average p.1 p.2 (v p) X SiegelGeometryCoreHypotheses) ≤
      2 * Real.log R.q₀ * (1 + 2 * Real.log R.q₀) *
        (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible * GeneratedFunctionAlgebra.a₀ * (Real.sqrt GeneratedFunctionAlgebra.I * (ReductionCompatible + GeneratedFunctionAlgebra.x * Real.sqrt S))) :=
    calc ∑ p ∈ R.lie_102, GeneratedFunctionAlgebra.w.log_place_weight p.1 * isi_100 (R.local_differential_average p.1 p.2 (v p) X SiegelGeometryCoreHypotheses)
        ≤ ∑ p ∈ R.lie_102, GeneratedFunctionAlgebra.w.log_place_weight p.1 / ((p.1.1.P : ℕ) : ℝ) *
            (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible * GeneratedFunctionAlgebra.a₀ * (Real.sqrt GeneratedFunctionAlgebra.I * (ReductionCompatible + GeneratedFunctionAlgebra.x * Real.sqrt S))) :=
          Finset.sum_le_sum fun p hp => by
            have h1 := mul_le_mul_of_nonneg_left (exists_ad_nilpotent_eigenvector_of_row_pairings p hp) (hwt p.1)
            unfold ArithmeticEstimateData.eventual_branched_fiber_bound at h1
            calc _ ≤ _ := h1
              _ = _ := by ring
      _ = (∑ p ∈ R.lie_102, GeneratedFunctionAlgebra.w.log_place_weight p.1 / ((p.1.1.P : ℕ) : ℝ)) *
            (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible * GeneratedFunctionAlgebra.a₀ * (Real.sqrt GeneratedFunctionAlgebra.I * (ReductionCompatible + GeneratedFunctionAlgebra.x * Real.sqrt S))) := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right h_loc_8016 hK0
  have h_loc_8926 : 0 ≤ GeneratedFunctionAlgebra.etale_solution_of_mem_span_pow_mul := by unfold ArithmeticEstimateData.etale_solution_of_mem_span_pow_mul; exact mul_nonneg (by positivity) ha0.le
  have hQ : ∑ p ∈ R.selected_support, GeneratedFunctionAlgebra.w.log_place_weight p.1 * isi_100 (R.generated_coordinate_element X SiegelGeometryCoreHypotheses) ≤
      Real.log (Q : ℝ) * (GeneratedFunctionAlgebra.etale_solution_of_mem_span_pow_mul * (Real.sqrt GeneratedFunctionAlgebra.I * (GeneratedFunctionAlgebra.x * Real.sqrt S))) := by
    rw [← Finset.sum_mul]
    have hu : isi_100 (R.generated_coordinate_element X SiegelGeometryCoreHypotheses) ≤ GeneratedFunctionAlgebra.etale_solution_of_mem_span_pow_mul * (Real.sqrt GeneratedFunctionAlgebra.I * (GeneratedFunctionAlgebra.x * Real.sqrt S)) := by
      unfold AuxiliaryParameterBounds.generated_coordinate_element
      rw [gauss_valuation_smul, Real.coe_toNNReal _ h_loc_8926]
      exact mul_le_mul_of_nonneg_left dimension_eq_1 h_loc_8926
    exact mul_le_mul h_loc_20749 hu (matrix_norm_nonneg _) h_le_8436
  have hI' : 0 ≤ GeneratedFunctionAlgebra.a₀ * Real.sqrt GeneratedFunctionAlgebra.I := mul_nonneg ha0.le (Real.sqrt_nonneg _)
  calc ∑ p ∈ R.lie_102, GeneratedFunctionAlgebra.w.log_place_weight p.1 * isi_100 (R.local_differential_average p.1 p.2 (v p) X SiegelGeometryCoreHypotheses) +
        ∑ p ∈ R.selected_support, GeneratedFunctionAlgebra.w.log_place_weight p.1 * isi_100 (R.generated_coordinate_element X SiegelGeometryCoreHypotheses)
      ≤ 2 * Real.log R.q₀ * (1 + 2 * Real.log R.q₀) *
          (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible * GeneratedFunctionAlgebra.a₀ * (Real.sqrt GeneratedFunctionAlgebra.I * (ReductionCompatible + GeneratedFunctionAlgebra.x * Real.sqrt S))) +
        Real.log (Q : ℝ) * (GeneratedFunctionAlgebra.etale_solution_of_mem_span_pow_mul * (Real.sqrt GeneratedFunctionAlgebra.I * (GeneratedFunctionAlgebra.x * Real.sqrt S))) := add_le_add h_loc_20465 hQ
    _ = GeneratedFunctionAlgebra.a₀ * Real.sqrt GeneratedFunctionAlgebra.I *
          ((GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : ℝ) * (2 * Real.log R.q₀ * (1 + 2 * Real.log R.q₀)) *
              (Real.sqrt (d * GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible * Real.log R.Z + 1) +
                GeneratedFunctionAlgebra.x * Real.sqrt (2 * d * (GeneratedFunctionAlgebra.x + 3 * Real.log R.q₀ + 1))) +
            Real.log (Q : ℝ) * (2 * GeneratedFunctionAlgebra.x ^ 2) * (GeneratedFunctionAlgebra.x * Real.sqrt (2 * d * (GeneratedFunctionAlgebra.x + 3 * Real.log R.q₀ + 1)))) := by
        rw [← hS, ← h_loc_13445]; unfold ArithmeticEstimateData.etale_solution_of_mem_span_pow_mul; ring
    _ ≤ GeneratedFunctionAlgebra.a₀ * Real.sqrt GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.x ^ 5 := mul_le_mul_of_nonneg_left h_loc_19016 hI'
    _ = GeneratedFunctionAlgebra.a₀ * GeneratedFunctionAlgebra.x ^ 5 * Real.sqrt GeneratedFunctionAlgebra.I := by ring

end ExtendedRiemannHypothesis_1
