module

public import P.GrowthLeOfPowerBound_M68632
public import P.BoundedAndZeroSmul_M52753

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.AuxiliaryParameterBounds

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B} {K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1 : ℕ}
  (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1)

theorem one_le_scale_5 : (1 : ℝ) ≤ R.sc'.T := by
  rw [R.scale_eq_pow]
  exact one_le_pow₀ (le_trans (by norm_num) R.number_field_measure_eq)

theorem power_basis_bound_sq_le {m q : ℕ} [NeZero q] {a : galois_weight_type L} (ha : SublatticeShiftAndTailConditions GeneratedFunctionAlgebra.w R.sc' R.nat_matrix_to_real R.B' m a)
    (hq : SmallRangeSequence GeneratedFunctionAlgebra.w R.sc' m q) {X : characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D q} (hX : siegel_uniformization_1 X) :
    isi_100 (R.ℛ.pow_100 a q X) ^ 2 ≤ Fintype.card (L ≃ₐ[ℚ] L) * m * Real.log R.sc'.T + 1 := by
  have hc := R.four_le_parameter
  have h1 := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.siegel_coordinate_bound R.ℛ (by omega) (by omega) ha ha hq hX
  rw [pairing_self_eq_norm_sq] at h1
  have h_loc_21736 := (abs_le.mp h1).2
  obtain ⟨_, _, g, h_loc_2028, _, hon⟩ := ha
  have pol_110 := R.one_le_scale_5
  have h_mem_894 : (0 : ℝ) < R.sc'.T := by linarith
  have h_loc_12435 : (g.K : ℝ) * g.η ≤ Real.log R.sc'.T :=
    (Real.le_log_iff_exp_le h_mem_894).2 h_loc_2028.1.2.2.1
  have h_loc_3952 : galois_weight_pairing_2 m a a ≤ Fintype.card (L ≃ₐ[ℚ] L) * m * Real.log R.sc'.T := by
    unfold galois_weight_pairing_2
    calc ∑ τ, profile_comparison m (a τ) (a τ) ≤ ∑ h_arg_5252 : L ≃ₐ[ℚ] L, (m : ℝ) * Real.log R.sc'.T := by
          refine Finset.sum_le_sum fun τ _ => ?_
          refine le_trans (profile_comparison_self_le_2 (hon τ).2.1 (hon τ).2.2 (hon τ).1.1) ?_
          exact mul_le_mul_of_nonneg_left h_loc_12435 (Nat.cast_nonneg _)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hlo_101 : R.sc'.e * R.sc'.T ^ 2 ≤ 1 := by
    rw [R.e'_eq]
    have integral_base_eq : R.sc'.T ^ 2 ≤ R.sc'.T ^ R.nat_matrix_to_real := pow_le_pow_right₀ pol_110 (by omega)
    have hme_102 : (0 : ℝ) < R.sc'.T ^ R.nat_matrix_to_real := by positivity
    rw [inv_mul_le_iff₀ hme_102, mul_one]
    exact integral_base_eq
  linarith

theorem padic_differential_family_estimate {X : R.FinitePadicDifferentialData → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q} {SiegelGeometryCoreHypotheses : Fin GeneratedFunctionAlgebra.I → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D R.q'}
    (h : R.padic_coordinate_compatibility X SiegelGeometryCoreHypotheses) (hT : ∀ k, SublatticeShiftAndTailConditions GeneratedFunctionAlgebra.w R.sc' R.nat_matrix_to_real R.B' GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible (galois_weight_of_family GeneratedFunctionAlgebra.a₀ (R.S k)))
    (hA : SmallRangeSequence GeneratedFunctionAlgebra.w R.sc' GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible GeneratedFunctionAlgebra.q) :
    isi_100 (R.padic_family_element X) ^ 2 ≤
      Fintype.card R.FinitePadicDifferentialData * (Fintype.card (L ≃ₐ[ℚ] L) * GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible * Real.log R.sc'.T + 1) := by
  have := GeneratedFunctionAlgebra.modulus_ne_zero
  have h1 : siegel_uniformization_1 (exi_114 (fun o k => X k o) (fun o b => SiegelGeometryCoreHypotheses b o)) := h
  have h_loc_10274 : siegel_uniformization_1 (fun o k => X k o) := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h1
  have hs := ExtendedRiemannHypothesis_1.GaloisLogMeasure.uniform_polar_family_estimate GeneratedFunctionAlgebra.w h_loc_10274 (fun k => R.ℛ.pow_100 (galois_weight_of_family GeneratedFunctionAlgebra.a₀ (R.S k)) GeneratedFunctionAlgebra.q (X k))
    (fun k => R.ℛ.preserved_under_nonneg_shift (X k) (hT k) hA (R.uniformization_of_compatibility h k)) (fun k => R.ℛ.fix (X k) (hT k) hA (R.uniformization_of_compatibility h k))
  rw [show R.padic_family_element X = prime_power_fiber_scaling_finset_sum Finset.univ (fun k => R.ℛ.pow_100 (galois_weight_of_family GeneratedFunctionAlgebra.a₀ (R.S k)) GeneratedFunctionAlgebra.q (X k)) from rfl, hs]
  calc ∑ k, isi_100 (R.ℛ.pow_100 (galois_weight_of_family GeneratedFunctionAlgebra.a₀ (R.S k)) GeneratedFunctionAlgebra.q (X k)) ^ 2
      ≤ ∑ _k : R.FinitePadicDifferentialData, ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible * Real.log R.sc'.T + 1) :=
        Finset.sum_le_sum fun k _ => R.power_basis_bound_sq_le (hT k) hA (R.uniformization_of_compatibility h k)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem differential_bound_sq_le_card_mul {X : R.FinitePadicDifferentialData → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q} {SiegelGeometryCoreHypotheses : Fin GeneratedFunctionAlgebra.I → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D R.q'}
    (h : R.padic_coordinate_compatibility X SiegelGeometryCoreHypotheses) :
    isi_100 (R.differential_coordinate_value X SiegelGeometryCoreHypotheses) ^ 2 ≤ Fintype.card R.FinitePadicDifferentialData * Fintype.card GeneratedFunctionAlgebra.w.D * Real.log GeneratedFunctionAlgebra.q := by
  have := GeneratedFunctionAlgebra.modulus_ne_zero
  have hL := R.padic_differential_locality h
  rw [show R.differential_coordinate_value X SiegelGeometryCoreHypotheses = witt_lift_matrix_condition GeneratedFunctionAlgebra.w.W _ from rfl, local_value_sq_eq hL]
  refine le_trans (com_125.entropy_le_log_card_of_loc hL) (le_of_eq ?_)
  simp only [Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ]
  push_cast
  rw [Real.log_pow, Real.log_pow]
  ring

end ExtendedRiemannHypothesis_1.AuxiliaryParameterBounds
