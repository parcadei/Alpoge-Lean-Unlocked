module

public import P.SubmoduleMapSmul_M52716
public import P.CoordinateDerivativeZero_M60454

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.valuation_matrix_subring

open Ari_102 com_125 com_125.Field MetricCone
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

namespace LocalIntegration

theorem weight_parity {y : h.W.M.F} (hy : h.type_a_weight_parity_condition y) (A : ℝ≥0) : h.type_a_weight_parity_condition (y.prime_weight_bound_of_uniform_estimate A) := by
  refine ⟨((hy.1.insert ⊥).insert ⊤).subset ?_, fun a => ?_⟩
  · rintro _ ⟨a, rfl⟩
    rw [Mri_100.truncated_filtration_step]
    split_ifs
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨a, rfl⟩)
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  · rw [Mri_100.truncated_filtration_step]
    split_ifs
    · exact int_102.GeneratedSublattice.top _
    · exact hy.2 a
    · exact int_102.GeneratedSublattice.bot _

theorem exists_gluing_root : h.type_a_weight_parity_condition (0 : h.W.M.F) := by
  refine ⟨((Set.finite_singleton ⊥).insert ⊤).subset ?_, fun a => ?_⟩
  · rintro _ ⟨a, rfl⟩
    rw [Mri_100.zero_step]
    split_ifs
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ rfl
  · rw [Mri_100.zero_step]
    split_ifs
    · exact int_102.GeneratedSublattice.top _
    · exact int_102.GeneratedSublattice.bot _

theorem generated_sublattice_of_geometry {k : ℕ} (z : Fin k → h.W.M.F) (hf : ∀ v, h.type_a_weight_parity_condition (z v)) (b : ℕ) : h.W.GeneratedSublattice (siegel_geometry_of_analytic_data h z b) :=
  GaloisInvariants_1.saturated_weighted_sublattice h.toExt _ fun p => (hf p.1).2 _

theorem paired_integrals_nonneg : 0 ≤ h.W.M.paired_integrals_eq_diagonal := by
  have h1 : Fin_101.eta_100 (⊥ : h.W.M.Sub Unit) ≤ Fin_101.eta_100 (⊤ : h.W.M.Sub Unit) := Fin_101.subspace_measure_strict_mono.monotone bot_le
  rw [Fin_101.bottom_weight_eq_zero] at h1
  exact h1

theorem intersection_ratio_le_card_mul {ι : Type} [Fintype ι] (S T : h.W.M.Sub ι) :
    Fin_101.eta_100 S - Fin_101.eta_100 (S ⊓ T) ≤ Fintype.card ι * h.W.M.paired_integrals_eq_diagonal := by
  have h0 : Fin_101.eta_100 (⊥ : h.W.M.Sub ι) ≤ Fin_101.eta_100 (S ⊓ T) := Fin_101.subspace_measure_strict_mono.monotone bot_le
  have h1 : Fin_101.eta_100 S ≤ Fin_101.eta_100 (⊤ : h.W.M.Sub ι) := Fin_101.subspace_measure_strict_mono.monotone le_top
  rw [Fin_101.bottom_weight_eq_zero] at h0
  rw [Fin_101.rank_top_eq_card] at h1
  linarith

end LocalIntegration

open LocalIntegration in
theorem coordinate_derivative_lower_bound_1 (k H : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : h.IntegralUnimodularLifts k), E.H ≤ H → E.uniform_polynomial_criterion (0, 1) →
    ∀ z : Fin k → h.W.M.F, (∀ v, h.type_a_weight_parity_condition (z v)) → -C ≤ det_linear_evaluations_eq_det_mul_det h E (transform_model_tuple h z 1) 1 := by
  obtain ⟨C₁, hC₁, exists_square_parameter_configuration⟩ := coordinate_derivative_lower_bound h k H
  set K : ℝ := (Fintype.card (Fin k × Fin (2 * 1)) : ℝ) * h.W.M.paired_integrals_eq_diagonal with hK
  have hK0 : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) (paired_integrals_nonneg h)
  have exc_100 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨C₁ * (2 * K) + C₁ * Real.log 2, add_nonneg (mul_nonneg hC₁ (by linarith)) (mul_nonneg hC₁ exc_100), ?_⟩
  intro E hE h₀ z hz
  have bounded_integral_weighted_coeff : ∀ v, h.type_a_weight_parity_condition (transform_model_tuple h z 1 v) := fun v => weight_parity h (hz v) _
  have h3 := exists_square_parameter_configuration E hE h₀ 1 le_rfl (transform_model_tuple h z 1) (fun _ => (0 : h.W.M.F)) (generated_sublattice_of_geometry h _ bounded_integral_weighted_coeff 1)
    (generated_sublattice_of_geometry h _ (fun _ => exists_gluing_root h) 1)
  rw [NumberFieldVolume_2.coordinate_derivative_zero_1 h E h₀] at h3
  have hA := intersection_ratio_le_card_mul h (siegel_geometry_of_analytic_data h (transform_model_tuple h z 1) 1) (siegel_geometry_of_analytic_data h (fun _ => (0 : h.W.M.F)) 1)
  have hB := intersection_ratio_le_card_mul h (siegel_geometry_of_analytic_data h (fun _ => (0 : h.W.M.F)) 1) (siegel_geometry_of_analytic_data h (transform_model_tuple h z 1) 1)
  rw [inf_comm] at hB
  simp only [Nat.cast_one, mul_one] at h3
  have hsum : C₁ * ((Fin_101.eta_100 (siegel_geometry_of_analytic_data h (transform_model_tuple h z 1) 1) - Fin_101.eta_100 (siegel_geometry_of_analytic_data h (transform_model_tuple h z 1) 1 ⊓ siegel_geometry_of_analytic_data h (fun _ => (0 : h.W.M.F)) 1)) +
      (Fin_101.eta_100 (siegel_geometry_of_analytic_data h (fun _ => (0 : h.W.M.F)) 1) -
        Fin_101.eta_100 (siegel_geometry_of_analytic_data h (transform_model_tuple h z 1) 1 ⊓ siegel_geometry_of_analytic_data h (fun _ => (0 : h.W.M.F)) 1))) ≤ C₁ * (2 * K) :=
    mul_le_mul_of_nonneg_left (by rw [hK]; linarith) hC₁
  linarith

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.valuation_matrix_subring
