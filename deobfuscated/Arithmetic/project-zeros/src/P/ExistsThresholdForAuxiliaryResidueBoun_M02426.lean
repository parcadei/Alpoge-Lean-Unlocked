module

public import P.MinpolyEqOfMonicIrreducible_M26907
public import P.ExistsAuxiliaryParameterThreshold_M71220
public import P.ExistsEventualAlgebraThreshold_M90750
public import P.ExistsThresholdBound_M60244
public import P.AbsSubLeMulDist_M30507

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.GaloisPrimeAnalysis

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_threshold_for_auxiliary_residue_bound (hH : com_125.Field.Quantitative_1.galois_field_measure_condition L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_arg_5990 : ℕ, c₀ ≤ h_arg_5990 → ∀ (eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1), x₀ ≤ GeneratedFunctionAlgebra.x →
    ∀ p ∈ R.selected_support, ∀ (X : R.FinitePadicDifferentialData → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q) (SiegelGeometryCoreHypotheses : Fin GeneratedFunctionAlgebra.I → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D R.q'), R.padic_coordinate_compatibility X SiegelGeometryCoreHypotheses →
      haveI := GeneratedFunctionAlgebra.modulus_ne_zero
      ∑ k, (R.equivariant_residue_model p.1).b (R.ℛ.pow_100 ((R.L' p).exists_multiple_of_eigenvalue_mem ((R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S k))) GeneratedFunctionAlgebra.q (X k))
          ((R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.generated_coordinate_element X SiegelGeometryCoreHypotheses)) - GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.a₀ * GeneratedFunctionAlgebra.x ^ (-8 : ℝ) / 2 ≤
        (R.equivariant_residue_model p.1).b (R.padic_family_element X) ((R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.generated_coordinate_element X SiegelGeometryCoreHypotheses)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, h₁⟩ := GaloisCorrespondence.exists_auxiliary_parameter_threshold hH β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := GaloisCorrespondence.exists_eventual_algebra_threshold (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₃, h₃⟩ := ExtendedRiemannHypothesis_1.GaloisGrowth.exists_threshold_bound (L := L) β₀ A a K₀ Q cH
  refine ⟨max c₁ (max c₂ c₃), fun h_arg_5990 hc eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := h₁ h_arg_5990 (le_trans (le_max_left _ _) hc) eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  obtain ⟨x₂, hx₂⟩ := h₂ h_arg_5990 (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc) eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  obtain ⟨x₃, hx₃⟩ := h₃ h_arg_5990 (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc) eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  refine ⟨max 16 (max x₁ (max x₂ x₃)), fun GeneratedFunctionAlgebra R hx p hp X SiegelGeometryCoreHypotheses blo_104 => ?_⟩
  have h_loc_22074 : (16 : ℝ) ≤ GeneratedFunctionAlgebra.x := le_trans (le_max_left _ _) hx
  have hxm : max x₁ (max x₂ x₃) ≤ GeneratedFunctionAlgebra.x := le_trans (le_max_right _ _) hx
  have hS := hx₁ GeneratedFunctionAlgebra R (le_trans (le_max_left _ _) hxm) p hp X SiegelGeometryCoreHypotheses blo_104
  obtain ⟨hvol, hN⟩ := hx₂ GeneratedFunctionAlgebra R (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxm) p hp X SiegelGeometryCoreHypotheses blo_104
  have hD := hx₃ GeneratedFunctionAlgebra R (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hxm) p X SiegelGeometryCoreHypotheses blo_104
  haveI := GeneratedFunctionAlgebra.modulus_ne_zero
  have hlip := ExtendedRiemannHypothesis_1.GaloisCorrespondence_2.abs_sub_le_mul_dist (R.equivariant_residue_model p.1)
    (prime_power_fiber_scaling_finset_sum Finset.univ fun k => R.ℛ.pow_100 ((R.L' p).exists_multiple_of_eigenvalue_mem ((R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S k))) GeneratedFunctionAlgebra.q (X k)) (R.padic_family_element X) hvol
  rw [dist_comm] at hlip
  generalize h_le_2598 : dist (R.padic_family_element X)
    (prime_power_fiber_scaling_finset_sum Finset.univ fun k => R.ℛ.pow_100 ((R.L' p).exists_multiple_of_eigenvalue_mem ((R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S k))) GeneratedFunctionAlgebra.q (X k)) = D at hD hlip
  generalize h_loc_1758 : dist ((R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.generated_coordinate_element X SiegelGeometryCoreHypotheses)) ProjectiveKobayashiChain.o = N at hN hlip
  have hD0 : 0 ≤ D := h_le_2598 ▸ dist_nonneg
  have lie_103 : 0 ≤ N := h_loc_1758 ▸ dist_nonneg
  have hxp : 0 < GeneratedFunctionAlgebra.x := by linarith
  have hI1 : (1 : ℝ) ≤ GeneratedFunctionAlgebra.I := by exact_mod_cast R.I_pos
  have h_mem_2399 : 0 < Real.sqrt GeneratedFunctionAlgebra.I := Real.sqrt_pos.2 (by linarith)
  have ha₀ : 0 ≤ GeneratedFunctionAlgebra.a₀ := by
    by_contra h
    push_neg at h
    have : GeneratedFunctionAlgebra.a₀ * Real.sqrt GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.x ^ 4 < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h h_mem_2399) (pow_pos hxp 4)
    linarith
  have h_loc_10557 : GeneratedFunctionAlgebra.x ^ (-25 : ℝ) = (GeneratedFunctionAlgebra.x ^ 25)⁻¹ := by
    rw [Real.rpow_neg hxp.le, show (25 : ℝ) = ((25 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have differential_control_of_integrality : GeneratedFunctionAlgebra.x ^ (-8 : ℝ) = (GeneratedFunctionAlgebra.x ^ 8)⁻¹ := by
    rw [Real.rpow_neg hxp.le, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h_loc_10557] at hD
  rw [differential_control_of_integrality] at hS ⊢
  have h_lt_651 : 0 < GeneratedFunctionAlgebra.x ^ 25 := pow_pos hxp 25
  have h_le_3716 : 0 < GeneratedFunctionAlgebra.x ^ 8 := pow_pos hxp 8
  have analytic_norm_bound_eq : D ^ 2 * GeneratedFunctionAlgebra.x ^ 25 ≤ GeneratedFunctionAlgebra.I := by
    have := mul_le_mul_of_nonneg_right hD h_lt_651.le
    rwa [mul_assoc, inv_mul_cancel₀ h_lt_651.ne', mul_one] at this
  have hN2 : N ^ 2 ≤ GeneratedFunctionAlgebra.a₀ ^ 2 * GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.x ^ 8 := by
    have h1 := pow_le_pow_left₀ lie_103 hN 2
    have h2 : (GeneratedFunctionAlgebra.a₀ * Real.sqrt GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.x ^ 4) ^ 2 = GeneratedFunctionAlgebra.a₀ ^ 2 * GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.x ^ 8 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), ← pow_mul]
    linarith
  have h3 : D ^ 2 * N ^ 2 * GeneratedFunctionAlgebra.x ^ 17 ≤ (GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.a₀) ^ 2 := by
    have h4 : D ^ 2 * N ^ 2 * GeneratedFunctionAlgebra.x ^ 25 ≤ GeneratedFunctionAlgebra.I * (GeneratedFunctionAlgebra.a₀ ^ 2 * GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.x ^ 8) := by
      calc D ^ 2 * N ^ 2 * GeneratedFunctionAlgebra.x ^ 25 = (D ^ 2 * GeneratedFunctionAlgebra.x ^ 25) * N ^ 2 := by ring
        _ ≤ GeneratedFunctionAlgebra.I * N ^ 2 := mul_le_mul_of_nonneg_right analytic_norm_bound_eq (sq_nonneg _)
        _ ≤ GeneratedFunctionAlgebra.I * (GeneratedFunctionAlgebra.a₀ ^ 2 * GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.x ^ 8) := mul_le_mul_of_nonneg_left hN2 (by linarith)
    have h5 : (D ^ 2 * N ^ 2 * GeneratedFunctionAlgebra.x ^ 17) * GeneratedFunctionAlgebra.x ^ 8 ≤ (GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.a₀) ^ 2 * GeneratedFunctionAlgebra.x ^ 8 := by
      calc (D ^ 2 * N ^ 2 * GeneratedFunctionAlgebra.x ^ 17) * GeneratedFunctionAlgebra.x ^ 8 = D ^ 2 * N ^ 2 * GeneratedFunctionAlgebra.x ^ 25 := by ring
        _ ≤ GeneratedFunctionAlgebra.I * (GeneratedFunctionAlgebra.a₀ ^ 2 * GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.x ^ 8) := h4
        _ = (GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.a₀) ^ 2 * GeneratedFunctionAlgebra.x ^ 8 := by ring
    exact le_of_mul_le_mul_right h5 h_le_3716
  have abv_100 : (D * N * (4 * GeneratedFunctionAlgebra.x ^ 8)) ^ 2 ≤ (GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.a₀) ^ 2 := by
    have h7 : (D * N * (4 * GeneratedFunctionAlgebra.x ^ 8)) ^ 2 = 16 * (D ^ 2 * N ^ 2 * GeneratedFunctionAlgebra.x ^ 16) := by ring
    have h_loc_9582 : 16 * (D ^ 2 * N ^ 2 * GeneratedFunctionAlgebra.x ^ 16) ≤ D ^ 2 * N ^ 2 * GeneratedFunctionAlgebra.x ^ 17 := by
      have h_loc_102 : 0 ≤ D ^ 2 * N ^ 2 * GeneratedFunctionAlgebra.x ^ 16 := by positivity
      calc 16 * (D ^ 2 * N ^ 2 * GeneratedFunctionAlgebra.x ^ 16) ≤ GeneratedFunctionAlgebra.x * (D ^ 2 * N ^ 2 * GeneratedFunctionAlgebra.x ^ 16) :=
            mul_le_mul_of_nonneg_right h_loc_22074 h_loc_102
        _ = D ^ 2 * N ^ 2 * GeneratedFunctionAlgebra.x ^ 17 := by ring
    linarith
  have hlo_156 : D * N * (4 * GeneratedFunctionAlgebra.x ^ 8) ≤ GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.a₀ :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 abv_100
  have h_loc_5274 : D * N ≤ GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.a₀ * (GeneratedFunctionAlgebra.x ^ 8)⁻¹ / 4 := by
    have e : GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.a₀ * (GeneratedFunctionAlgebra.x ^ 8)⁻¹ / 4 = (GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.a₀) / (4 * GeneratedFunctionAlgebra.x ^ 8) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      ring
    rw [e, le_div_iff₀ (by positivity)]
    linarith
  have h12 := le_abs_self ((R.equivariant_residue_model p.1).b
    (prime_power_fiber_scaling_finset_sum Finset.univ fun k => R.ℛ.pow_100 ((R.L' p).exists_multiple_of_eigenvalue_mem ((R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S k))) GeneratedFunctionAlgebra.q (X k))
    ((R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.generated_coordinate_element X SiegelGeometryCoreHypotheses)) - (R.equivariant_residue_model p.1).b (R.padic_family_element X) ((R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.generated_coordinate_element X SiegelGeometryCoreHypotheses)))
  have hmul : D * N = N * D := mul_comm _ _
  linarith

end ExtendedRiemannHypothesis_1.GaloisPrimeAnalysis

end
