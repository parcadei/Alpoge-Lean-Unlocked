module

public import P.ExistsThresholdForAuxiliaryResidueBoun_M02426
public import P.GenericPointDegreeComparison_M26218
public import P.AuxiliaryGaloisEstimate_M51907
public import P.MeasurableDistanceExtrapolation_M89995

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem AuxiliaryParameterBounds.galois_auxiliary_parameter_estimate (hH : com_125.Field.Quantitative_1.galois_field_measure_condition L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_arg_5990 : ℕ, c₀ ≤ h_arg_5990 → ∀ (eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1), x₀ ≤ GeneratedFunctionAlgebra.x →
    ∀ (X : R.FinitePadicDifferentialData → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q) (SiegelGeometryCoreHypotheses : Fin GeneratedFunctionAlgebra.I → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D R.q'), R.padic_coordinate_compatibility X SiegelGeometryCoreHypotheses →
      ∀ p ∈ R.selected_support,
        ∑ ν : Fin GeneratedFunctionAlgebra.N, (R.r' * GeneratedFunctionAlgebra.a₀ * interval_log_integral (Real.log GeneratedFunctionAlgebra.x) (R.S (.inl ν)) -
            GeneratedFunctionAlgebra.a₀ / 2 * ∑ τ, ∫ u in (0 : ℝ)..Real.log GeneratedFunctionAlgebra.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) -
            GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.a₀ * GeneratedFunctionAlgebra.x ^ (-8 : ℝ) ≤
          (R.equivariant_residue_model p.1).b (R.padic_family_element X) ((R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.generated_coordinate_element X SiegelGeometryCoreHypotheses)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, h₁⟩ := GaloisPrimeAnalysis.exists_threshold_for_auxiliary_residue_bound hH β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := GaloisPrimeAnalysis.generic_point_degree_comparison hH β₀ A a K₀ Q cH
  obtain ⟨c₃, h₃⟩ := GaloisPrimeAnalysis.auxiliary_galois_estimate_1 hH β₀ A a K₀ Q cH
  obtain ⟨c₄, h₄⟩ := GaloisPrimeAnalysis.exists_generated_algebra_threshold (L := L) β₀ A a K₀ Q cH
  refine ⟨max (max c₁ c₂) (max c₃ c₄), fun h_arg_5990 hc eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B => ?_⟩
  obtain ⟨x₁, g₁⟩ := h₁ h_arg_5990 (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc) eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  obtain ⟨x₂, g₂⟩ := h₂ h_arg_5990 (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc) eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  obtain ⟨x₃, g₃⟩ := h₃ h_arg_5990 (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc) eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  obtain ⟨x₄, g₄⟩ := h₄ h_arg_5990 (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc) eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  refine ⟨max (max (max x₁ x₂) (max x₃ x₄)) 1, fun GeneratedFunctionAlgebra R hx X SiegelGeometryCoreHypotheses h_le_664 p hp => ?_⟩
  have hx0 : max (max x₁ x₂) (max x₃ x₄) ≤ GeneratedFunctionAlgebra.x := le_trans (le_max_left _ _) hx
  have hx1 : (1 : ℝ) ≤ GeneratedFunctionAlgebra.x := le_trans (le_max_right _ _) hx
  have hB := g₁ GeneratedFunctionAlgebra R (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx0) p hp X SiegelGeometryCoreHypotheses h_le_664
  have hP := g₂ GeneratedFunctionAlgebra R (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx0) p hp X SiegelGeometryCoreHypotheses h_le_664
  have hF := g₃ GeneratedFunctionAlgebra R (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx0) p hp X SiegelGeometryCoreHypotheses h_le_664
  have hN := g₄ GeneratedFunctionAlgebra R (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx0) p hp
  have hε0 : 0 ≤ (GeneratedFunctionAlgebra.I : ℝ) * GeneratedFunctionAlgebra.a₀ * GeneratedFunctionAlgebra.x ^ (-8 : ℝ) := by
    have int_109 : (0 : ℝ) ≤ R.Z := le_trans (by norm_num) R.number_field_measure_eq
    have hh : 0 ≤ GeneratedFunctionAlgebra.h := le_trans (pow_nonneg int_109 _) R.scale_pow_le_height
    have ha : 0 ≤ GeneratedFunctionAlgebra.a₀ := by unfold ArithmeticEstimateData.a₀; exact mul_nonneg hh (by linarith)
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ha) (Real.rpow_nonneg (by linarith) _)
  set ε : ℝ := (GeneratedFunctionAlgebra.I : ℝ) * GeneratedFunctionAlgebra.a₀ * GeneratedFunctionAlgebra.x ^ (-8 : ℝ) with hε
  have hI : (1 : ℝ) ≤ GeneratedFunctionAlgebra.I := by exact_mod_cast R.I_pos
  have hcard : (Fintype.card R.FinitePadicDifferentialData : ℝ) * (ε / (2 * (Fintype.card R.FinitePadicDifferentialData : ℝ))) ≤ ε / 2 := by
    rcases Nat.eq_zero_or_pos (Fintype.card R.FinitePadicDifferentialData) with h0 | h0
    · rw [h0, Nat.cast_zero, zero_mul]; linarith
    · have hc0 : (0 : ℝ) < Fintype.card R.FinitePadicDifferentialData := Nat.cast_pos.mpr h0
      rw [show (Fintype.card R.FinitePadicDifferentialData : ℝ) * (ε / (2 * (Fintype.card R.FinitePadicDifferentialData : ℝ))) = ε / 2 * ((Fintype.card R.FinitePadicDifferentialData : ℝ) / (Fintype.card R.FinitePadicDifferentialData : ℝ)) by ring, div_self hc0.ne', mul_one]
  have hcs : (Fintype.card R.FinitePadicDifferentialData : ℝ) = (GeneratedFunctionAlgebra.N : ℝ) + (Fintype.card (Fin GeneratedFunctionAlgebra.I × Fin R.exists_denominator_dual_derivation_basis) : ℝ) := by
    simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
  have hsum : (GeneratedFunctionAlgebra.N : ℝ) * (ε / (4 * (Fintype.card R.FinitePadicDifferentialData : ℝ))) + (GeneratedFunctionAlgebra.N : ℝ) * (ε / (4 * (Fintype.card R.FinitePadicDifferentialData : ℝ))) +
      (Fintype.card (Fin GeneratedFunctionAlgebra.I × Fin R.exists_denominator_dual_derivation_basis) : ℝ) * (ε / (2 * (Fintype.card R.FinitePadicDifferentialData : ℝ))) ≤ ε / 2 := by
    have h2 : (GeneratedFunctionAlgebra.N : ℝ) * (ε / (4 * (Fintype.card R.FinitePadicDifferentialData : ℝ))) + (GeneratedFunctionAlgebra.N : ℝ) * (ε / (4 * (Fintype.card R.FinitePadicDifferentialData : ℝ))) +
        (Fintype.card (Fin GeneratedFunctionAlgebra.I × Fin R.exists_denominator_dual_derivation_basis) : ℝ) * (ε / (2 * (Fintype.card R.FinitePadicDifferentialData : ℝ))) = ((GeneratedFunctionAlgebra.N : ℝ) + (Fintype.card (Fin GeneratedFunctionAlgebra.I × Fin R.exists_denominator_dual_derivation_basis) : ℝ)) * (ε / (2 * (Fintype.card R.FinitePadicDifferentialData : ℝ))) := by ring
    rw [h2, ← hcs]; exact hcard
  have a1 := Finset.sum_le_sum (s := Finset.univ) fun ν _ => hN ν
  have h_le_2793 := Finset.sum_le_sum (s := Finset.univ) fun ν _ => hF ν
  have a2 := Finset.sum_le_sum (s := Finset.univ) fun bi _ => hP bi
  simp only [Fintype.sum_sum_type] at hB
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    smul_neg] at a1 h_le_2793 a2 hB ⊢
  linarith

end ExtendedRiemannHypothesis_1
