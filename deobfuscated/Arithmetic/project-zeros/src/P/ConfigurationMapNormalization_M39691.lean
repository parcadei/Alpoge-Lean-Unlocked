module

public import P.MinpolyEqOfMonicIrreducible_M26907
public import P.ScaledCoordinateMeasure_M95856
public import P.NumField_Galois_M23249
public import P.ThetaBoundOfReducedPeriods_M80433
public import P.InertiaActionOfFiniteOrder_M57494
public import P.ValuationBoundOfCanonicalData_M60014
public import P.ExistsUniformDifferentialPointBound_M92226
public import P.ExistsArithmeticEstimateThreshold_M98730

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem AuxiliaryParameterBounds.configuration_map_normalization :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_arg_5990 : ℕ, c₀ ≤ h_arg_5990 → ∀ (eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1), x₀ ≤ GeneratedFunctionAlgebra.x →
      (∀ p : R.supp, ∀ b : Fin GeneratedFunctionAlgebra.I,
        (R.L' p).GaloisCountingBounds GeneratedFunctionAlgebra.a₀ (fun k : {k : R.FinitePadicDifferentialData // R.differential_coordinate_index k = b} => R.S k.1) GeneratedFunctionAlgebra.sc.n ⌈GeneratedFunctionAlgebra.x ^ (a + 3)⌉₊) ∧
      (∀ (p : R.supp) (b : Fin GeneratedFunctionAlgebra.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ),
        ∑ i ∈ Finset.range ((R.L' p).preserves_product_and_polynomial + 1), ∑ k ∈ Finset.univ.filter (fun k => R.differential_coordinate_index k = b),
          R.S k ((R.L' p).DifferentialGeneratingSystem ^ i * τ) (u + i * Real.log (R.L' p).P) ≤ (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : ℝ) / 2) ∧
      (∀ p : R.supp, (p.1.1.P : ℕ) = R.q₀ → ∀ (b : Fin GeneratedFunctionAlgebra.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ),
        ∑ i ∈ Finset.range ((R.L' p).preserves_product_and_polynomial + 1), ∑ k ∈ Finset.univ.filter (fun k => R.differential_coordinate_index k = b),
          R.S k ((R.L' p).DifferentialGeneratingSystem ^ i * τ) (u + i * Real.log (R.L' p).P) ≤ GeneratedFunctionAlgebra.sc.n) ∧
      (∀ k, SublatticeShiftAndTailConditions GeneratedFunctionAlgebra.w R.sc' R.nat_matrix_to_real R.B' GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible (galois_weight_of_family GeneratedFunctionAlgebra.a₀ (R.S k))) ∧
      SmallRangeSequence GeneratedFunctionAlgebra.w R.sc' GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible GeneratedFunctionAlgebra.q ∧ SmallRangeSequence GeneratedFunctionAlgebra.w R.sc' GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible R.q' ∧
      (∀ p : R.supp, (R.L' p).arithmetic_parameter_condition_1 GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible GeneratedFunctionAlgebra.q ∧ (R.L' p).RelativeDifferentialPointData GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2) R.q' ∧
        R.q' * (R.L' p).Υ ≤ (R.L' p).top ∧ ((GeneratedFunctionAlgebra.q : ℝ) * (R.L' p).Υ ≤ Real.exp (R.Z ^ 2))) ∧
      (∀ p ∈ R.selected_support, (R.L' p).arithmetic_parameter_condition_1 GeneratedFunctionAlgebra.sc.n R.r' GeneratedFunctionAlgebra.q) ∧
      (∀ p : R.supp, (p.1.1.P : ℕ) = R.q₀ → (R.L' p).RelativeDifferentialPointData GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible GeneratedFunctionAlgebra.sc.n R.q') ∧
      (Fintype.card GeneratedFunctionAlgebra.w.D : ℝ) * R.q' ≤ R.sc'.τ * GeneratedFunctionAlgebra.q / 32 ∧
      (Fintype.card R.FinitePadicDifferentialData : ℝ) ≤ R.Z ∧ R.log_q_card_factor ≤ R.Z := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, h₁⟩ := GaloisAction_2.flat (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := GaloisAction_2.theta_bound_of_reduced_periods (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₃, h₃⟩ := GaloisAction_2.inertia_action_of_finite_order (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₄, h₄⟩ := GaloisAction_2.valuation_bound_of_canonical_data (L := L) β₀ A a K₀ Q cH
  obtain ⟨h_loc_8047, h₅⟩ := GaloisAction_2.exists_uniform_differential_point_bound (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₆, h₆⟩ := GaloisAction_2.exists_arithmetic_estimate_threshold (L := L) β₀ A a K₀ Q cH
  refine ⟨max c₁ (max c₂ (max c₃ (max c₄ (max h_loc_8047 c₆)))), fun h_arg_5990 hc eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨hc₁, hc₂, hc₃, hc₄, h_loc_11719, h_loc_21644⟩ := hc
  obtain ⟨x₁, g₁⟩ := h₁ h_arg_5990 hc₁ eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  obtain ⟨x₂, g₂⟩ := h₂ h_arg_5990 hc₂ eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  obtain ⟨x₃, g₃⟩ := h₃ h_arg_5990 hc₃ eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  obtain ⟨x₄, g₄⟩ := h₄ h_arg_5990 hc₄ eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  obtain ⟨x₅, h_arg_10700⟩ := h₅ h_arg_5990 h_loc_11719 eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  obtain ⟨x₆, h_arg_9140⟩ := h₆ h_arg_5990 h_loc_21644 eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  refine ⟨max x₁ (max x₂ (max x₃ (max x₄ (max x₅ x₆)))), fun GeneratedFunctionAlgebra R hx => ?_⟩
  simp only [max_le_iff] at hx
  obtain ⟨hx₁, hx₂, hx₃, h_loc_5082, h_le_6206, h_le_1401⟩ := hx
  have f := g₁ GeneratedFunctionAlgebra R hx₁
  obtain ⟨o₁, o₂⟩ := g₂ GeneratedFunctionAlgebra R hx₂
  have t := g₃ GeneratedFunctionAlgebra R hx₃
  obtain ⟨a₁, a₂, a₃⟩ := g₄ GeneratedFunctionAlgebra R h_loc_5082
  obtain ⟨s₁, s₂, s₃⟩ := h_arg_10700 GeneratedFunctionAlgebra R h_le_6206
  obtain ⟨k₁, k₂⟩ := h_arg_9140 GeneratedFunctionAlgebra R h_le_1401
  exact ⟨f, o₁, o₂, t, a₁, a₂, s₁, s₂, s₃, a₃, k₁, k₂⟩

end ExtendedRiemannHypothesis_1
