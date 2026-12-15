module

public import P.MinpolyEqOfMonicIrreducible_M26907
public import P.ConfigurationMapNormalization_M39691
public import P.ScalarOfPreservesAnnihilator_M29616
public import P.WeightedIntegralBound_M90058
public import P.ExistsUniformAuxiliaryThreshold_M08245

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.GaloisPrimeAnalysis

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace GaloisMeasurability

theorem measurable_distance_extrapolation (η : ℝ) (ψ : ℕ → ℝ) (s : ℕ) : Measurable (distance_sq_extrapolation_bound η ψ s) := by
  unfold distance_sq_extrapolation_bound
  refine Measurable.ite (measurableSet_le measurable_const measurable_id) ?_ measurable_const
  exact measurable_from_nat.comp (Nat.measurable_floor.comp ((measurable_id.sub_const _).div_const _))

theorem interval_integrable_pow_mul_exp_neg {f : ℝ → ℝ} (hf : Measurable f) {n : ℝ} (h0 : ∀ u, 0 ≤ f u)
    (hn : ∀ u, f u ≤ n) (k : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun u => f u ^ k * Real.exp (-u)) MeasureTheory.volume a b := by
  have hc : IntervalIntegrable (fun u => n ^ k * Real.exp (-u)) MeasureTheory.volume a b :=
    (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).intervalIntegrable a b
  refine hc.mono_fun' ((hf.pow_const k).mul (Real.measurable_exp.comp measurable_neg)).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun u => ?_
  show ‖f u ^ k * Real.exp (-u)‖ ≤ n ^ k * Real.exp (-u)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (h0 u) k) (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h0 u) (hn u) k) (Real.exp_pos _).le

theorem integral_exp_weight_identity {f : ℝ → ℝ} (hf : Measurable f) {n : ℝ} (h0 : ∀ u, 0 ≤ f u) (hn : ∀ u, f u ≤ n)
    (a₀ r l : ℝ) :
    a₀ * ∫ u in (0 : ℝ)..l, (r * f u - f u ^ 2 / 2) * Real.exp (-u) =
      r * a₀ * (∫ u in (0 : ℝ)..l, f u * Real.exp (-u)) - a₀ / 2 * ∫ u in (0 : ℝ)..l, f u ^ 2 * Real.exp (-u) := by
  have ist_101 := interval_integrable_pow_mul_exp_neg hf h0 hn 1 0 l
  have ite_101 := interval_integrable_pow_mul_exp_neg hf h0 hn 2 0 l
  simp only [pow_one] at ist_101
  have e1 : (fun u => (r * f u - f u ^ 2 / 2) * Real.exp (-u)) =
      fun u => r * (f u * Real.exp (-u)) - (1 / 2) * (f u ^ 2 * Real.exp (-u)) := by
    funext u; ring
  rw [e1, intervalIntegral.integral_sub (ist_101.const_mul _) (ite_101.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

end GaloisMeasurability

theorem exists_generated_algebra_threshold :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_arg_5990 : ℕ, c₀ ≤ h_arg_5990 → ∀ (eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1), x₀ ≤ GeneratedFunctionAlgebra.x →
    ∀ p ∈ R.selected_support, ∀ ν : Fin GeneratedFunctionAlgebra.N,
      (R.r' * GeneratedFunctionAlgebra.a₀ * interval_log_integral (Real.log GeneratedFunctionAlgebra.x) (R.S (.inl ν)) -
          GeneratedFunctionAlgebra.a₀ / 2 * ∑ τ, ∫ u in (0 : ℝ)..Real.log GeneratedFunctionAlgebra.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) - GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.a₀ * GeneratedFunctionAlgebra.x ^ (-8 : ℝ) / (4 * (Fintype.card R.FinitePadicDifferentialData : ℝ)) ≤
        ∑ τ, ∑ j ∈ Finset.range (R.L' p).preserves_product_and_polynomial, (R.L' p).arithmetic_measure_constant * (R.L' p).measure_scale_2 j *
          ((R.r' : ℝ) * ((R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S (.inl ν)) τ j : ℝ) - ((R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S (.inl ν)) τ j : ℝ) * (((R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S (.inl ν)) τ j : ℝ) - 1) / 2) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, hF⟩ := AuxiliaryParameterBounds.configuration_map_normalization (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₂, hS⟩ := GaloisWitnesses.scalar_of_preserves_annihilator (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₃, hN⟩ := GaloisAsymptotics.exists_uniform_auxiliary_threshold (L := L) β₀ A a K₀ Q cH
  refine ⟨max c₁ (max c₂ c₃), fun h_arg_5990 h_arg_5637 eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B => ?_⟩
  have h1 : c₁ ≤ h_arg_5990 := le_of_max_le_left h_arg_5637
  have h2 : c₂ ≤ h_arg_5990 := le_of_max_le_left (le_of_max_le_right h_arg_5637)
  have h3 : c₃ ≤ h_arg_5990 := le_of_max_le_right (le_of_max_le_right h_arg_5637)
  obtain ⟨x₁, hF'⟩ := hF h_arg_5990 h1 eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  obtain ⟨x₂, hS'⟩ := hS h_arg_5990 h2 eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  obtain ⟨x₃, hN'⟩ := hN h_arg_5990 h3 eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  refine ⟨max (max x₁ x₂) (max x₃ 1), fun GeneratedFunctionAlgebra R hx p hp ν => ?_⟩
  have hx₁ : x₁ ≤ GeneratedFunctionAlgebra.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx₂ : x₂ ≤ GeneratedFunctionAlgebra.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx₃ : x₃ ≤ GeneratedFunctionAlgebra.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx1 : (1 : ℝ) ≤ GeneratedFunctionAlgebra.x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hfl := (hF' GeneratedFunctionAlgebra R hx₁).1 p (GeneratedFunctionAlgebra.eval_sum_elim_eq_algebra_map_mul ν)
  have hnr : (GeneratedFunctionAlgebra.sc.n : ℝ) ≤ R.r' := by exact_mod_cast (hS' GeneratedFunctionAlgebra R hx₂).1
  have hnum := hN' GeneratedFunctionAlgebra R hx₃ p hp
  have hl : 0 ≤ Real.log GeneratedFunctionAlgebra.x := Real.log_nonneg hx1
  set E := R.L' p
  set k : {k : R.FinitePadicDifferentialData // R.differential_coordinate_index k = GeneratedFunctionAlgebra.eval_sum_elim_eq_algebra_map_mul ν} := ⟨.inl ν, rfl⟩
  have hmeas : ∀ τ, Measurable (R.S (.inl ν) τ) := fun τ =>
    GaloisMeasurability.measurable_distance_extrapolation GeneratedFunctionAlgebra.η (fun j => (GeneratedFunctionAlgebra.ψ ν τ j : ℝ)) (GeneratedFunctionAlgebra.start ν)
  have h0 : ∀ τ u, 0 ≤ R.S (.inl ν) τ u := fun τ u => hfl.nonneg k τ u
  have hle : ∀ τ u, R.S (.inl ν) τ u ≤ GeneratedFunctionAlgebra.sc.n := fun τ u => by
    have hs := hfl.sum_le τ u
    have hk' : R.S (.inl ν) τ u ≤ ∑ k' : {k : R.FinitePadicDifferentialData // R.differential_coordinate_index k = GeneratedFunctionAlgebra.eval_sum_elim_eq_algebra_map_mul ν}, R.S k'.1 τ u :=
      Finset.single_le_sum (f := fun k' : {k : R.FinitePadicDifferentialData // R.differential_coordinate_index k = GeneratedFunctionAlgebra.eval_sum_elim_eq_algebra_map_mul ν} => R.S k'.1 τ u)
        (fun k' _ => hfl.nonneg k' τ u) (Finset.mem_univ k)
    linarith
  have hcell : ∀ τ, GeneratedFunctionAlgebra.a₀ * ∫ u in (0 : ℝ)..Real.log GeneratedFunctionAlgebra.x,
        ((R.r' : ℝ) * R.S (.inl ν) τ u - R.S (.inl ν) τ u ^ 2 / 2) * Real.exp (-u) ≤
      ∑ j ∈ Finset.range E.preserves_product_and_polynomial, E.arithmetic_measure_constant * E.measure_scale_2 j *
          ((R.r' : ℝ) * (E.flat GeneratedFunctionAlgebra.a₀ (R.S (.inl ν)) τ j : ℝ) -
            (E.flat GeneratedFunctionAlgebra.a₀ (R.S (.inl ν)) τ j : ℝ) * ((E.flat GeneratedFunctionAlgebra.a₀ (R.S (.inl ν)) τ j : ℝ) - 1) / 2) +
        R.r' * GeneratedFunctionAlgebra.sc.n * GeneratedFunctionAlgebra.a₀ * (2 * (E.N₁ * E.g.η) * Real.log GeneratedFunctionAlgebra.x + (⌈GeneratedFunctionAlgebra.x ^ (a + 3)⌉₊ : ℝ) * E.arithmetic_measure_constant +
          E.preserves_product_and_polynomial * E.g.η) := fun τ =>
    ArithmeticVolume.weighted_integral_bound hfl k τ hnr hl (hmeas τ)
  have hsplit : ∀ τ, GeneratedFunctionAlgebra.a₀ * ∫ u in (0 : ℝ)..Real.log GeneratedFunctionAlgebra.x,
        ((R.r' : ℝ) * R.S (.inl ν) τ u - R.S (.inl ν) τ u ^ 2 / 2) * Real.exp (-u) =
      R.r' * GeneratedFunctionAlgebra.a₀ * (∫ u in (0 : ℝ)..Real.log GeneratedFunctionAlgebra.x, R.S (.inl ν) τ u * Real.exp (-u)) -
        GeneratedFunctionAlgebra.a₀ / 2 * ∫ u in (0 : ℝ)..Real.log GeneratedFunctionAlgebra.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u) := fun τ =>
    GaloisMeasurability.integral_exp_weight_identity (hmeas τ) (h0 τ) (hle τ) GeneratedFunctionAlgebra.a₀ R.r' (Real.log GeneratedFunctionAlgebra.x)
  clear hF hS hN hF' hS' hN'
  have hsum := Finset.sum_le_sum fun τ (_ : τ ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L))) => hcell τ
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hlhs : ∑ τ, GeneratedFunctionAlgebra.a₀ * ∫ u in (0 : ℝ)..Real.log GeneratedFunctionAlgebra.x,
        ((R.r' : ℝ) * R.S (.inl ν) τ u - R.S (.inl ν) τ u ^ 2 / 2) * Real.exp (-u) =
      R.r' * GeneratedFunctionAlgebra.a₀ * interval_log_integral (Real.log GeneratedFunctionAlgebra.x) (R.S (.inl ν)) -
        GeneratedFunctionAlgebra.a₀ / 2 * ∑ τ, ∫ u in (0 : ℝ)..Real.log GeneratedFunctionAlgebra.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u) := by
    rw [Finset.sum_congr rfl fun τ _ => hsplit τ, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rfl
  rw [hlhs] at hsum
  linarith

end ExtendedRiemannHypothesis_1.GaloisPrimeAnalysis

end
