module

public import P.MinpolyEqOfMonicIrreducible_M26907

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.IntegralGaloisExtension

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B} {K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1 : ℕ}

theorem profile_sq_mul_exp_neg_le (hx : 1 ≤ GeneratedFunctionAlgebra.x) (ν : Fin GeneratedFunctionAlgebra.N) (τ : L ≃ₐ[ℚ] L) :
    ∫ u in (0 : ℝ)..Real.log GeneratedFunctionAlgebra.x,
        distance_sq_extrapolation_bound GeneratedFunctionAlgebra.η (fun j => (GeneratedFunctionAlgebra.ψ ν τ j : ℝ)) (GeneratedFunctionAlgebra.start ν) u ^ 2 * Real.exp (-u) ≤
      (GeneratedFunctionAlgebra.num ν : ℝ) ^ 2 * Real.exp (-((GeneratedFunctionAlgebra.start ν : ℝ) * GeneratedFunctionAlgebra.η)) := by
  have hx0 : 0 < GeneratedFunctionAlgebra.x := by linarith
  have hη : 0 < GeneratedFunctionAlgebra.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) GeneratedFunctionAlgebra.log_bound_6
  have exh_100 : 0 ≤ Real.log GeneratedFunctionAlgebra.x := Real.log_nonneg hx
  have h_lt_554 : 0 ≤ (GeneratedFunctionAlgebra.start ν : ℝ) * GeneratedFunctionAlgebra.η := mul_nonneg (Nat.cast_nonneg _) hη.le
  have h_le_99 : ∀ u, u < (GeneratedFunctionAlgebra.start ν : ℝ) * GeneratedFunctionAlgebra.η →
      distance_sq_extrapolation_bound GeneratedFunctionAlgebra.η (fun j => (GeneratedFunctionAlgebra.ψ ν τ j : ℝ)) (GeneratedFunctionAlgebra.start ν) u = 0 := by
    intro u hu
    simp [distance_sq_extrapolation_bound, not_le.mpr hu]
  have h_loc_16242 : ∀ u, distance_sq_extrapolation_bound GeneratedFunctionAlgebra.η (fun j => (GeneratedFunctionAlgebra.ψ ν τ j : ℝ)) (GeneratedFunctionAlgebra.start ν) u ^ 2 ≤ (GeneratedFunctionAlgebra.num ν : ℝ) ^ 2 := by
    intro u
    simp only [distance_sq_extrapolation_bound]
    split_ifs
    · exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast GeneratedFunctionAlgebra.psi_le_num ν τ _) 2
    · rw [zero_pow two_ne_zero]
      positivity
  have hE : ∀ p q : ℝ, ∫ u in p..q, Real.exp (-u) = Real.exp (-p) - Real.exp (-q) := by
    intro p q
    rw [intervalIntegral.integral_comp_neg (fun u => Real.exp u), integral_exp]
  have hR : 0 ≤ (GeneratedFunctionAlgebra.num ν : ℝ) ^ 2 * Real.exp (-((GeneratedFunctionAlgebra.start ν : ℝ) * GeneratedFunctionAlgebra.η)) := by positivity
  suffices H : ∀ f : ℝ → ℝ,
      (∀ u, f u = distance_sq_extrapolation_bound GeneratedFunctionAlgebra.η (fun j => (GeneratedFunctionAlgebra.ψ ν τ j : ℝ)) (GeneratedFunctionAlgebra.start ν) u ^ 2 * Real.exp (-u)) →
      ∫ u in (0 : ℝ)..Real.log GeneratedFunctionAlgebra.x, f u ≤ (GeneratedFunctionAlgebra.num ν : ℝ) ^ 2 * Real.exp (-((GeneratedFunctionAlgebra.start ν : ℝ) * GeneratedFunctionAlgebra.η)) from
    H (fun u => distance_sq_extrapolation_bound GeneratedFunctionAlgebra.η (fun j => (GeneratedFunctionAlgebra.ψ ν τ j : ℝ)) (GeneratedFunctionAlgebra.start ν) u ^ 2 * Real.exp (-u)) (fun _ => rfl)
  intro f hfe
  have eq_zero_of_rat_mul_integral : ∀ u, u < (GeneratedFunctionAlgebra.start ν : ℝ) * GeneratedFunctionAlgebra.η → f u = 0 := by
    intro u hu
    rw [hfe, h_le_99 u hu]
    ring
  have hfb : ∀ u, f u ≤ (GeneratedFunctionAlgebra.num ν : ℝ) ^ 2 * Real.exp (-u) := by
    intro u
    rw [hfe]
    exact mul_le_mul_of_nonneg_right (h_loc_16242 u) (Real.exp_pos _).le
  by_cases hf : IntervalIntegrable f MeasureTheory.volume 0 (Real.log GeneratedFunctionAlgebra.x)
  swap
  · rw [intervalIntegral.integral_undef hf]
    exact hR
  rcases le_or_gt ((GeneratedFunctionAlgebra.start ν : ℝ) * GeneratedFunctionAlgebra.η) (Real.log GeneratedFunctionAlgebra.x) with hle | hlt
  · have h1 : IntervalIntegrable f MeasureTheory.volume 0 ((GeneratedFunctionAlgebra.start ν : ℝ) * GeneratedFunctionAlgebra.η) :=
      hf.mono_set (by
        rw [Set.uIcc_of_le h_lt_554, Set.uIcc_of_le exh_100]
        exact Set.Icc_subset_Icc le_rfl hle)
    have h2 : IntervalIntegrable f MeasureTheory.volume ((GeneratedFunctionAlgebra.start ν : ℝ) * GeneratedFunctionAlgebra.η) (Real.log GeneratedFunctionAlgebra.x) :=
      hf.mono_set (by
        rw [Set.uIcc_of_le hle, Set.uIcc_of_le exh_100]
        exact Set.Icc_subset_Icc h_lt_554 le_rfl)
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have A : ∫ u in (0 : ℝ)..((GeneratedFunctionAlgebra.start ν : ℝ) * GeneratedFunctionAlgebra.η), f u ≤
        ∫ u in (0 : ℝ)..((GeneratedFunctionAlgebra.start ν : ℝ) * GeneratedFunctionAlgebra.η), (0 : ℝ) :=
      intervalIntegral.integral_mono_on_of_le_Ioo h_lt_554 h1 intervalIntegrable_const
        (fun u hu => (eq_zero_of_rat_mul_integral u hu.2).le)
    have B : ∫ u in ((GeneratedFunctionAlgebra.start ν : ℝ) * GeneratedFunctionAlgebra.η)..Real.log GeneratedFunctionAlgebra.x, f u ≤
        ∫ u in ((GeneratedFunctionAlgebra.start ν : ℝ) * GeneratedFunctionAlgebra.η)..Real.log GeneratedFunctionAlgebra.x, (GeneratedFunctionAlgebra.num ν : ℝ) ^ 2 * Real.exp (-u) :=
      intervalIntegral.integral_mono_on hle h2
        (Continuous.intervalIntegrable (by fun_prop) _ _) (fun u _ => hfb u)
    rw [intervalIntegral.integral_zero] at A
    rw [intervalIntegral.integral_const_mul, hE] at B
    have hpos : 0 ≤ (GeneratedFunctionAlgebra.num ν : ℝ) ^ 2 * Real.exp (-Real.log GeneratedFunctionAlgebra.x) := by positivity
    nlinarith
  · have A : ∫ u in (0 : ℝ)..Real.log GeneratedFunctionAlgebra.x, f u ≤ ∫ u in (0 : ℝ)..Real.log GeneratedFunctionAlgebra.x, (0 : ℝ) :=
      intervalIntegral.integral_mono_on_of_le_Ioo exh_100 hf intervalIntegrable_const
        (fun u hu => (eq_zero_of_rat_mul_integral u (hu.2.trans hlt)).le)
    rw [intervalIntegral.integral_zero] at A
    linarith

end ExtendedRiemannHypothesis_1.IntegralGaloisExtension
