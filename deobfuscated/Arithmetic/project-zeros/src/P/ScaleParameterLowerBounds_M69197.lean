module

public import P.EvalSumElimEqAlgebraMapMul_M09839
public import P.FiniteMeasureScaleBounds_M03453
public import P.NonnegativeBoundProfile_M19487
public import P.ExistsMeasureScaleConstant_M67933

@[expose] public section

open scoped NNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.reindex_root_certificate.UniformWeightBounds

open com_125 Ari_102 ExtendedRiemannHypothesis_1.CutOutInWeight_1

theorem scale_parameter_lower_bounds : ∃ c : ℕ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_arg_10194 US zc : ℝ},
    FiniteScaleParameters h η β r k₀ → FiniteMeasureScaleBounds c Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc 0 0 0 0 0 →
    ∀ P ∈ sc.ω.S,
      2 ≤ h * Real.exp (k₀ * η) ∧ 3 * scale_by_seven_fifths h ≤ ((P : ℕ) : ℝ) * (h * Real.exp (k₀ * η)) ∧
        (∀ μ ∈ scale_window h η k₀, μ ∈ Ari_102.Pri_101.ima_100 (P : ℕ)) ∧ coordinates_of_weight_operator β r < (P : ℕ) ∧
        (((((3 : ℕ) : ℝ≥0) * mem_103 h β r)⁻¹ : ℝ≥0) : ℝ) * (2 * √(PrimePolynomialMeasure.prime_measure_bound_2 (P : ℕ) (coordinates_of_weight_operator β r) sc.n)) ≤
          prime_power_residue_family_condition.neg_mul_error_bound sc 1 := by
  obtain ⟨c, hc⟩ := ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeMeasure_4.exists_measure_scale_constant
  refine ⟨c, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_arg_10194 US zc hN hR P hP
  obtain ⟨hr, ha, h2, h_loc_18809, product_index_transfer, -, hlo_101⟩ := hc hN hR P hP
  have hh : 0 < h := hN.h_pos
  have h_lt_117 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_le_7320 : 0 < scale_threshold β r := by
    have := hN.one_le_rank
    unfold scale_threshold
    omega
  have hρ : (0 : ℝ) < (scale_threshold β r : ℝ) := by exact_mod_cast h_le_7320
  have h_loc_11090 : 0 < scale_by_seven_fifths h := by
    unfold scale_by_seven_fifths
    positivity
  refine ⟨h2, ?_, ?_, hr, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left h2 h_lt_117]
  · intro μ hμ
    exact h_loc_18809 μ hμ.1 (by linarith [hμ.2, mul_le_mul_of_nonneg_left product_index_transfer hh.le])
  · have ht : ((mem_103 h β r : ℝ≥0) : ℝ) = scale_by_seven_fifths h * scale_threshold β r := by
      unfold mem_103
      exact Real.coe_toNNReal _ (by positivity)
    have hcoe : (((((3 : ℕ) : ℝ≥0) * mem_103 h β r)⁻¹ : ℝ≥0) : ℝ) = (3 * (scale_by_seven_fifths h * scale_threshold β r))⁻¹ := by
      rw [NNReal.coe_inv, NNReal.coe_mul, ht]
      push_cast
      ring
    rw [hcoe]
    have hs : 0 ≤ √(PrimePolynomialMeasure.prime_measure_bound_2 (P : ℕ) (coordinates_of_weight_operator β r) sc.n) := Real.sqrt_nonneg _
    have hcard : (0 : ℝ) ≤ (Fintype.card (AdmissibleScale Φ β r) : ℝ) := Nat.cast_nonneg _
    have hpos : 0 < 3 * (scale_by_seven_fifths h * scale_threshold β r) := by positivity
    rw [inv_mul_le_iff₀ hpos]
    nlinarith [mul_nonneg hcard hs]

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.reindex_root_certificate.UniformWeightBounds
