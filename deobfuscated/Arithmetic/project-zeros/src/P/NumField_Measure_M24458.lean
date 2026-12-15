module

public import P.PadicPointProximity_M70871
public import P.BoundedMultiplierOfCellBounds_M46026
public import P.GaloisPowerBasisBound_M77328
public import P.PrimeFamilyEstimateConstant_M83483
public import P.PrimeFamilyGaloisEstimate_M09719

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds

open com_125 com_125.Field com_125.Field.Quantitative_1 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem prime_weight_family_condition.split {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : w.UltrafilterScale ω S G) {n : ℕ} {σ : Type}
    [Fintype σ] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : prime_family_estimate ω S n a)
    (hσ : 2 * (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) {q q' : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] (hq : w.EncodingSizeBounds ω S n q) (hq' : w.EncodingSizeBounds ω S n q') (hlo_172 : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α)
    (h_loc_15676 : ∀ α, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ q' α)
    {θ : ℝ≥0} (hθ : (θ : ℝ) ≤ S) {B e : ℝ} (hB : B ≤ 3 * G) (he : e ≤ 5 / 2) (h : prime_weight_family_condition w ω S n a q B e) :
    prime_weight_family_condition w ω S n (fun P i => Sum.elim (fun α j μ => min (a P (α, i.2) j μ) θ)
        (fun α j μ => a P (α, i.2) j μ - θ) i.1) (Sum.elim q q') (B + S ^ 30) (e + 1 / S) := by
  have h_loc_2220 : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hω : w.GeneratedFunctionAlgebra ω := hreg.2.1
  have hcard : (Fintype.card σ : ℝ) ≤ S := by
    have hG : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
    have h1 : (Fintype.card σ : ℝ) ≤ Fintype.card (σ × (L ≃ₐ[ℚ] L)) := by
      rw [Fintype.card_prod]; exact_mod_cast Nat.le_mul_of_pos_right _ hG
    have h0 : (0 : ℝ) ≤ Fintype.card (σ × (L ≃ₐ[ℚ] L)) := Nat.cast_nonneg _
    linarith
  obtain ⟨T, hTS⟩ : ∃ T : ℝ≥0, (T : ℝ) = S := ⟨S.toNNReal, Real.coe_toNNReal _ hS0.le⟩
  obtain ⟨Z, X', I, I', hd, h_loc_11117, h_loc_18991, h_loc_2342, hXI, hIX⟩ := MatrixSplittingConditions.exists_disjoint_uniformization (D := w.D) q q'
  have h_loc_8499 : siegel_uniformization_1 Z := (uniform_pair_iff.1 h_loc_11117).1
  have h_loc_20584 : siegel_uniformization_1 X' := (uniform_pair_iff.1 h_loc_11117).2.1
  have hst' := NumberFieldIntegration.prime_family_estimate_constant ha hσ θ
  refine ArithmeticDistribution_2.prime_family_uniform_bound hst' hω (X := fun γ o => MatrixSplittingConditions.sum_observable Z X' γ o) (MatrixSplittingConditions.siegel_uniformization_joint_coordinates h_loc_11117) ?_
  obtain ⟨y₀, f₀, hy₀, hf₀, h_loc_11045, h_arg_7382⟩ :=
    h (fun α o => translate_coordinates (w.is_transcendence_basis_sum_elim 1) (Z o α) (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (X' o α))) (MatrixSplittingConditions.translated_basis_coordinates_uniform (w.is_transcendence_basis_sum_elim 1) h_loc_11117)
  have h_mem_1333 := MatrixSplittingConditions.entropy_and_log_card_bounds h_loc_8499 hS0.le (fun α => (hq α).1) hcard
  have h_cont_93 := MatrixSplittingConditions.entropy_and_log_card_bounds h_loc_20584 hS0.le (fun α => (hq' α).1) hcard
  have h_mem_1325 : H (fin_110 I) ≤ S ^ 2 := (entropy_le_of_observable h_loc_8499.1 h_loc_2342).trans h_mem_1333.1
  have h_le_8532 : H (fin_110 I') ≤ S ^ 2 := (entropy_le_of_observable h_loc_20584.1 hIX).trans h_cont_93.1
  obtain ⟨y, hy, h_loc_22551⟩ := w.local_approximation_of_regular_scale hreg hy₀ hB h_loc_8499.1 h_loc_20584.1 h_mem_1333.1 h_cont_93.1 h_mem_1325 h_le_8532 hθ hTS.le
  have key := fun P (hP : P ∈ ω.S) =>
    NumberFieldIntegration.prime_family_galois_estimate hreg ha hσ hq hq' hlo_172 h_loc_15676 hθ hTS hd h_loc_11117 h_loc_18991 h_loc_2342 hXI hIX h_arg_7382 y hP
  choose! E hE nonvanishing_on_closed_ball_of_frequently using key
  refine w.rational_scale_sum_estimate hreg
    (NumberFieldIntegration.prime_family_product_estimate hreg ha hσ θ hq hq' hlo_172 h_loc_15676 h_loc_11117) hy le_rfl E hE hf₀
    (by linarith) h_loc_11045 ?_
  exact indexed_polynomial_family_parameter_condition.hol_101.mono ω h_loc_22551 le_rfl fun P hP hg => nonvanishing_on_closed_ball_of_frequently P hP hg


end ExtendedRiemannHypothesis_1.DiscreteScaleBounds
