module

public import P.PrimeFamilyEstimateConstant_M94972

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.NumberFieldVolume_3

open ExtendedRiemannHypothesis_1.DiscreteScaleBounds com_125 com_125.Field com_125.Field.Quantitative_1 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

theorem threshold_function_mul (c t : ℝ≥0) (j : ℕ) (x : ℝ≥0) : linear_functional_bound_of_thresholds (c * t) j (c * x) = c * linear_functional_bound_of_thresholds t j x := by
  unfold linear_functional_bound_of_thresholds
  rw [show (j : ℝ≥0) * (c * t) = c * (j * t) by ring, ← mul_tsub, mul_min_of_nonneg _ _ (by positivity)]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem prime_family_small_scale_bound {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : w.UltrafilterScale ω S G) {n r : ℕ} {σ : Type}
    [Fintype σ] {A : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hA : prime_family_estimate ω S n A) {s : ℝ≥0}
    (hs : 2 * (s : ℝ) ≤ S) (hcard : (2 : ℝ) ^ (r + 2) * (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S)
    {Q₀ Q₁ Q₂ : σ → ℕ} [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q₁ α)] [∀ α, NeZero (Q₂ α)]
    (h_monic_37 : w.EncodingSizeBounds ω S n Q₀) (hQ₁ : w.EncodingSizeBounds ω S n Q₁) (hQ₂ : w.EncodingSizeBounds ω S n Q₂)
    (hei_103 : ∀ α, (Q₁ α : ℝ) * S ^ 20 ≤ Q₀ α) (h12 : ∀ α, (Q₂ α : ℝ) * S ^ 20 ≤ Q₁ α)
    (h_loc_15676 : ∀ α, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ Q₂ α) {B e : ℝ} (hB : B + S ^ 30 ≤ G) (he : e + 1 / S ≤ 1)
    (h : prime_weight_family_condition w ω S n (fun P (i : (σ × Fin (2 ^ r)) × (L ≃ₐ[ℚ] L)) m μ =>
      linear_functional_bound_of_thresholds (2 * s) i.1.2 (A P (i.1.1, i.2) m μ)) (fun i => Q₀ i.1) B e) :
    prime_weight_family_condition w ω S n (fun P (i : (σ × Fin (2 ^ (r + 1))) × (L ≃ₐ[ℚ] L)) m μ =>
      linear_functional_bound_of_thresholds s i.1.2 (A P (i.1.1, i.2) m μ)) (fun i => Q₂ i.1) (B + 3 * S ^ 30) (e + 3 / S) := by
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hG : (0 : ℝ) ≤ G := le_trans (by positivity) hreg.1.2.1
  have h_loc_23704 : (0 : ℝ) ≤ S ^ 30 := by positivity
  have h_mem_1862 : (0 : ℝ) ≤ 1 / S := by positivity
  have hs0 : (0 : ℝ) ≤ s := s.2
  set c : ℝ := (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) with hc
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have hpr : (0 : ℝ) ≤ 2 ^ r * c := by positivity
  have h4 : (2 : ℝ) ^ (r + 2) * c = 4 * (2 ^ r * c) := by ring
  have h_loc_16502 : (Fintype.card ((σ × Fin (2 ^ r)) × (L ≃ₐ[ℚ] L)) : ℝ) = 2 ^ r * c := by
    rw [hc]
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have hF : prime_family_estimate ω S n fun P (i : (σ × Fin (2 ^ r)) × (L ≃ₐ[ℚ] L)) m μ =>
      linear_functional_bound_of_thresholds (2 * s) i.1.2 (A P (i.1.1, i.2) m μ) := by
    refine ⟨fun P hP => ⟨fun i => ((hA.1 P hP).1 (i.1.1, i.2)).linear_functional_bound_of_thresholds _ _, fun i m μ => ?_⟩, ?_, hA.2.2⟩
    · have := NNReal.coe_le_coe.2 (normalized_intersection_le_map (2 * s) i.1.2 (A P (i.1.1, i.2) m μ))
      push_cast at this
      linarith
    · rw [h_loc_16502]
      linarith
  have h_lt_1297 : 2 * (Fintype.card ((σ × Fin (2 ^ r)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S := by
    rw [h_loc_16502]
    linarith
  have h_loc_23314 : ∀ α : σ × Fin (2 ^ r), ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ Q₁ α.1 := by
    intro α P hP
    have h_le_6587 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
    have := h12 α.1
    have := h_loc_15676 α.1 P hP
    have : (Q₂ α.1 : ℝ) ≤ Q₂ α.1 * S ^ 20 := le_mul_of_one_le_right (Nat.cast_nonneg _) h_le_6587
    linarith
  have h_mem_1539 : (s : ℝ) ≤ S := by linarith
  have finite_module_eq : B ≤ 3 * G := by linarith
  have h_loc_4200 : e ≤ 5 / 2 := by linarith
  have h1 := prime_weight_family_condition.split hreg hF h_lt_1297 (q := fun i => Q₀ i.1) (q' := fun i => Q₁ i.1) (fun i => h_monic_37 i.1)
    (fun i => hQ₁ i.1) (fun i => hei_103 i.1) h_loc_23314 (θ := s) h_mem_1539 finite_module_eq h_loc_4200 h
  have hF₁ := prime_family_estimate_constant hF h_lt_1297 s
  have h_loc_19795 : 2 * (Fintype.card (((σ × Fin (2 ^ r)) ⊕ (σ × Fin (2 ^ r))) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S := by
    have : (Fintype.card (((σ × Fin (2 ^ r)) ⊕ (σ × Fin (2 ^ r))) × (L ≃ₐ[ℚ] L)) : ℝ) =
        2 * Fintype.card ((σ × Fin (2 ^ r)) × (L ≃ₐ[ℚ] L)) := by
      simp only [Fintype.card_prod, Fintype.card_sum]
      push_cast
      ring
    rw [this, h_loc_16502]
    linarith
  have hfst : ∀ x : (σ × Fin (2 ^ r)) ⊕ (σ × Fin (2 ^ r)),
      (exists_balanced_sum_decomposition σ r x).1 = Sum.elim (fun i => i.1) (fun i => i.1) x := by
    rintro (⟨α, j⟩ | ⟨α, j⟩) <;> simp [balanced_sum_equiv_inl, balanced_sum_equiv_inr]
  have h_loc_12034 : w.EncodingSizeBounds ω S n (Sum.elim (fun i : σ × Fin (2 ^ r) => Q₀ i.1) fun i : σ × Fin (2 ^ r) => Q₁ i.1) := by
    rintro (x | x)
    exacts [h_monic_37 x.1, hQ₁ x.1]
  have hlo_172 : ∀ x, ((Q₂ (exists_balanced_sum_decomposition σ r x).1 : ℕ) : ℝ) * S ^ 20 ≤
      (Sum.elim (fun i : σ × Fin (2 ^ r) => Q₀ i.1) (fun i : σ × Fin (2 ^ r) => Q₁ i.1) x : ℕ) := by
    intro x
    rw [hfst x]
    rcases x with x | x
    · have h_le_6587 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
      have := h12 x.1
      have := hei_103 x.1
      have : (Q₁ x.1 : ℝ) ≤ Q₁ x.1 * S ^ 20 := le_mul_of_one_le_right (Nat.cast_nonneg _) h_le_6587
      simp only [Sum.elim_inl]
      linarith
    · exact h12 x.1
  have h2 := prime_weight_family_condition.exi_100 hreg hF₁ h_loc_19795 h_loc_12034 (q' := fun x : (σ × Fin (2 ^ r)) ⊕ (σ × Fin (2 ^ r)) => Q₂ (exists_balanced_sum_decomposition σ r x).1) (fun x => hQ₂ _) hlo_172
    (fun x => h_loc_15676 _) (by linarith) (by linarith) h1
  have h3 := prime_family_estimate_reindex hF₁ (exists_balanced_sum_decomposition σ r) (q' := fun i => Q₂ i.1) h2
  have key : ∀ P (x : (σ × Fin (2 ^ r)) ⊕ (σ × Fin (2 ^ r))) (τ : L ≃ₐ[ℚ] L) m μ,
      Sum.elim (fun α (j : ℕ) μ => min (linear_functional_bound_of_thresholds (2 * s) α.2 (A P (α.1, τ) j μ)) s)
        (fun α (j : ℕ) μ => linear_functional_bound_of_thresholds (2 * s) α.2 (A P (α.1, τ) j μ) - s) x m μ =
      linear_functional_bound_of_thresholds s (exists_balanced_sum_decomposition σ r x).2 (A P ((exists_balanced_sum_decomposition σ r x).1, τ) m μ) := by
    rintro P (⟨α, j⟩ | ⟨α, j⟩) τ m μ
    · simp only [Sum.elim_inl, balanced_sum_equiv_inl, dyadic_inl_val, threshold_double_even]
    · simp only [Sum.elim_inr, balanced_sum_equiv_inr, dyadic_inr_val, threshold_double_odd]
  refine prime_weight_family_mono (prime_weight_family_congr h3 fun P _ => ?_) (by linarith) (by
    have : (3 : ℝ) / S = 1 / S + 2 / S := by ring
    linarith)
  funext i m μ
  obtain ⟨k, τ⟩ := i
  have := key P ((exists_balanced_sum_decomposition σ r).symm k) τ m μ
  rw [Equiv.apply_symm_apply] at this
  exact this

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.NumberFieldVolume_3
