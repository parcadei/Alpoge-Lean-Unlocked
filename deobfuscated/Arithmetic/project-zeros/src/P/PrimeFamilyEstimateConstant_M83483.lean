module

public import P.PadicPointProximity_M70871
public import P.PrimeFamilyUniformBound_M57989
public import P.DistBoxAddFourLe_M97616
public import P.BoundedMultiplierOfCellBounds_M46026

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.NumberFieldIntegration

open com_125 com_125.Field com_125.Field.Quantitative_1 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def galois_sum_weight {σ : Type} (a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (θ : ℝ≥0) :
    Nat.Primes → (σ ⊕ σ) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
  fun P i => Sum.elim (fun α j μ => min (a P (α, i.2) j μ) θ) (fun α j μ => a P (α, i.2) j μ - θ) i.1

omit [IsGalois ℚ L] in
theorem prime_family_estimate_constant {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : prime_family_estimate ω S n a)
    (hσ : 2 * (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) (θ : ℝ≥0) :
    prime_family_estimate ω S n (galois_sum_weight a θ) := by
  obtain ⟨h1, -, h3⟩ := ha
  refine ⟨fun P hP => ⟨?_, ?_⟩, ?_, h3⟩
  · obtain ⟨hst, -⟩ := h1 P hP
    rintro ⟨α | α, τ⟩ <;> obtain ⟨hm, ⟨B, hB⟩, hmono, hz⟩ := hst (α, τ)
    · refine ⟨fun i => (hm i).min measurable_const, ⟨B, fun i μ => (min_le_left _ _).trans (hB i μ)⟩,
        fun i μ => min_le_min_right _ (hmono i μ), fun i hi => ?_⟩
      funext μ
      simp [galois_sum_weight, hz i hi]
    · refine ⟨fun i => (hm i).sub measurable_const, ⟨B, fun i μ => tsub_le_self.trans (hB i μ)⟩,
        fun i μ => tsub_le_tsub_right (hmono i μ) _, fun i hi => ?_⟩
      funext μ
      simp [galois_sum_weight, hz i hi]
  · obtain ⟨-, hb⟩ := h1 P hP
    rintro ⟨α | α, τ⟩ i μ
    · exact (NNReal.coe_le_coe.mpr (min_le_left _ _)).trans (hb (α, τ) i μ)
    · exact (NNReal.coe_le_coe.mpr tsub_le_self).trans (hb (α, τ) i μ)
  · have e : Fintype.card ((σ ⊕ σ) × (L ≃ₐ[ℚ] L)) = 2 * Fintype.card (σ × (L ≃ₐ[ℚ] L)) := by
      simp only [Fintype.card_prod, Fintype.card_sum]; ring
    rw [e]; push_cast; exact hσ

open Classical in
theorem prime_family_modulus_estimate {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} (hS : 1 ≤ S) (hω : w.GeneratedFunctionAlgebra ω) {n : ℕ} {σ : Type}
    [Fintype σ] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : prime_family_estimate ω S n a) {q : σ → ℕ}
    [∀ α, NeZero (q α)] (h_loc_3991 : ∀ α, ∀ P ∈ ω.S, (P : ℕ) ^ n ≤ q α)
    (h_loc_15676 : ∀ α, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ q α)
    {X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)} (hX : siegel_uniformization_1 fun o α => X α o) :
    w.SublatticeShiftAndTailConditions ω S n a (conjugate_coordinates w X) := by
  obtain ⟨hA, hcard, exh_100⟩ := ha
  have hV : ∀ α : σ × (L ≃ₐ[ℚ] L), Loc (conjugate_coordinates w X α) := fun α => by
    obtain ⟨I, hI⟩ := Loc.comp hX.1 fun v => v α.1
    exact ⟨I, fun o o' ho => by
      have h' : X α.1 o = X α.1 o' := hI ho
      show α.2 • exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (X α.1 o) = α.2 • exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (X α.1 o')
      rw [h']⟩
  refine ⟨hV, hcard, fun P hP => ⟨(hA P hP).1, (hA P hP).2, exh_100 P hP, ?_⟩⟩
  have hSp : P ∈ w.GermExpressionBound := hω (Finset.mem_coe.2 hP)
  set Q : ℕ := max ((P : ℕ) ^ n) ⌈(Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20⌉₊ with h_loc_22225
  have hPQ : (P : ℕ) ^ n ≤ Q := le_max_left _ _
  have hQ : ∀ α, Q ≤ q α := fun α => max_le (h_loc_3991 α P hP) (Nat.ceil_le.2 (h_loc_15676 α P hP))
  obtain ⟨E, hE⟩ := w.large_modulus_coordinate_estimate hSp n Q hPQ hQ X hX
  have h_ne_zero_368 : (0 : ℝ) < Q := by
    have : 0 < (P : ℕ) ^ n := pow_pos P.2.pos n
    exact_mod_cast lt_of_lt_of_le this hPQ
  have hceil : ⌈(Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20⌉₊ ≤ Q := le_max_right _ _
  have h_le_1278 : (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ Q :=
    (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  have hlo_101 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / Q ≤ local_component_lifting S := by
    rw [div_le_iff₀ h_ne_zero_368, com_125.local_component_lifting, inv_pow]
    have h_loc_6700 : (0 : ℝ) < S ^ 20 := by positivity
    push_cast
    calc (Fintype.card w.D : ℝ) * ((P : ℝ) ^ n)
        = (S ^ 20)⁻¹ * ((Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20) := by field_simp
      _ ≤ (S ^ 20)⁻¹ * Q := mul_le_mul_of_nonneg_left h_le_1278 (inv_nonneg.2 h_loc_6700.le)
  refine ⟨E, by convert hE.1, fun α => ?_⟩
  exact (hE.2 α.1 α.2).trans hlo_101

open Classical in
theorem prime_family_product_estimate {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : w.UltrafilterScale ω S G) {n : ℕ} {σ : Type}
    [Fintype σ] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : prime_family_estimate ω S n a)
    (hσ : 2 * (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) (θ : ℝ≥0) {q q' : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] (hq : w.EncodingSizeBounds ω S n q) (hq' : w.EncodingSizeBounds ω S n q') (hlo_172 : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α)
    (h_loc_15676 : ∀ α, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ q' α)
    {Z : characteristic_locus → (α : σ) → mem_of_coordinate_extension w.D (q α)} {X' : characteristic_locus → (α : σ) → mem_of_coordinate_extension w.D (q' α)} (h_loc_11117 : siegel_uniformization_1 (exi_114 Z X')) :
    w.SublatticeShiftAndTailConditions ω S n (galois_sum_weight a θ) (conjugate_coordinates w fun γ o => MatrixSplittingConditions.sum_observable Z X' γ o) := by
  have hS : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  have h_loc_6700 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS
  have h_loc_13464 : ∀ γ, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ Sum.elim q q' γ := by
    rintro (α | α) P hP
    · have h0 : (0 : ℝ) ≤ q' α := Nat.cast_nonneg _
      calc (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ q' α := h_loc_15676 α P hP
        _ = q' α * 1 := (mul_one _).symm
        _ ≤ q' α * S ^ 20 := mul_le_mul_of_nonneg_left h_loc_6700 h0
        _ ≤ q α := hlo_172 α
    · exact h_loc_15676 α P hP
  have h_loc_15316 : w.EncodingSizeBounds ω S n (Sum.elim q q') := fun γ => by
    cases γ with
    | inl α => exact hq α
    | inr α => exact hq' α
  have h_loc_3991 : ∀ γ, ∀ P ∈ ω.S, (P : ℕ) ^ n ≤ Sum.elim q q' γ := fun γ P hP => by
    have hf := (h_loc_15316 γ).2 P hP
    have hP0 : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.2 P.2.pos
    have h_mem_1963 := pow_pos hP0 n
    have h4 : ((P : ℕ) : ℝ) ^ n ≤ 4 * ((P : ℕ) : ℝ) ^ n * S ^ 20 := by
      calc ((P : ℕ) : ℝ) ^ n = ((P : ℕ) : ℝ) ^ n * 1 := (mul_one _).symm
        _ ≤ ((P : ℕ) : ℝ) ^ n * (4 * S ^ 20) := mul_le_mul_of_nonneg_left (by linarith) h_mem_1963.le
        _ = 4 * ((P : ℕ) : ℝ) ^ n * S ^ 20 := by ring
    have h5 : (((P : ℕ) ^ n : ℕ) : ℝ) ≤ ((Sum.elim q q' γ : ℕ) : ℝ) := by
      push_cast; exact h4.trans hf
    exact_mod_cast h5
  have hU : siegel_uniformization_1 fun o γ => MatrixSplittingConditions.sum_observable Z X' γ o := MatrixSplittingConditions.siegel_uniformization_joint_coordinates h_loc_11117
  convert prime_family_modulus_estimate (σ := σ ⊕ σ) (a := galois_sum_weight a θ) (q := Sum.elim q q')
    (X := fun γ o => MatrixSplittingConditions.sum_observable Z X' γ o) hS hreg.2.1 (prime_family_estimate_constant ha hσ θ) h_loc_3991 h_loc_13464 (by convert hU)

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.NumberFieldIntegration
