module

public import P.PadicPointProximity_M70871
public import P.ExistsLocalSectionRefinement_M48592
public import P.BaseChangeCompatibility_M95510
public import P.EvalWeightedHomogeneousScale_M55214
public import P.LinearFunctionalBoundOfThresholds_M47838
public import P.ExistsIntegralReindexing_M40210

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.NumberFieldVolume_3

open ExtendedRiemannHypothesis_1.DiscreteScaleBounds

open com_125 com_125.Field com_125.Field.Quantitative_1 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem prime_weight_family_congr {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    {a b : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {B e : ℝ}
    (h : prime_weight_family_condition w ω S n a q B e) (hab : ∀ P ∈ ω.S, a P = b P) : prime_weight_family_condition w ω S n b q B e := by
  intro X hX
  obtain ⟨y, f, hy, hf, hfe, hd⟩ := h X hX
  exact ⟨y, f, hy, hf, hfe, fun P hP E hE => by rw [← hab P hP]; exact hd P hP E hE⟩

open Classical in
theorem prime_weight_family_mono {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : prime_weight_family_condition w ω S n a q B e) (hB : B ≤ B') (he : e ≤ e') : prime_weight_family_condition w ω S n a q B' e' :=
  fun X hX => (h X hX).mono hB he

open Classical in
theorem prime_weight_family_change_modulus {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {q q' : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] {B e : ℝ} (h : prime_weight_family_condition w ω S n a q B e) (hq : ∀ α, q α = q' α) :
    prime_weight_family_condition w ω S n a q' B e := by
  obtain rfl : q = q' := funext hq
  exact h

open Classical in
theorem prime_family_estimate_reindex {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ} {σ σ' : Type} [Fintype σ]
    [Fintype σ'] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hst : prime_family_estimate ω S n a) {q' : σ' → ℕ}
    [∀ α, NeZero (q' α)] (eqv : σ ≃ σ') {B e : ℝ} (h : prime_weight_family_condition w ω S n a (fun α => q' (eqv α)) B e) :
    prime_weight_family_condition w ω S n (fun P i => a P (eqv.symm i.1, i.2)) q' B e := by
  intro X hX
  have hX' : siegel_uniformization_1 fun o α => X (eqv α) o := by
    have := FiniteMeasureModels.siegel_uniformization_comp_equiv hX (Equiv.piCongrLeft (fun α => mem_of_coordinate_extension w.D (q' α)) eqv).symm
    convert this using 2
    funext α
    simp
  have h1 := (h (fun α => X (eqv α)) hX').exists_integral_reindexing hst (eqv.prodCongr (Equiv.refl (L ≃ₐ[ℚ] L)))
  have key : ∀ α₁ α₂ : σ', α₁ = α₂ → w.conjugate_integer_family 1 (X α₁) = w.conjugate_integer_family 1 (X α₂) := by
    rintro _ _ rfl
    rfl
  have h2 : conjugate_coordinates w (fun α => X (eqv α)) ∘ (eqv.prodCongr (Equiv.refl (L ≃ₐ[ℚ] L))).symm = conjugate_coordinates w X := by
    funext i o
    show i.2 • w.conjugate_integer_family 1 (X (eqv (eqv.symm i.1))) o = i.2 • w.conjugate_integer_family 1 (X i.1) o
    rw [key _ _ (eqv.apply_symm_apply i.1)]
  rw [h2] at h1
  exact h1

theorem prime_family_estimate_constant {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ} {ν : Type} [Fintype ν]
    {A : Nat.Primes → ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hA : prime_family_estimate ω S n A)
    (hcard : 2 * (Fintype.card (ν × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) (θ : ℝ≥0) :
    prime_family_estimate ω S n fun P (i : (ν ⊕ ν) × (L ≃ₐ[ℚ] L)) =>
      Sum.elim (fun α j μ => min (A P (α, i.2) j μ) θ) (fun α j μ => A P (α, i.2) j μ - θ) i.1 := by
  refine ⟨fun P hP => ⟨?_, ?_⟩, ?_, hA.2.2⟩
  · rintro ⟨α | α, τ⟩
    exacts [((hA.1 P hP).1 (α, τ)).nonnegative_bound_min θ, ((hA.1 P hP).1 (α, τ)).expansion_sub_const θ]
  · rintro ⟨α | α, τ⟩ m μ
    · exact (NNReal.coe_le_coe.2 (min_le_left _ _)).trans ((hA.1 P hP).2 (α, τ) m μ)
    · exact (NNReal.coe_le_coe.2 tsub_le_self).trans ((hA.1 P hP).2 (α, τ) m μ)
  · have : (Fintype.card ((ν ⊕ ν) × (L ≃ₐ[ℚ] L)) : ℝ) = 2 * Fintype.card (ν × (L ≃ₐ[ℚ] L)) := by
      simp only [Fintype.card_prod, Fintype.card_sum]
      push_cast
      ring
    rw [this]
    exact hcard

def exists_balanced_sum_decomposition (σ : Type) (r : ℕ) : (σ × Fin (2 ^ r)) ⊕ (σ × Fin (2 ^ r)) ≃ σ × Fin (2 ^ (r + 1)) :=
  (Equiv.prodSumDistrib σ (Fin (2 ^ r)) (Fin (2 ^ r))).symm.trans
    (Equiv.prodCongr (Equiv.refl σ) (dyadic_sum_equiv r))

theorem balanced_sum_equiv_inl (σ : Type) (r : ℕ) (α : σ) (j : Fin (2 ^ r)) :
    exists_balanced_sum_decomposition σ r (Sum.inl (α, j)) = (α, dyadic_sum_equiv r (Sum.inl j)) := by
  simp [exists_balanced_sum_decomposition]

theorem balanced_sum_equiv_inr (σ : Type) (r : ℕ) (α : σ) (j : Fin (2 ^ r)) :
    exists_balanced_sum_decomposition σ r (Sum.inr (α, j)) = (α, dyadic_sum_equiv r (Sum.inr j)) := by
  simp [exists_balanced_sum_decomposition]

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.NumberFieldVolume_3
