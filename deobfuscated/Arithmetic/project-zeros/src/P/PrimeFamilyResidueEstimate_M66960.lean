module

public import P.PadicPointProximity_M70871
public import P.BaseChangeCompatibility_M95510
public import P.NonnegativeFamilyBoundZero_M75994
public import P.FiniteUnionLeSum_M19182

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.NumberFieldVolume_3

open com_125 com_125.Field com_125.Field.Quantitative_1 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.DiscreteScaleBounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem prime_family_residue_estimate {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} (hS : 1 ≤ S) (hω : w.GeneratedFunctionAlgebra ω) {n : ℕ} {σ : Type}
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
theorem prime_family_estimate_of_le {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : w.UltrafilterScale ω S G) {n : ℕ} {σ : Type}
    [Fintype σ] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : prime_family_estimate ω S n a) {c : ℝ≥0}
    (hc : (c : ℝ) ≤ S) (hca : prime_family_estimate ω S n (c • a)) {q : σ → ℕ} [∀ α, NeZero (q α)] (hq : w.EncodingSizeBounds ω S n q)
    (h_loc_15676 : ∀ α, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ q α)
    {B e : ℝ} (hB : B ≤ G) (he : e ≤ 1) (hce : c * e ≤ 1) (h : prime_weight_family_condition w ω S n a q B e) :
    prime_weight_family_condition w ω S n (c • a) q (c * B) (c * e + 1 / S) := by
  have hS : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  have h_loc_3991 : ∀ α, ∀ P ∈ ω.S, (P : ℕ) ^ n ≤ q α := fun α P hP => by
    have h_loc_15316 := (hq α).2 P hP
    have hP0 : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.2 P.2.pos
    have h_mem_1963 := pow_pos hP0 n
    have h_loc_6700 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS
    have : ((P : ℕ) : ℝ) ^ n ≤ q α := by push_cast; nlinarith
    exact_mod_cast this
  intro X hX
  exact FlatUltrafilterModel.prime_weight_estimate_1.smul hreg (prime_family_residue_estimate hS hreg.2.1 ha h_loc_3991 h_loc_15676 hX) hc (prime_family_residue_estimate hS hreg.2.1 hca h_loc_3991 h_loc_15676 hX)
    hB he hce (h X hX)

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.NumberFieldVolume_3
