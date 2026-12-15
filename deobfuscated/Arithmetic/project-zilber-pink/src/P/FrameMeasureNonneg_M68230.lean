module
public import P.CoordinateLiftMulVec_M39079

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal NumberField
namespace com_125.Field.Quantitative_1.GaloisMeasures_2
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {c : ℕ}
  {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
  {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458]
  {N : ℕ} [NeZero N] {Alg_100 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (Alg_100 γ)] (integer_index_set : NumberFieldScaleData w sc g c σ₀ σ₁ h_arg_11094 h_arg_10458 N Alg_100)

private theorem frame_measure_nonneg (A : characteristic_locus → Prop) : 0 ≤ thi_100 A := measureReal_nonneg

theorem conjugate_action_disagreement (P : Nat.Primes) (n : ℕ) {ε δ : ℝ} (v : ℤ)
    (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n)) (hE : w.prime_power_approximation_1 P n ε E integer_index_set.V)
    (hδ : thi_100 (fun o => w.conjugate_integer_family 1 (complex_vector_action integer_index_set v) o ≠ w.conjugate_integer_family 1 integer_index_set.X o + (v : 𝓞 L) * w.conjugate_integer_family 1 (integer_index_set.U (.inr integer_index_set.j)) o) ≤ δ) :
    w.prime_power_approximation_1 P n (2 * ε + δ) (shift_galois_coordinates integer_index_set E (v : ZMod ((P : ℕ) ^ n))) fun α => w.conjugate_integer_family 1 (coefficient_family_condition_1 integer_index_set v α) := by
  set s : ZMod ((P : ℕ) ^ n) := (v : ZMod ((P : ℕ) ^ n)) with hs
  let e : (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) ≃
      (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
    { toFun := fun f i => Option.elim i.1 (f i + s * f (some (.inr integer_index_set.j), i.2)) fun _ => f i
      invFun := fun f i => Option.elim i.1 (f i - s * f (some (.inr integer_index_set.j), i.2)) fun _ => f i
      left_inv := by
        intro f
        funext i
        rcases i with ⟨_ | γ, τ'⟩ <;> simp
      right_inv := by
        intro f
        funext i
        rcases i with ⟨_ | γ, τ'⟩ <;> simp }
  refine ⟨?_, ?_⟩
  · convert FiniteMeasureModels.siegel_uniformization_comp_equiv hE.1 e
    all_goals first | rfl | (classical exact inferInstance)
  · rintro (_ | γ) τ'
    · have hA := hE.2 none τ'
      have hB := hE.2 (some (.inr integer_index_set.j)) τ'
      have hsub : ∀ o, shift_galois_coordinates integer_index_set E s (none, τ') o ≠ w.pow_100 P n (τ' • w.conjugate_integer_family 1 (coefficient_family_condition_1 integer_index_set v none) o) →
          (E (none, τ') o ≠ w.pow_100 P n (τ' • integer_index_set.V none o) ∨
            E (some (.inr integer_index_set.j), τ') o ≠ w.pow_100 P n (τ' • integer_index_set.V (some (.inr integer_index_set.j)) o)) ∨
          w.conjugate_integer_family 1 (complex_vector_action integer_index_set v) o ≠ w.conjugate_integer_family 1 integer_index_set.X o + (v : 𝓞 L) * w.conjugate_integer_family 1 (integer_index_set.U (.inr integer_index_set.j)) o := by
        intro o h
        by_contra hc
        push_neg at hc
        obtain ⟨⟨h1, h2⟩, h3⟩ := hc
        apply h
        show E (none, τ') o + s * E (some (.inr integer_index_set.j), τ') o = w.pow_100 P n (τ' • w.conjugate_integer_family 1 (complex_vector_action integer_index_set v) o)
        have wed_100 : τ' • ((v : 𝓞 L)) = (v : 𝓞 L) := by
          first
            | (rw [← zsmul_one, smul_comm, smul_one])
            | simp
        rw [h3, h1, h2, smul_add, smul_mul', map_add, wed_100]
        congr 1
        rw [hs, ← zsmul_eq_mul, ← map_zsmul, zsmul_eq_mul]
        rfl
      have h_loc_1940 : 0 ≤ ε := le_trans (frame_measure_nonneg _) hA
      calc thi_100 (fun o => shift_galois_coordinates integer_index_set E s (none, τ') o ≠ w.pow_100 P n (τ' • w.conjugate_integer_family 1 (coefficient_family_condition_1 integer_index_set v none) o))
          ≤ thi_100 (fun o => (E (none, τ') o ≠ w.pow_100 P n (τ' • integer_index_set.V none o) ∨
              E (some (.inr integer_index_set.j), τ') o ≠ w.pow_100 P n (τ' • integer_index_set.V (some (.inr integer_index_set.j)) o)) ∨
              w.conjugate_integer_family 1 (complex_vector_action integer_index_set v) o ≠ w.conjugate_integer_family 1 integer_index_set.X o + (v : 𝓞 L) * w.conjugate_integer_family 1 (integer_index_set.U (.inr integer_index_set.j)) o) :=
            measureReal_mono (fun o h => hsub o h)
        _ ≤ thi_100 (fun o => E (none, τ') o ≠ w.pow_100 P n (τ' • integer_index_set.V none o)) +
              thi_100 (fun o => E (some (.inr integer_index_set.j), τ') o ≠ w.pow_100 P n (τ' • integer_index_set.V (some (.inr integer_index_set.j)) o)) +
              thi_100 (fun o => w.conjugate_integer_family 1 (complex_vector_action integer_index_set v) o ≠ w.conjugate_integer_family 1 integer_index_set.X o + (v : 𝓞 L) * w.conjugate_integer_family 1 (integer_index_set.U (.inr integer_index_set.j)) o) := by
            refine le_trans (measureReal_union_le _ _) ?_
            exact add_le_add (measureReal_union_le _ _) le_rfl
        _ ≤ 2 * ε + δ := by linarith
    · have hA := hE.2 (some γ) τ'
      have prime_bound_le : 0 ≤ δ := le_trans (frame_measure_nonneg _) hδ
      have h_loc_1940 : 0 ≤ ε := le_trans (frame_measure_nonneg _) hA
      have heq : (fun o => shift_galois_coordinates integer_index_set E s (some γ, τ') o ≠ w.pow_100 P n (τ' • w.conjugate_integer_family 1 (coefficient_family_condition_1 integer_index_set v (some γ)) o)) =
          fun o => E (some γ, τ') o ≠ w.pow_100 P n (τ' • integer_index_set.V (some γ) o) := rfl
      rw [heq]
      linarith

end com_125.Field.Quantitative_1.GaloisMeasures_2
