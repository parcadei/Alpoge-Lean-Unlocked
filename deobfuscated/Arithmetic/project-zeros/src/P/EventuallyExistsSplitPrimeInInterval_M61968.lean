module

public import P.GaloisPrimeWeightEqOneOfPos_M11976
public import P.PrimeAndExponentLeFloor_M90014
public import P.GaloisPrimeWeightNonneg_M35463

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.GaloisIntegers

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem eventually_exists_split_prime_in_interval (hC : is_admissible_shift (galois_prime_weight L)) : ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    ∃ q₀ : ℕ, q₀.Prime ∧ galois_prime_weight L 1 q₀ = 1 ∧ X ≤ q₀ ∧ (q₀ : ℝ) ≤ 2 * X := by
  obtain ⟨C, hC'⟩ := hC 0
  obtain ⟨X₀, h_le_5730⟩ := eventually_prime_error_lt_div (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) C
    (by exact_mod_cast Fintype.card_pos)
  refine ⟨X₀, fun X hX => ?_⟩
  obtain ⟨hX1, hlt⟩ := h_le_5730 X hX
  by_contra eva_108
  push_neg at eva_108
  have H : ∀ p : ℕ, p.Prime → X ≤ p → (p : ℝ) ≤ 2 * X → galois_prime_weight L 1 p = 0 := by
    intro p hp h_le_8709 hp2
    by_contra h0
    have hpos : 0 < galois_prime_weight L 1 p := lt_of_le_of_ne (galois_prime_weight_nonneg 1 p) (Ne.symm h0)
    have h1 := galois_prime_weight_eq_one_of_pos hpos
    have h2 := eva_108 p hp h1 h_le_8709
    linarith
  have height_linear_forms_le := shift_profile_dyadic_increment_le (galois_prime_weight L) (fun c p => galois_prime_weight_nonneg c p)
    (fun c p => galois_prime_weight_le_one_1 c p) hX1 H
  have h2 := hC' 1 (2 * X) (by linarith)
  have h1 := hC' 1 X hX1
  rw [abs_le] at h2 h1
  have e : 2 * X / (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = 2 * (X / Fintype.card (L ≃ₐ[ℚ] L)) := by ring
  linarith [h2.1, h1.2]

end ExtendedRiemannHypothesis_1.GaloisIntegers
