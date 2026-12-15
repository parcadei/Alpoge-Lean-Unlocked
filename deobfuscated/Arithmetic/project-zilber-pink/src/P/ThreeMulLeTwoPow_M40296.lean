module
public import P.UltrafilterGaloisBounds_M67883
public import P.PrimeLeScale_M83041
public import P.SevenLeScale_M02033

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.FiltrationBreakpoints
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace Count_1

theorem three_mul_le_two_pow {d : ℕ} (hd : 4 ≤ d) : 3 * d ≤ 2 ^ d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ]; omega

theorem three_mul_le_of_two_pow_le {d : ℕ} {T : ℝ} (h2 : (2 : ℝ) ^ d ≤ T) (hT : 100 ≤ T) :
    3 * (d : ℝ) ≤ T := by
  rcases le_or_gt d 33 with hd | hd
  · have : (d : ℝ) ≤ 33 := by exact_mod_cast hd
    linarith
  · have h3 : ((3 * d : ℕ) : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) := by exact_mod_cast three_mul_le_two_pow (by omega)
    push_cast at h3
    linarith

end Count_1

theorem exists_rank_one_family_threshold : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA is_term_binary_apply : κ → ℕ) (S : κ → ValuativeRankOneBounds g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.scaled_measure_family sc (q α) (fun τ' => (conjugate_bound_family σ (g.rank_one_bounds_of_indices (iA α) (is_term_binary_apply α)) (S α) τ').concatenate_intervals))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)) (V : ∀ α, characteristic_locus → Θ α) (Ps : Finset (PadicComplexValuation L)) (s : κ → PadicComplexValuation L → ℝ),
      UltrafilterGaloisBounds w c sc g σ iA is_term_binary_apply S q X V Ps s →
    (Fintype.card (Ps × κ × Fin (2 * sc.n + 1)) : ℝ) ≤ sc.T ^ 4 ∧
      (Fintype.card (Ps × κ × Fin (2 * sc.n + 1)) : ℝ) *
        (2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1) ≤ sc.T ^ 8 := by
  refine ⟨0, ?_⟩
  intro c _ w sc g σ κ _ _ iA is_term_binary_apply S q _ J Θ _ _ _ X V Ps s h
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) ≤ sc.T := by linarith
  have hcard : (Fintype.card (Ps × κ × Fin (2 * sc.n + 1)) : ℝ) =
      (Ps.card : ℝ) * ((Fintype.card κ : ℝ) * (2 * (sc.n : ℝ) + 1)) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
    push_cast
    ring
  rcases Ps.eq_empty_or_nonempty with hPs | ⟨p, hp⟩
  · rw [hcard, hPs]
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
    exact ⟨by positivity, by positivity⟩
  set d : ℕ := Fintype.card w.D with h_arg_11332
  have transformed_vector_eigenvalue : (Module.finrank ℚ L : ℝ) = d := by exact_mod_cast Module.finrank_eq_card_basis w.b
  have hP : (Ps.card : ℝ) ≤ d * sc.T := by rw [← transformed_vector_eigenvalue]; exact h.card_places_le_finrank_mul_scale
  have hP1 : (1 : ℝ) ≤ Ps.card := by exact_mod_cast Finset.card_pos.mpr ⟨p, hp⟩
  have hk : (Fintype.card κ : ℝ) ≤ sc.T := h.card
  have hn : (sc.n : ℝ) ≤ sc.T := sc.scale_index_le
  have hm : 2 * (sc.n : ℝ) + 1 ≤ 3 * sc.T := by linarith
  have h_loc_17252 : (2 : ℝ) ^ d ≤ sc.T := by
    obtain ⟨-, -, h_le_7061, -⟩ := h.finite_place_sum_bound p hp
    have h2 : (2 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.two_le
    exact (pow_le_pow_left₀ (by norm_num) h2 d).trans h_le_7061
  have h_loc_16653 : 3 * (d : ℝ) ≤ sc.T := Count_1.three_mul_le_of_two_pow_le h_loc_17252 hT
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · rw [h0, Nat.cast_zero, zero_mul] at hP
      linarith
    · exact_mod_cast h0
  have h_loc_24193 : (d : ℝ) ≤ sc.T := by linarith
  have hA : (Fintype.card (Ps × κ × Fin (2 * sc.n + 1)) : ℝ) ≤ 3 * d * sc.T ^ 3 := by
    rw [hcard]
    calc (Ps.card : ℝ) * ((Fintype.card κ : ℝ) * (2 * (sc.n : ℝ) + 1))
        ≤ (d * sc.T) * (sc.T * (3 * sc.T)) :=
          mul_le_mul hP (mul_le_mul hk hm (by positivity) adj_101) (by positivity) (by positivity)
      _ = 3 * d * sc.T ^ 3 := by ring
  have analytic_geometry : (0 : ℝ) ≤ Fintype.card (Ps × κ × Fin (2 * sc.n + 1)) := Nat.cast_nonneg _
  refine ⟨?_, ?_⟩
  · calc (Fintype.card (Ps × κ × Fin (2 * sc.n + 1)) : ℝ) ≤ 3 * d * sc.T ^ 3 := hA
      _ ≤ sc.T * sc.T ^ 3 := by gcongr
      _ = sc.T ^ 4 := by ring
  · have hnl : (sc.n : ℝ) * Real.log sc.Y ≤ sc.T := sc.log_bound_eq
    have has_deriv_at_linear_mul_difference : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ exists_normalized_moment_derivative
    have h_loc_7500 : (1 : ℝ) ≤ (d : ℝ) ^ 2 * sc.T := one_le_mul_of_one_le_of_one_le has_deriv_at_linear_mul_difference (by linarith)
    have hmul : 2 * (d : ℝ) ^ 2 * ((sc.n : ℝ) * Real.log sc.Y) ≤ 2 * (d : ℝ) ^ 2 * sc.T :=
      mul_le_mul_of_nonneg_left hnl (by positivity)
    have int_109 : 2 * (d : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1 ≤ 3 * (d : ℝ) ^ 2 * sc.T := by
      have : 2 * (d : ℝ) ^ 2 * sc.n * Real.log sc.Y = 2 * (d : ℝ) ^ 2 * ((sc.n : ℝ) * Real.log sc.Y) := by ring
      linarith
    calc (Fintype.card (Ps × κ × Fin (2 * sc.n + 1)) : ℝ) * (2 * (d : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1)
        ≤ (Fintype.card (Ps × κ × Fin (2 * sc.n + 1)) : ℝ) * (3 * (d : ℝ) ^ 2 * sc.T) :=
          mul_le_mul_of_nonneg_left int_109 analytic_geometry
      _ ≤ (3 * d * sc.T ^ 3) * (3 * (d : ℝ) ^ 2 * sc.T) := mul_le_mul_of_nonneg_right hA (by positivity)
      _ = (3 * d) * (3 * d) * d * sc.T ^ 4 := by ring
      _ ≤ sc.T * sc.T * sc.T * sc.T ^ 4 := by gcongr
      _ = sc.T ^ 7 := by ring
      _ ≤ sc.T ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)

end com_125.Field.Quantitative_1.subspace_bound_condition.FiltrationBreakpoints
