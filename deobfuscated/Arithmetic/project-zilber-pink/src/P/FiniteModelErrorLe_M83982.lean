module
public import P.EventuallyAndOfFieldExtensions_M51302
public import P.EventuallyPrimeFinsetCondition_M01621

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

theorem finite_model_error_le (w : FlatUltrafilterModel) (ω : indexed_polynomial_family_parameter_condition) {k : ℕ} (E : DenseRationalPlaceSystem.IntegralUnimodularTuple w.A k) (Q : ℕ) {M : ℝ}
    (h_loc_2104 : w.d.unimodular_tuple_pair_height_weight 2000 E ((Q : ℤ), 1) ≤ M)
    (h_loc_24619 : ∀ v : Fin k, w.d.unimodular_tuple_pair_height_weight 2000 E (-((v : ℕ) : ℤ), 1) ≤ M) :
    ω.hol_101 (((k : ℝ) + 1) * (4 * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) * M / ω.Λ)) fun P =>
      ∀ E' : weighted_atlas_transform.Data_1 (w.A.res P).M k, E.IsValuationRingSpecialization P E' →
        dist (w.A.map_105 P ((E.h w.A.mass).exi_113 (eventually_bounded_family_relation_of_mem_adjoin ((Q : ℤ), 1))))
            ((E'.h (w.A.res P).mass).exi_113 (((Q : ℤ) : prime_field_alg_closure P), ((1 : ℤ) : prime_field_alg_closure P))) ≤ 1 ∧
        ∀ v : Fin k, dist (w.A.map_105 P ((E.h w.A.mass).exi_113 (eventually_bounded_family_relation_of_mem_adjoin (-((v : ℕ) : ℤ), 1))))
            ((E'.h (w.A.res P).mass).exi_113 (((-((v : ℕ) : ℤ) : ℤ) : prime_field_alg_closure P), ((1 : ℤ) : prime_field_alg_closure P))) ≤ 1 := by
  classical
  have h_loc_4634 : (0 : ℝ) ≤ (E.arithmetic_compatibility_of_three_comparisons : ℝ) := Nat.cast_nonneg _
  set K : ℝ := 1 / (4 * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1)) with h_loc_10744
  have h_loc_13761 : 0 < K := by rw [h_loc_10744]; positivity
  let pt : Option (Fin k) → ℤ × ℤ := fun o => match o with
    | none => ((Q : ℤ), 1)
    | some v => (-((v : ℕ) : ℤ), 1)
  have hM : ∀ o, w.d.unimodular_tuple_pair_height_weight 2000 E (pt o) ≤ M := by
    intro o
    cases o with
    | none => exact h_loc_2104
    | some v => exact h_loc_24619 v
  have key : ∀ o : Option (Fin k), ω.hol_101 (4 * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) * M / ω.Λ) fun P =>
      ∀ E' : weighted_atlas_transform.Data_1 (w.A.res P).M k, E.IsValuationRingSpecialization P E' →
        dist (w.A.map_105 P ((E.h w.A.mass).exi_113 (eventually_bounded_family_relation_of_mem_adjoin (pt o))))
          ((E'.h (w.A.res P).mass).exi_113 (((pt o).1 : prime_field_alg_closure P), ((pt o).2 : prime_field_alg_closure P))) ≤ 1 := by
    intro o
    have hcop : IsCoprime (pt o).1 (pt o).2 := by
      cases o <;> exact isCoprime_one_right
    obtain ⟨-, -, err, h_loc_20242, h_arg_10701, hdist⟩ := w.exists_bihomogeneous_coordinates.node E (pt o) hcop
    have hB : ∑ P ∈ ω.S, err P * Real.log P ≤ M := (h_arg_10701 ω.S).trans (hM o)
    have hm := indexed_polynomial_family_parameter_condition.weighted_markov_bound ω err h_loc_20242 h_loc_13761 hB
    refine indexed_polynomial_family_parameter_condition.hol_101.mono ω hm (le_of_eq ?_) ?_
    · rw [h_loc_10744]
      have hΛ : ω.Λ ≠ 0 := ne_of_gt ω.lambda_pos
      have h4 : (4 * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1)) ≠ 0 := by positivity
      field_simp
    · intro P _ hP E' hle_121
      have h2 := hdist P E' hle_121
      have hlt : 4 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) * err P < 1 := by
        have h1 : 4 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) * err P ≤ 4 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) * K :=
          mul_le_mul_of_nonneg_left hP.le (by positivity)
        have h3 : 4 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) * K < 1 := by
          rw [h_loc_10744]
          have hpos : (0 : ℝ) < 4 * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) := by positivity
          rw [mul_one_div, div_lt_one hpos]
          linarith
        linarith
      have hd := dist_nonneg (x := w.A.map_105 P ((E.h w.A.mass).exi_113 (eventually_bounded_family_relation_of_mem_adjoin (pt o))))
        (y := (E'.h (w.A.res P).mass).exi_113 (((pt o).1 : prime_field_alg_closure P), ((pt o).2 : prime_field_alg_closure P)))
      nlinarith
  have szp_100 := indexed_polynomial_family_parameter_condition.holds_outside_small_exception_finset ω (Finset.univ : Finset (Option (Fin k)))
    (fun _ => 4 * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) * M / ω.Λ) _ (fun o _ => key o)
  refine indexed_polynomial_family_parameter_condition.hol_101.mono ω szp_100 (le_of_eq ?_) ?_
  · simp [Finset.sum_const, Finset.card_univ, Fintype.card_option]
  · intro P _ hP E' hle_121
    refine ⟨?_, fun v => ?_⟩
    · simpa [pt] using hP none (Finset.mem_univ _) E' hle_121
    · simpa [pt] using hP (some v) (Finset.mem_univ _) E' hle_121

end com_125
