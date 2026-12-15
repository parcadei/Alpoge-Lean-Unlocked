module
public import P.DistLeOfRareResidueError_M33057
public import P.EventuallyAndOfFieldExtensions_M51302

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace GaloisClosure

private theorem card_domain_pos (w : FlatUltrafilterModel L) : (0 : ℝ) < Fintype.card w.D := by
  have h := Module.finrank_eq_card_basis w.b
  have h0 : 0 < Module.finrank ℚ L := Module.finrank_pos
  rw [h] at h0
  exact_mod_cast h0

private theorem exceptional_prime_card_bound (w : FlatUltrafilterModel L) {ω : indexed_polynomial_family_parameter_condition} (hω : w.GeneratedFunctionAlgebra ω) (f : PadicComplexValuation L → ℝ) (hf : ∀ q, 0 ≤ f q)
    {B K : ℝ} (hK : 0 < K) (hB : ∀ T : Finset (PadicComplexValuation L), ∑ q ∈ T, f q * w.log_place_weight q ≤ B) :
    ω.hol_101 ((Fintype.card w.D : ℝ) * B / (K * ω.Λ)) fun P => ∀ hP : P ∈ w.GermExpressionBound, f (w.pair_of_node_eq_some P hP) < K := by
  classical
  set g : Nat.Primes → ℝ := fun P => if hP : P ∈ w.GermExpressionBound then f (w.pair_of_node_eq_some P hP) else 0 with hg
  have hg0 : ∀ P, 0 ≤ g P := by
    intro P
    simp only [hg]
    split_ifs
    · exact hf _
    · exact le_rfl
  have hd := card_domain_pos w
  have hT := hB (ω.S.attach.image fun P => w.pair_of_node_eq_some P.1 (hω P.2))
  rw [Finset.sum_image (by
    intro P _ Q _ hPQ
    exact Subtype.ext (congrArg (fun q : PadicComplexValuation L => q.1.P) hPQ))] at hT
  have key : ∑ P ∈ ω.S.attach, g P * Real.log P =
      (Fintype.card w.D : ℝ) * ∑ P ∈ ω.S.attach, f (w.pair_of_node_eq_some P.1 (hω P.2)) * w.log_place_weight (w.pair_of_node_eq_some P.1 (hω P.2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    simp only [hg, dif_pos (hω P.2), com_125.Field.Ext.log_place_weight, FlatUltrafilterModel.pair_of_node_eq_some]
    field_simp
  have hsum : ∑ P ∈ ω.S, g P * Real.log P ≤ (Fintype.card w.D : ℝ) * B := by
    calc ∑ P ∈ ω.S, g P * Real.log P = ∑ P ∈ ω.S.attach, g P * Real.log P :=
          (Finset.sum_attach ω.S (fun P => g P * Real.log P)).symm
      _ = _ := key
      _ ≤ _ := mul_le_mul_of_nonneg_left hT hd.le
  refine indexed_polynomial_family_parameter_condition.hol_101.mono ω (indexed_polynomial_family_parameter_condition.weighted_markov_bound ω g hg0 hK hsum) le_rfl ?_
  intro P _ h hP
  simpa [hg, dif_pos hP] using h

private theorem log_max_one_nat (n : ℕ) : Real.log ((max n 1 : ℕ) : ℝ) = Real.log (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp
  · rw [max_eq_left h]

private theorem house_int_cast_le {x : ℤ} {H : ℕ} (hx : |x| ≤ (H : ℤ)) :
    NumberField.house (((x : 𝓞 L)) : L) ≤ (H : ℝ) := by
  have hc : (((x : 𝓞 L)) : L) = (x : L) := by push_cast; rfl
  rw [hc, NumberField.house_intCast]
  exact_mod_cast hx

end GaloisClosure

open GaloisClosure in
theorem finite_model_error_le (w : FlatUltrafilterModel L) (ω : indexed_polynomial_family_parameter_condition) (hω : w.GeneratedFunctionAlgebra ω) {k : ℕ} (E : w.IntegralUnimodularLifts k) (Q : ℕ) {M : ℝ}
    (hM : w.unimodular_lift_bound_1 w.extension_set_of_finset E (Q + k) ≤ M) :
    ω.hol_101 (((k : ℝ) + 1) * ((Fintype.card w.D : ℝ) * (4 * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) * M) / ω.Λ)) fun P =>
      ∀ hP : P ∈ w.GermExpressionBound, ∀ E' : weighted_atlas_transform.Data_1 (w.A.res P).M k, E.IsValuationRingSpecialization (w.pair_of_node_eq_some P hP) E' →
        dist (w.dist_le_of_rare_residue_error P ((E.h w.W.mass).exi_113 (((Q : ℤ) : L), ((1 : ℤ) : L))))
            ((E'.h (w.A.res P).mass).exi_113 (((Q : ℤ) : prime_field_alg_closure P), ((1 : ℤ) : prime_field_alg_closure P))) ≤ 1 ∧
        ∀ v : Fin k, dist (w.dist_le_of_rare_residue_error P ((E.h w.W.mass).exi_113 ((-((v : ℕ) : ℤ) : L), ((1 : ℤ) : L))))
            ((E'.h (w.A.res P).mass).exi_113 ((-((v : ℕ) : ℤ) : prime_field_alg_closure P), ((1 : ℤ) : prime_field_alg_closure P))) ≤ 1 := by
  classical
  have h_loc_4634 : (0 : ℝ) ≤ (E.arithmetic_compatibility_of_three_comparisons : ℝ) := Nat.cast_nonneg _
  set K : ℝ := 1 / (4 * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1)) with h_loc_10744
  have h_loc_13761 : 0 < K := by rw [h_loc_10744]; positivity
  set Hp : ℕ := max (Q + k) 1 with hHp
  have h_loc_15571 : 1 ≤ Hp := le_max_right _ _
  have hMb : w.unimodular_lift_bound_1 w.extension_set_of_finset E Hp ≤ M := by
    have he : w.unimodular_lift_bound_1 w.extension_set_of_finset E Hp = w.unimodular_lift_bound_1 w.extension_set_of_finset E (Q + k) := by
      simp only [hHp, MaskedCoefficientBounds.unimodular_lift_bound_1, log_max_one_nat]
    rw [he]
    exact hM
  let pt : Option (Fin k) → ℤ := fun o => match o with
    | none => (Q : ℤ)
    | some v => -((v : ℕ) : ℤ)
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ o, |pt o| ≤ (Hp : ℤ) := by
    intro o
    have h1 : ((Q + k : ℕ) : ℤ) ≤ (Hp : ℤ) := by exact_mod_cast le_max_left (Q + k) 1
    cases o with
    | none =>
      simp only [pt, Nat.abs_cast]
      push_cast at h1
      omega
    | some v =>
      simp only [pt, abs_neg, Nat.abs_cast]
      have wed_100 := v.isLt
      push_cast at h1
      omega
  have h1 : |(1 : ℤ)| ≤ (Hp : ℤ) := by rw [abs_one]; exact_mod_cast h_loc_15571
  have key : ∀ o : Option (Fin k), ω.hol_101 ((Fintype.card w.D : ℝ) * (4 * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) * M) / ω.Λ) fun P =>
      ∀ hP : P ∈ w.GermExpressionBound, ∀ E' : weighted_atlas_transform.Data_1 (w.A.res P).M k, E.IsValuationRingSpecialization (w.pair_of_node_eq_some P hP) E' →
        dist (w.dist_le_of_rare_residue_error P ((E.h w.W.mass).exi_113 (((pt o : ℤ) : L), ((1 : ℤ) : L))))
          ((E'.h (w.A.res P).mass).exi_113 (((pt o : ℤ) : prime_field_alg_closure P), ((1 : ℤ) : prime_field_alg_closure P))) ≤ 1 := by
    intro o
    have hp0 : ((((pt o : ℤ) : 𝓞 L)), (((1 : ℤ) : 𝓞 L))) ≠ 0 := by
      intro h
      have h2 := congrArg Prod.snd h
      simp at h2
    obtain ⟨-, -, err, h_loc_20242, h_arg_10701, hdist⟩ := w.radial_contraction.node E ((((pt o : ℤ) : 𝓞 L)), (((1 : ℤ) : 𝓞 L))) Hp hp0
      h_loc_15571 (house_int_cast_le (exists_ad_nilpotent_eigenvector_of_row_pairings o)) (house_int_cast_le h1)
    have hm := exceptional_prime_card_bound w hω err h_loc_20242 h_loc_13761 fun T => (h_arg_10701 T).trans hMb
    refine indexed_polynomial_family_parameter_condition.hol_101.mono ω hm (le_of_eq ?_) ?_
    · rw [h_loc_10744]
      have hΛ : ω.Λ ≠ 0 := ne_of_gt ω.lambda_pos
      have h4 : (4 * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1)) ≠ 0 := by positivity
      field_simp
    · intro P _ hP hSp E' hle_121
      have eva_108 : ((w.pair_of_node_eq_some P hSp).1.ι (((pt o : ℤ) : 𝓞 L)), (w.pair_of_node_eq_some P hSp).1.ι (((1 : ℤ) : 𝓞 L))) ≠ 0 := by
        intro h
        have h2 := congrArg Prod.snd h
        simp at h2
      have h2 := hdist (w.pair_of_node_eq_some P hSp) E' hle_121 eva_108
      have hc1 : (((pt o : ℤ) : 𝓞 L) : L) = ((pt o : ℤ) : L) := by push_cast; rfl
      have nor_101 : (((1 : ℤ) : 𝓞 L) : L) = ((1 : ℤ) : L) := by push_cast; rfl
      have hi1 : (w.pair_of_node_eq_some P hSp).1.ι (((pt o : ℤ) : 𝓞 L)) = ((pt o : ℤ) : prime_field_alg_closure P) := map_intCast _ _
      have norm_inv_two_mul_i_le_one : (w.pair_of_node_eq_some P hSp).1.ι (((1 : ℤ) : 𝓞 L)) = ((1 : ℤ) : prime_field_alg_closure P) := map_intCast _ _
      dsimp only at h2
      rw [hc1, nor_101, hi1, norm_inv_two_mul_i_le_one] at h2
      have h_loc_10644 : w.dist_le_of_rare_residue_error P ((E.h w.W.mass).exi_113 (((pt o : ℤ) : L), ((1 : ℤ) : L))) =
          w.map_105 (w.pair_of_node_eq_some P hSp) (E.exi_107.exi_113 (((pt o : ℤ) : L), ((1 : ℤ) : L))) := by
        simp only [FlatUltrafilterModel.dist_le_of_rare_residue_error, dif_pos hSp]
        rfl
      rw [h_loc_10644]
      have hlt : 4 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) * err (w.pair_of_node_eq_some P hSp) < 1 := by
        have hP' := hP hSp
        have h_loc_21736 : 4 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) * err (w.pair_of_node_eq_some P hSp) ≤ 4 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) * K :=
          mul_le_mul_of_nonneg_left hP'.le (by positivity)
        have h3 : 4 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) * K < 1 := by
          rw [h_loc_10744]
          have hpos : (0 : ℝ) < 4 * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) := by positivity
          rw [mul_one_div, div_lt_one hpos]
          linarith
        linarith
      have hsq : dist (w.map_105 (w.pair_of_node_eq_some P hSp) (E.exi_107.exi_113 (((pt o : ℤ) : L), ((1 : ℤ) : L))))
          ((E'.h (w.A.res P).mass).exi_113 (((pt o : ℤ) : prime_field_alg_closure P), ((1 : ℤ) : prime_field_alg_closure P))) ^ 2 ≤ 1 :=
        (lt_of_le_of_lt h2 hlt).le
      exact (pow_le_one_iff_of_nonneg dist_nonneg two_ne_zero).1 hsq
  have szp_100 := indexed_polynomial_family_parameter_condition.holds_outside_small_exception_finset ω (Finset.univ : Finset (Option (Fin k)))
    (fun _ => (Fintype.card w.D : ℝ) * (4 * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) * M) / ω.Λ) _ (fun o _ => key o)
  refine indexed_polynomial_family_parameter_condition.hol_101.mono ω szp_100 (le_of_eq ?_) ?_
  · simp [Finset.sum_const, Finset.card_univ, Fintype.card_option]
  · intro P _ hP hSp E' hle_121
    refine ⟨?_, fun v => ?_⟩
    · simpa [pt] using hP none (Finset.mem_univ _) hSp E' hle_121
    · simpa [pt] using hP (some v) (Finset.mem_univ _) hSp E' hle_121

end com_125.Field.Quantitative_1
