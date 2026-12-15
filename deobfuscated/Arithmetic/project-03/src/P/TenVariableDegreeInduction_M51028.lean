module
public import P.ExistsQuarticDuplicationMatrix_M46938
public import P.PlaceExtensionRelation_M82955
public import P.SumPlacesEqSumEmbeddings_M90872

@[expose] public section

noncomputable section
namespace Corollaries_1.SumProduct_1
open Finset Real NumberField IsDedekindDomain Module
open scoped Classical

theorem ten_variable_degree_induction : homogeneous_test_restricted_valuation_condition := by
  intro K K' _ _ _ _ φ S
  let _ : Algebra K' K := φ.toAlgebra
  have hφ : ∀ x, φ x = algebraMap K' K x := fun _ => rfl
  obtain ⟨u, e, f, he, hf, h_loc_11950, hnorm, hsurj, hsum⟩ := homogeneous_test_restricted_valuation_condition.NumberFieldFractionalIdeal.exists_uniform_prime_exponents K' K
  have exists_weighted_homogeneous_monic_relation : (finrank ℚ K : ℝ) = finrank K' K * finrank ℚ K' := by
    rw [← Module.finrank_mul_finrank ℚ K' K]; push_cast; ring
  have hd' : (0 : ℝ) < finrank ℚ K' := by exact_mod_cast Module.finrank_pos
  have hd : (0 : ℝ) < finrank K' K := by exact_mod_cast Module.finrank_pos
  have exh_100 : ∀ {L : Type} [Field L] [NumberField L] (p : HeightOneSpectrum (𝓞 L)), 0 ≤ log_residue_norm p :=
    fun p => Real.log_natCast_nonneg _
  refine ⟨fun x => ?_, S.image u, ?_, fun x => ?_, fun x hx hS p hp => ?_⟩
  · simp only [affineHeight_1, hφ, homogeneous_test_restricted_valuation_condition.NumberRingIdeal.log_height_algebra_map_eq_finrank_mul_4, exists_weighted_homogeneous_monic_relation]
    field_simp
  · have h1 : ∑ p ∈ S.image u, log_residue_norm p ≤ ∑ q ∈ S, log_residue_norm q := by
      refine (Finset.sum_image_le_of_nonneg fun p _ => exh_100 p).trans (Finset.sum_le_sum fun q _ => ?_)
      rw [hnorm q]
      have : (1 : ℝ) ≤ f q := by exact_mod_cast hf q
      nlinarith [exh_100 (u q)]
    have h0 : 0 ≤ ∑ p ∈ S.image u, log_residue_norm p := Finset.sum_nonneg fun p _ => exh_100 p
    rw [div_le_iff₀ hd']
    have : (1 : ℝ) ≤ finrank ℚ K' := by exact_mod_cast Module.finrank_pos
    nlinarith
  · set g : HeightOneSpectrum (𝓞 K') → ℝ := fun p => (max 0 (valuation_pow_degree_le_of_total_degree_le p x) : ℝ) * log_residue_norm p with hg
    have hg0 : ∀ p, 0 ≤ g p := fun p => mul_nonneg (le_max_left _ _) (exh_100 p)
    have h_loc_5629 : ∀ q ∈ S, (max 0 (valuation_pow_degree_le_of_total_degree_le q (φ x)) : ℝ) * log_residue_norm q = (e q * f q : ℕ) * g (u q) := by
      intro q _
      rw [hφ, h_loc_11950, hnorm]
      have hm : max 0 ((e q : ℝ) * valuation_pow_degree_le_of_total_degree_le (u q) x) = e q * max 0 (valuation_pow_degree_le_of_total_degree_le (u q) x : ℝ) := by
        rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg _), mul_zero]
      simp only [hg, Int.cast_mul, Int.cast_natCast, hm, Nat.cast_mul]
      ring
    have h_loc_3471 : ∑ q ∈ S, (max 0 (valuation_pow_degree_le_of_total_degree_le q (φ x)) : ℝ) * log_residue_norm q ≤
        finrank K' K * ∑ p ∈ S.image u, g p := by
      rw [Finset.sum_congr rfl h_loc_5629,
        ← Finset.sum_fiberwise_of_maps_to (g := u) (t := S.image u) (fun q hq => Finset.mem_image_of_mem u hq),
        Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ => ?_
      have hlo_133 : ∀ q ∈ S.filter (fun q => u q = p), ((e q * f q : ℕ) : ℝ) * g (u q) = (e q * f q : ℕ) * g p := by
        intro q hq; rw [(Finset.mem_filter.1 hq).2]
      rw [Finset.sum_congr rfl hlo_133, ← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (hg0 p)
      exact_mod_cast hsum p _ fun q hq => (Finset.mem_filter.1 hq).2
    rw [exists_weighted_homogeneous_monic_relation, div_le_div_iff₀ (by positivity) hd']
    calc (∑ q ∈ S, (max 0 (valuation_pow_degree_le_of_total_degree_le q (φ x)) : ℝ) * log_residue_norm q) * finrank ℚ K'
        ≤ (finrank K' K * ∑ p ∈ S.image u, g p) * finrank ℚ K' :=
          mul_le_mul_of_nonneg_right h_loc_3471 hd'.le
      _ = (∑ p ∈ S.image u, g p) * (finrank K' K * finrank ℚ K') := by ring
  · obtain ⟨q, rfl⟩ := hsurj p
    have hq : q ∉ S := fun h => hp (Finset.mem_image_of_mem u h)
    have := hS q hq
    rw [hφ, h_loc_11950] at this
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by exact_mod_cast (he q).ne')
    · exact h

end Corollaries_1.SumProduct_1
