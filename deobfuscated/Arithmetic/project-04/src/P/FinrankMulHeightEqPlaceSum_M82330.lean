module
public import P.SumEmbeddingsEqSumInfinitePlaces_M96732
public import P.LogAbsNormPos_M13264

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module

theorem finrank_mul_height_eq_place_sum {L : Type} [Field L] [NumberField L] (x : L) :
    (finrank ℚ L : ℝ) * ht x =
      ∑ σ : L →+* ℂ, log⁺ ‖σ x‖ +
        ∑ᶠ v : HeightOneSpectrum (𝓞 L),
          max 0 (-(finite_place_order v x : ℝ)) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  have hd : (finrank ℚ L : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := L)).ne'
  rw [ht, mul_div_cancel₀ _ hd, NumberField.logHeight₁_eq, sum_embeddings_eq_sum_infinite_places_1,
    finsum_finite_places_eq_finsum_primes]
  simp only [log_plus_finite_place_eq_order_mul_log_norm]

end Corollaries_1
