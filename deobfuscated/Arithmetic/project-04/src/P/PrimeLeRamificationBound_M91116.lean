module
public import P.PrimeSuccLeTwelveMulOrder_M79312
public import P.PrimeLeOfFixedCoordinates_M54890

@[expose] public section

namespace Corollaries_1

open IsDedekindDomain NumberField WeierstrassCurve Module

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
variable {p : ℕ} [Fact p.Prime] {v : HeightOneSpectrum (𝓞 F)} {P : HeightOneSpectrum (𝓞 L)}
  {u : L} {W : WeierstrassCurve L}
  {e : open Classical in (Fin 2 → ZMod p) →+ W.toAffine.Point} {ρ : Option (ZMod p) → F}

theorem prime_le_ramification_bound (hD : WeierstrassPrimeData p v P u W e ρ) :
    (p : ℤ) ≤ 24 * finite_place_order v (p : F) + 1 := by
  classical
  by_cases h : ∃ σ ∈ prime_stabilizer_1 F P, σ u = u ∧ ∃ c : ZMod p, c ≠ 0 ∧ c ≠ 1 ∧ c ≠ -1 ∧
      ∀ a, σ ((e a).xRep 0) = (e (c • a)).xRep 0
  · have h₁ := prime_succ_le_twelve_mul_order hD h
    have h₂ := hD.finite_place_order_pos_of_valuation_lt_one_1
    omega
  · refine prime_le_of_fixed_coordinates hD fun σ hσ hu a => ?_
    obtain ⟨c, hc0, hc⟩ := hD.scalar σ hσ hu
    rw [hc a]
    by_cases h1 : c = 1
    · rw [h1, one_smul]
    by_cases hm1 : c = -1
    · rw [hm1, neg_one_smul, map_neg, Affine.Point.xRep_neg]
    exact absurd ⟨σ, hσ, hu, c, hc0, h1, hm1, hc⟩ h

end Corollaries_1
