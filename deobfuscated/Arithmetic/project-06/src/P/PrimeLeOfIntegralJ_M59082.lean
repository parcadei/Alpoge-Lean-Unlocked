module
public import P.WeierstrassUniformizationPoint_M37826

@[expose] public section

namespace Corollaries_1

open Module NumberField IsDedekindDomain

theorem prime_le_of_integral_j (hS : prime_bound_of_scalar_torsion_action) {K : Type} [Field K] [NumberField K]
    (W : WeierstrassCurve K) (hΔ : W.Δ ≠ 0) {p : ℕ} (hp : p.Prime) (hj : IsIntegral ℤ (jInv_1 W))
    (h : scalar_galois_action_on_torsion_1 W p) : p ≤ 144 * finrank ℚ K + 1 := by
  have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K)
    (Ideal.span {(p : ℤ)})
  have hpQ : (p : 𝓞 K) ∈ Q := by
    have hmem : (p : ℤ) ∈ Q.under ℤ := by
      rw [← (Ideal.liesOver_iff _ _).mp hQP]
      exact Ideal.subset_span rfl
    simpa using hmem
  have h_ne_zero_368 : Q ≠ ⊥ := by
    rintro rfl
    exact hp.ne_zero (by exact_mod_cast (Ideal.mem_bot.mp hpQ))
  let v : HeightOneSpectrum (𝓞 K) := ⟨Q, hQ.isPrime, h_ne_zero_368⟩
  have wed_100 : v.valuation K (jInv_1 W) ≤ 1 := by
    have h_loc_17870 : ((⟨jInv_1 W, hj⟩ : 𝓞 K) : K) = jInv_1 W := rfl
    rw [← h_loc_17870]
    exact v.valuation_le_one (K := K) (⟨jInv_1 W, hj⟩ : 𝓞 K)
  exact hS K W p v hΔ hp hpQ wed_100 h

end Corollaries_1
