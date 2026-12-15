module
public import P.ArithmeticComparisonCondition_M18146

@[expose] public section

namespace Corollaries_1

private theorem conductor_eq_prod_prime_factors_of_coprime (W : WeierstrassCurve ℤ)
    (h : IsCoprime W.Δ W.c₄) : weierstrass_conductor_1 W = ∏ q ∈ W.Δ.natAbs.primeFactors, q := by
  unfold weierstrass_conductor_1 integer_pair_size
  refine Finset.prod_congr rfl fun q hq => ?_
  obtain ⟨hprime, hdvd, -⟩ := Nat.mem_primeFactors.mp hq
  have hnot : ¬ (q : ℤ) ∣ W.c₄ := fun hc => by
    have hunit : IsUnit (q : ℤ) := h.isUnit_of_dvd' (Int.natCast_dvd.mpr hdvd) hc
    have bounded_field_representation_one : q = 1 := by simpa using Int.isUnit_iff_natAbs_eq.mp hunit
    exact hprime.one_lt.ne' bounded_field_representation_one
  simp [hnot]

theorem weierstrass_conductor_formula : conductor_factorization_condition := by
  intro h_arg_10509 K hK h_loc_4785 W p hΔ hcop hN hp h_le_6195
  have h_exists_120 : 3 ^ 350 * K ^ 7 ≤ weierstrass_conductor_1 W := by
    rwa [conductor_eq_prod_prime_factors_of_coprime W hcop]
  obtain ⟨e, ⟨hinj, hrange⟩, h_loc_19729⟩ := h_arg_10509.2 K hK h_loc_4785 W p hΔ hcop h_exists_120 hp h_le_6195
  refine ⟨e, hinj, hrange, fun g => ?_⟩
  obtain ⟨σ, hσ⟩ := h_loc_19729 g
  refine ⟨σ.toRingEquiv, fun v => ?_⟩
  rw [← hσ v]
  rfl

end Corollaries_1
