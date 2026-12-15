module
public import P.WeierstrassPOverlatticeSum_M53410
public import P.ExistsScaledPeriodPair_M58944

@[expose] public section

namespace Corollaries_1

private lemma weierstrass_p_of_lattice_eq {P Q : PeriodPair} (h : P.lattice = Q.lattice)
    (z : ℂ) : P.weierstrassP z = Q.weierstrassP z := by
  rw [PeriodPair.weierstrassP, PeriodPair.weierstrassP,
    ← (LinearEquiv.ofEq _ _ h).toEquiv.tsum_eq]
  rfl

private lemma deriv_weierstrass_p_of_lattice_eq {P Q : PeriodPair} (h : P.lattice = Q.lattice)
    (z : ℂ) : P.derivWeierstrassP z = Q.derivWeierstrassP z := by
  rw [PeriodPair.derivWeierstrassP, PeriodPair.derivWeierstrassP,
    ← (LinearEquiv.ofEq _ _ h).toEquiv.tsum_eq]
  rfl

theorem weierstrass_p_scaled_lattice_sum {L₁ L₂ L' : PeriodPair} {a : ℂ} (ha : a ≠ 0)
    (hL' : ∀ z, z ∈ L'.lattice ↔ a * z ∈ L₂.lattice) {s : Finset ℂ} (hs : period_representatives L₁ L' s)
    (z : ℂ) :
    L₂.weierstrassP (a * z) = a⁻¹ ^ 2 *
        (L₁.weierstrassP z + ∑ t ∈ s, (L₁.weierstrassP (z - t) - L₁.weierstrassP t)) ∧
      L₂.derivWeierstrassP (a * z) =
        a⁻¹ ^ 3 * (L₁.derivWeierstrassP z + ∑ t ∈ s, L₁.derivWeierstrassP (z - t)) := by
  obtain ⟨L₀, h_lt_952, -, -, hP⟩ := exists_scaled_period_pair L₂ ha
  have h_loc_3002 : L₀.lattice = L'.lattice := by
    ext w
    rw [h_lt_952, hL']
  obtain ⟨h₁, h₂⟩ := hP z
  constructor
  · rw [← weierstrass_p_overlattice_sum hs z, ← weierstrass_p_of_lattice_eq h_loc_3002, h₁, ← mul_assoc,
      ← mul_pow, inv_mul_cancel₀ ha, one_pow, one_mul]
  · rw [← deriv_weierstrass_p_coset_sum hs z, ← deriv_weierstrass_p_of_lattice_eq h_loc_3002, h₂,
      ← mul_assoc, ← mul_pow, inv_mul_cancel₀ ha, one_pow, one_mul]

end Corollaries_1
