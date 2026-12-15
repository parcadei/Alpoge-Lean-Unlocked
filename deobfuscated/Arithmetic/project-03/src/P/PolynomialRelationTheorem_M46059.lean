module
public import P.ValuativeRankOneBounds_M72248

@[expose] public section

namespace w_arith.AbelianHeights_1

open MvPolynomial

theorem polynomial_relation_theorem : intermediate_field_chart_bound := by
  intro n I hI
  let M : Submonoid (MvPolynomial (Fin n) ℤ) :=
    (nonZeroDivisors ℤ).map (C : ℤ →+* MvPolynomial (Fin n) ℤ)
  have hdisj : Disjoint (I : Set (MvPolynomial (Fin n) ℤ)) M := by
    rw [Set.disjoint_left]
    intro x hx h_loc_19113
    obtain ⟨c, hc, rfl⟩ := Submonoid.mem_map.mp h_loc_19113
    exact nonZeroDivisors.ne_zero hc (hI c hx)
  obtain ⟨Q, hQ, hIQ, h_le_1633⟩ := Ideal.exists_le_prime_disjoint I M hdisj
  obtain ⟨P, hP, hPQ⟩ := Ideal.exists_minimalPrimes_le (J := Q) hIQ
  refine ⟨P, hP, fun c hc => ?_⟩
  by_contra h
  exact Set.disjoint_left.mp h_le_1633 (hPQ hc)
    (Submonoid.mem_map.mpr ⟨c, mem_nonZeroDivisors_of_ne_zero h, rfl⟩)

end w_arith.AbelianHeights_1
