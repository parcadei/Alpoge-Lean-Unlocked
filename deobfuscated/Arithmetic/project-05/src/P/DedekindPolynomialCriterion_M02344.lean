module
public import P.IdealHeightCondition_M76318

@[expose] public section

namespace Corollaries_1.power_nonresonance

private lemma prime_square_not_dvd_eval_of_height_lt (F : MvPolynomial (Fin 0) ℤ) (hF : F ≠ 0) (H : ℕ)
    (hH : ∀ s, |F.coeff s| ≤ (H : ℤ)) (x : Fin 0 → ℤ) (p : ℕ) (hp : p.Prime) (h_loc_12330 : H < p) :
    ¬ (p : ℤ) ^ 2 ∣ MvPolynomial.eval x F := by
  intro hdvd
  have h_mem_2065 : F = MvPolynomial.C (F.coeff 0) := MvPolynomial.eq_C_of_isEmpty F
  have hc : F.coeff 0 ≠ 0 := by
    intro h0
    exact hF (by rw [h_mem_2065, h0, map_zero])
  rw [h_mem_2065, MvPolynomial.eval_C] at hdvd
  have hle : ((p : ℤ) ^ 2).natAbs ≤ (F.coeff 0).natAbs := Int.natAbs_le_of_dvd_ne_zero hdvd hc
  have h_mem_1800 : (F.coeff 0).natAbs ≤ H := by
    have := hH 0
    rw [Int.abs_eq_natAbs] at this
    omega
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hpp : p ≤ p ^ 2 := by nlinarith
  rw [Int.natAbs_pow, Int.natAbs_natCast] at hle
  omega

theorem dedekind_polynomial_criterion_1 : radical_height_condition := by
  classical
  intro C F hF e H hsize a b X _ lo hi _
  have hF0 : F ≠ 0 := by
    rintro rfl
    simp at hF
  have h_loc_18314 : integer_pair_poly_bound F (recursive_elimination_bound 0 e H a b) lo hi = 0 := by
    unfold integer_pair_poly_bound
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro x - ⟨p, hp, hpz, hdvd⟩
    exact prime_square_not_dvd_eval_of_height_lt F hF0 H hsize.2 x p hp (by simpa [recursive_elimination_bound] using hpz) hdvd
  rw [h_loc_18314, Nat.cast_zero]
  positivity

end Corollaries_1.power_nonresonance

end
