module
public import P.LocalizedPolynomialAdjoinRoot_M80466

@[expose] public section

namespace w_arith.AbelianHeights_1.valuation_level_condition

open MvPolynomial

private theorem derivation_mv_polynomial_aeval {R K : Type} [CommRing R] [CommRing K] [Algebra R K]
    (D : Derivation R K K) (x : Fin 2 → K) (f : MvPolynomial (Fin 2) ℤ) :
    D (aeval x f) = ∑ i, aeval x (pderiv i f) * D (x i) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg, add_mul, Finset.sum_add_distrib]
  | mul_X f i hf =>
    rw [map_mul, Derivation.leibniz, hf]
    fin_cases i <;> simp [Fin.sum_univ_two, pderiv_X] <;> ring

private theorem pderiv_local_section_difference {p : ℕ} (hp : p.Prime) (i : Fin 2) :
    pderiv i (compare_local_sections p (X 0) (X 1) : MvPolynomial (Fin 2) ℤ) =
      (X 0 + X 1) ^ (p - 1) - X i ^ (p - 1) := by
  have h := congrArg (pderiv i) (add_pow_prime_with_correction hp (X 0 : MvPolynomial (Fin 2) ℤ) (X 1))
  have hp0 : (p : MvPolynomial (Fin 2) ℤ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  refine mul_left_cancel₀ hp0 ?_
  fin_cases i <;> simp [pderiv_X, Derivation.leibniz] at h <;>
    simp only [Fin.zero_eta, Fin.mk_one] <;> linear_combination -h

theorem derivation_compare_local_sections : derivation_compare_local_sections_1 := by
  intro p hp R K _ _ _ D a b
  have h := map_compare_local_sections (p := p) (aeval ![a, b] : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] K).toRingHom
    (X 0) (X 1)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h
  rw [← h, derivation_mv_polynomial_aeval, Fin.sum_univ_two, pderiv_local_section_difference hp, pderiv_local_section_difference hp]
  simp
  ring

end w_arith.AbelianHeights_1.valuation_level_condition
