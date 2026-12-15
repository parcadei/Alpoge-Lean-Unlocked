import P.PlaceAeval_M22077
import P.HolomorphicDivisorDegree_M59871

namespace w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle.PolynomialGenerators

open w_arith.IntermediateFieldIndependence_2

theorem ne_constant_of_negative_order {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
    (hL : Bou_101) (P : Place_1 k F) {t : F} (ht : P.valuation_pow_degree_le_of_total_degree_le t < 0) (c : k) : t ≠ algebraMap k F c := by
  rintro rfl
  by_cases hc : c = 0
  · rw [hc, map_zero, P.valuation_eq_exp_neg_order] at ht
    exact lt_irrefl _ ht
  · rw [hL.field_algebra_condition k F P c hc] at ht
    exact lt_irrefl _ ht

theorem not_regular_of_negative_order {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
    (P : Place_1 k F) {t : F} (ht : P.valuation_pow_degree_le_of_total_degree_le t < 0) : ¬ P.finrank_le_sum_local_contributions 0 t := by
  rintro (h | h)
  · rw [h, P.valuation_eq_exp_neg_order] at ht
    exact lt_irrefl _ ht
  · exact absurd h (not_le.mpr ht)

theorem quadratic_presentation_of_coprime {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
    (hL : Bou_101) {a b : ℕ} {c : ℕ × ℕ → k} {x y : F} {P : Place_1 k F}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : a.Coprime b) (hIs : indexed_field_extension_principle.QuadraticAlgebraPresentation F a b c x y P)
    (p : Fin 2 → k) (hp : indexed_field_extension_principle.plane_polynomial_at_point (indexed_field_extension_principle.energy_gap_le_perturbed_norm_sq a b c) p) :
    (∃ Q : Place_1 k F, ∀ i, Q.finrank_le_sum_local_contributions 1 (![x, y] i - algebraMap k F (p i))) ∧
    ∀ Q : Place_1 k F, (∀ i, Q.finrank_le_sum_local_contributions 1 (![x, y] i - algebraMap k F (p i))) →
      (∀ Q' : Place_1 k F, (∀ i, Q'.finrank_le_sum_local_contributions 1 (![x, y] i - algebraMap k F (p i))) → Q' = Q) →
      ∀ i, Q.finrank_le_sum_local_contributions 2 (![x, y] i - algebraMap k F (p i)) := by
  have hxa : P.valuation_pow_degree_le_of_total_degree_le x < 0 := by rw [hIs.pole.1]; omega
  have hyb : P.valuation_pow_degree_le_of_total_degree_le y < 0 := by rw [hIs.pole.2]; omega
  have hxy : ∀ Q : Place_1 k F, Q.finrank_le_sum_local_contributions 0 x → Q.finrank_le_sum_local_contributions 0 y := fun Q hQ => by
    by_cases hQP : Q = P
    · subst hQP; exact absurd hQ (not_regular_of_negative_order Q hxa)
    · exact (hIs.reg Q hQP).2
  have hyx : ∀ Q : Place_1 k F, Q.finrank_le_sum_local_contributions 0 y → Q.finrank_le_sum_local_contributions 0 x := fun Q hQ => by
    by_cases hQP : Q = P
    · subst hQP; exact absurd hQ (not_regular_of_negative_order Q hyb)
    · exact (hIs.reg Q hQP).1
  have hc := leading_coefficient_ne_zero_of_coprime hL ha hb hab hIs
  obtain ⟨hm1, exists_normalized_moment_derivative⟩ := transformed_polynomial_nat_degree (a := a) (b := b) c
  obtain ⟨hm0, has_matrix_derivative_at_ratio⟩ := normalized_coordinate_polynomials_monic (a := a) c (by omega) (by omega) hc
  have hpx := holomorphic_divisor_degree hL P x a (by omega) hIs.pole.1 fun Q hQ => (hIs.reg Q hQ).1
  have hpy := holomorphic_divisor_degree hL P y b (by omega) hIs.pole.2 fun Q hQ => (hIs.reg Q hQ).2
  have heq : MvPolynomial.aeval ![x, y] (indexed_field_extension_principle.energy_gap_le_perturbed_norm_sq a b c) = 0 := hIs.eq
  have hX := binary_relation_of_monic_equation hL 0 1 (by decide) ![x, y] (indexed_field_extension_principle.energy_gap_le_perturbed_norm_sq a b c) heq hm1
    (by rw [exists_normalized_moment_derivative]; simpa using hpx.symm) (by simpa using hIs.gen) (by simpa using hxy)
    (by simpa using ne_constant_of_negative_order hL P hxa) p hp.1
  have hY := binary_relation_of_monic_equation hL 1 0 (by decide) ![x, y]
    (MvPolynomial.C (c (b, 0))⁻¹ * indexed_field_extension_principle.energy_gap_le_perturbed_norm_sq a b c) (by rw [map_mul, heq, mul_zero]) hm0
    (by rw [has_matrix_derivative_at_ratio]; simpa using hpy.symm) (by rw [Set.pair_comm]; simpa using hIs.gen)
    (by simpa using hyx) (by simpa using ne_constant_of_negative_order hL P hyb) p
    (by rw [map_mul, hp.1, mul_zero])
  refine ⟨hX.1, fun Q hQ hu i => ?_⟩
  fin_cases i
  · exact hX.2 Q hQ hu (hp.2 1)
  · refine hY.2 Q hQ hu ?_
    rw [MvPolynomial.pderiv_C_mul, map_mul, hp.2 0, mul_zero]

end w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle.PolynomialGenerators
