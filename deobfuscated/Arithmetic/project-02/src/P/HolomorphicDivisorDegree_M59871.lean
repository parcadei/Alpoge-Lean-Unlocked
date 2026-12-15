import P.LocalBoundAeval_M11120
import P.ValuationEqExpNegOrder_M32220

namespace w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle.PolynomialGenerators

open w_arith.IntermediateFieldIndependence_2 Polynomial

theorem holomorphic_divisor_degree {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
    (hL : Bou_101) (P : Place_1 k F) (t : F) (n : ℕ) (hn : 1 ≤ n) (hP : P.valuation_pow_degree_le_of_total_degree_le t = -n)
    (hreg : ∀ Q : Place_1 k F, Q ≠ P → Q.finrank_le_sum_local_contributions 0 t) : (hol_100 k t).divisor_degree_1 = n := by
  have ht : t ≠ 0 := by
    rintro rfl
    rw [Place_1.valuation_eq_exp_neg_order] at hP
    omega
  unfold CartierDivisor.divisor_degree_1
  rw [Finsupp.sum_eq_single P]
  · rw [holomorphic_order_eq_valuation_exponent hL.algebraic_relation ht, hP]
    omega
  · intro Q _ hQ
    rw [holomorphic_order_eq_valuation_exponent hL.algebraic_relation ht]
    have := (hreg Q hQ).resolve_left ht
    omega
  · intro _
    simp

private theorem weighted_norm_lt_of_coordinate_descent {a b : ℕ} (ha : 1 ≤ a) (hab : a.Coprime b) {p : ℕ × ℕ}
    (hp : p ∈ indexed_field_extension_principle.rank_preserving_evaluation_bound a b) (eva_108 : p ≠ (b, 0)) : a * p.1 + b * p.2 < a * b := by
  simp only [indexed_field_extension_principle.rank_preserving_evaluation_bound, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
  obtain ⟨⟨_, hj⟩, hle⟩ := hp
  refine lt_of_le_of_ne hle fun heq => eva_108 ?_
  have hdvd : a ∣ p.2 * b := by
    refine ⟨b - p.1, ?_⟩
    rw [Nat.mul_sub, ← heq, Nat.add_sub_cancel_left, mul_comm]
  have hj0 : p.2 = 0 := by
    by_contra h0
    exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) (hab.dvd_of_dvd_mul_right hdvd)) (by omega)
  rw [hj0, mul_zero, add_zero] at heq
  have hi : p.1 = b := Nat.eq_of_mul_eq_mul_left (by omega) heq
  exact Prod.ext hi hj0

theorem leading_coefficient_ne_zero_of_coprime {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
    (hL : Bou_101) {a b : ℕ} {c : ℕ × ℕ → k} {x y : F} {P : Place_1 k F}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : a.Coprime b) (hIs : indexed_field_extension_principle.QuadraticAlgebraPresentation F a b c x y P) :
    c (b, 0) ≠ 0 := by
  intro h0
  have hx0 : x ≠ 0 := by
    intro hx
    have := hIs.pole.1
    rw [hx, Place_1.valuation_eq_exp_neg_order] at this
    omega
  have hy0 : y ≠ 0 := by
    intro hy
    have := hIs.pole.2
    rw [hy, Place_1.valuation_eq_exp_neg_order] at this
    omega
  have heq : y ^ a + ∑ p ∈ indexed_field_extension_principle.rank_preserving_evaluation_bound a b, algebraMap k F (c p) * x ^ p.1 * y ^ p.2 = 0 := by
    have := hIs.eq
    simpa only [indexed_field_extension_principle.energy_gap_le_perturbed_norm_sq, map_add, map_sum, map_mul, map_pow, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons] using this
  have hS : P.finrank_le_sum_local_contributions (1 - ((a * b : ℕ) : ℤ))
      (∑ p ∈ indexed_field_extension_principle.rank_preserving_evaluation_bound a b, algebraMap k F (c p) * x ^ p.1 * y ^ p.2) := by
    refine P.local_bound_sum hL.to_add_valuation_1 _ _ _ fun p hp => ?_
    by_cases hp0 : p = (b, 0)
    · subst hp0
      exact Or.inl (by simp [h0])
    have hlt := weighted_norm_lt_of_coordinate_descent (by omega) hab hp hp0
    have hxp : P.finrank_le_sum_local_contributions ((p.1 : ℤ) * -a) (x ^ p.1) :=
      Or.inr (le_of_eq (by rw [P.valuation_exponent_pow hL.intermediate_field_polynomial_condition_holds_6 hx0, hIs.pole.1]))
    have hyp : P.finrank_le_sum_local_contributions ((p.2 : ℤ) * -b) (y ^ p.2) :=
      Or.inr (le_of_eq (by rw [P.valuation_exponent_pow hL.intermediate_field_polynomial_condition_holds_6 hy0, hIs.pole.2]))
    refine P.place_order_antitone ?_ (P.place_bound_const_mul hL.intermediate_field_polynomial_condition_holds_6 (P.place_bound_const_mul hL.intermediate_field_polynomial_condition_holds_6 (P.constant_regular_at_place hL.field_algebra_condition _) hxp) hyp)
    have : ((a * p.1 + b * p.2 + 1 : ℕ) : ℤ) ≤ ((a * b : ℕ) : ℤ) := by exact_mod_cast hlt
    push_cast at this ⊢
    nlinarith
  have hya : P.valuation_pow_degree_le_of_total_degree_le (y ^ a) = (a : ℤ) * -b := by rw [P.valuation_exponent_pow hL.intermediate_field_polynomial_condition_holds_6 hy0, hIs.pole.2]
  have hneg : y ^ a = -∑ p ∈ indexed_field_extension_principle.rank_preserving_evaluation_bound a b, algebraMap k F (c p) * x ^ p.1 * y ^ p.2 :=
    eq_neg_of_add_eq_zero_left heq
  have h_loc_22759 : (∑ p ∈ indexed_field_extension_principle.rank_preserving_evaluation_bound a b, algebraMap k F (c p) * x ^ p.1 * y ^ p.2) ≠ 0 := by
    intro hz
    rw [hz, neg_zero] at hneg
    exact pow_ne_zero a hy0 hneg
  have h1 := hS.resolve_left h_loc_22759
  rw [← P.valuation_neg hL.intermediate_field_polynomial_condition_holds_6, ← hneg, hya] at h1
  push_cast at h1
  nlinarith

theorem transformed_polynomial_nat_degree {k : Type} [Field k] {a b : ℕ} (c : ℕ × ℕ → k) :
    (binary_polynomial_as_iterated 1 (indexed_field_extension_principle.energy_gap_le_perturbed_norm_sq a b c)).Monic ∧ (binary_polynomial_as_iterated 1 (indexed_field_extension_principle.energy_gap_le_perturbed_norm_sq a b c)).natDegree = a := by
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : binary_polynomial_as_iterated 1 (indexed_field_extension_principle.energy_gap_le_perturbed_norm_sq a b c) =
      X ^ a + ∑ p ∈ indexed_field_extension_principle.rank_preserving_evaluation_bound a b, C (C (c p) * X ^ p.1) * X ^ p.2 := by
    simp [binary_polynomial_as_iterated, indexed_field_extension_principle.energy_gap_le_perturbed_norm_sq, Polynomial.algebraMap_apply, C_mul, C_pow]
  have exists_weighted_homogeneous_monic_relation : (∑ p ∈ indexed_field_extension_principle.rank_preserving_evaluation_bound a b, C (C (c p) * X ^ p.1) * X ^ p.2).degree < (a : WithBot ℕ) := by
    rw [← mem_degreeLT]
    refine Submodule.sum_mem _ fun p hp => ?_
    rw [mem_degreeLT]
    simp only [indexed_field_extension_principle.rank_preserving_evaluation_bound, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast hp.1.2)
  rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]
  refine ⟨monic_X_pow_add exists_weighted_homogeneous_monic_relation, ?_⟩
  rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

theorem normalized_coordinate_polynomials_monic {k : Type} [Field k] {a b : ℕ} (c : ℕ × ℕ → k) (ha : 1 ≤ a)
    (hb : 1 ≤ b) (hc : c (b, 0) ≠ 0) :
    (binary_polynomial_as_iterated 0 (MvPolynomial.C (c (b, 0))⁻¹ * indexed_field_extension_principle.energy_gap_le_perturbed_norm_sq a b c)).Monic ∧
      (binary_polynomial_as_iterated 0 (MvPolynomial.C (c (b, 0))⁻¹ * indexed_field_extension_principle.energy_gap_le_perturbed_norm_sq a b c)).natDegree = b := by
  have hmem : ((b, 0) : ℕ × ℕ) ∈ indexed_field_extension_principle.rank_preserving_evaluation_bound a b := by
    simp only [indexed_field_extension_principle.rank_preserving_evaluation_bound, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  set R : (Polynomial k)[X] := C X ^ a + ∑ p ∈ (indexed_field_extension_principle.rank_preserving_evaluation_bound a b).erase (b, 0),
    C (C (c p)) * X ^ p.1 * C X ^ p.2 with hR
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : binary_polynomial_as_iterated 0 (MvPolynomial.C (c (b, 0))⁻¹ * indexed_field_extension_principle.energy_gap_le_perturbed_norm_sq a b c) =
      X ^ b + C (C (c (b, 0))⁻¹) * R := by
    have h1 : binary_polynomial_as_iterated 0 (MvPolynomial.C (c (b, 0))⁻¹ * indexed_field_extension_principle.energy_gap_le_perturbed_norm_sq a b c) =
        C (C (c (b, 0))⁻¹) * (C X ^ a + ∑ p ∈ indexed_field_extension_principle.rank_preserving_evaluation_bound a b,
          C (C (c p)) * X ^ p.1 * C X ^ p.2) := by
      simp [binary_polynomial_as_iterated, indexed_field_extension_principle.energy_gap_le_perturbed_norm_sq, Polynomial.algebraMap_apply]
    have h_loc_12429 : C (C (c (b, 0))⁻¹) * C (C (c (b, 0))) = (1 : (Polynomial k)[X]) := by
      rw [← C_mul, ← C_mul, inv_mul_cancel₀ hc, C_1, C_1]
    rw [h1, ← Finset.add_sum_erase _ _ hmem, hR]
    linear_combination (X : (Polynomial k)[X]) ^ b * h_loc_12429
  have h_loc_23105 : R.degree < (b : WithBot ℕ) := by
    rw [← mem_degreeLT, hR]
    refine add_mem ?_ (Submodule.sum_mem _ fun p hp => ?_)
    · rw [mem_degreeLT, ← C_pow]
      exact (degree_C_le).trans_lt (by exact_mod_cast hb)
    · rw [mem_degreeLT, mul_right_comm, ← C_pow, ← C_mul]
      have eva_108 := Finset.ne_of_mem_erase hp
      have hp' := Finset.mem_of_mem_erase hp
      simp only [indexed_field_extension_principle.rank_preserving_evaluation_bound, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp'
      have hi : p.1 < b := by
        obtain ⟨⟨hi, _⟩, hle⟩ := hp'
        by_contra has_independent_restrictions
        have hpb : p.1 = b := by omega
        have hj : p.2 = 0 := by
          rw [hpb] at hle
          by_contra hj
          have : b ≤ b * p.2 := Nat.le_mul_of_pos_right b (Nat.pos_of_ne_zero hj)
          nlinarith
        exact eva_108 (Prod.ext hpb hj)
      exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast hi)
  have projective_scalar_extension : (C (C (c (b, 0))⁻¹) * R).degree < (b : WithBot ℕ) := by
    rw [← mem_degreeLT, ← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (mem_degreeLT.mpr h_loc_23105)
  rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]
  refine ⟨monic_X_pow_add projective_scalar_extension, ?_⟩
  rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

end w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle.PolynomialGenerators
