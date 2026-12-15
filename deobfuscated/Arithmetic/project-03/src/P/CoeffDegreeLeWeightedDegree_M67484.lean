import P.ShiftedCommutatorSandwichEqZero_M67629

noncomputable section
namespace w_arith.D
open Polynomial

variable {K : Type} [Field K]

def nested_polynomial_endomorphism (a : ℕ) : K[X][X] →+* K[X][X] :=
  eval₂RingHom (mapRingHom C) (C X * X ^ a)

theorem coeff_shifted_series (a : ℕ) (u : K[X][X]) (m i : ℕ) :
    ((nested_polynomial_endomorphism a u).coeff m).coeff i =
      if a * i ≤ m then (u.coeff i).coeff (m - a * i) else 0 := by
  induction u using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, coeff_add, coeff_add, hp, hq, coeff_add]
    split_ifs <;> simp
  | monomial i' c =>
    have h : nested_polynomial_endomorphism a (monomial i' c) = (c.map C * C (X ^ i')) * X ^ (a * i') := by
      rw [nested_polynomial_endomorphism, coe_eval₂RingHom, eval₂_monomial, coe_mapRingHom, mul_pow, ← C_pow, ← pow_mul]
      ring
    rw [h, coeff_mul_X_pow', coeff_monomial]
    by_cases hi : i = i'
    · subst hi
      split_ifs <;> simp only [coeff_mul_C, coeff_map, coeff_C_mul_X_pow, coeff_zero] <;> simp_all
    · have hi' : i' ≠ i := Ne.symm hi
      split_ifs <;> simp only [coeff_mul_C, coeff_map, coeff_C_mul_X_pow, coeff_zero] <;> simp_all

theorem differential_height_degree_le {a n : ℕ} {u : K[X][X]} (hu : DifferentialHeightData a (n : ℤ) u) :
    (nested_polynomial_endomorphism a u).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro m hm
  ext i
  rw [coeff_shifted_series, coeff_zero]
  split_ifs with h
  · by_cases hc : u.coeff i = 0
    · simp [hc]
    · apply coeff_eq_zero_of_natDegree_lt
      have h' : (u.coeff i).natDegree + a * i ≤ n := by exact_mod_cast hu i hc
      generalize a * i = w at h h'
      omega
  · rfl

theorem coeff_degree_le_weighted_degree {a i : ℕ} {u : K[X][X]} (hc : u.coeff i ≠ 0) :
    (u.coeff i).natDegree + a * i ≤ (nested_polynomial_endomorphism a u).natDegree ∧ nested_polynomial_endomorphism a u ≠ 0 := by
  have h1 : ((nested_polynomial_endomorphism a u).coeff ((u.coeff i).natDegree + a * i)).coeff i ≠ 0 := by
    rw [coeff_shifted_series]
    split_ifs with h
    · rw [Nat.add_sub_cancel]
      exact leadingCoeff_ne_zero.mpr hc
    · exact absurd (Nat.le_add_left _ _) h
  have h2 : (nested_polynomial_endomorphism a u).coeff ((u.coeff i).natDegree + a * i) ≠ 0 := fun h => h1 (by rw [h, coeff_zero])
  exact ⟨le_natDegree_of_ne_zero h2, fun h => h2 (by rw [h, coeff_zero])⟩

theorem curve_field_criterion_holds : prime_polynomial_condition_43 := by
  intro K _ a N G G₁ G₂ hG h₁ h₂ hN hw
  have height_linear_forms_le := differential_height_degree_le hw
  have exists_weighted_homogeneous_monic_relation : N = G₁.natDegree + G₂.natDegree := by rw [← hN, hG, h₁.natDegree_mul h₂]
  have l₁ := coeff_degree_le_weighted_degree (a := a) (i := G₁.natDegree) (u := G₁)
    (by rw [h₁.coeff_natDegree]; exact one_ne_zero)
  have l₂ := coeff_degree_le_weighted_degree (a := a) (i := G₂.natDegree) (u := G₂)
    (by rw [h₂.coeff_natDegree]; exact one_ne_zero)
  have hmul : (nested_polynomial_endomorphism a G).natDegree =
      (nested_polynomial_endomorphism a G₁).natDegree + (nested_polynomial_endomorphism a G₂).natDegree := by
    rw [hG, map_mul, natDegree_mul l₁.2 l₂.2]
  have b₁ := l₁.1
  have b₂ := l₂.1
  simp only [h₁.coeff_natDegree, h₂.coeff_natDegree, natDegree_one, zero_add] at b₁ b₂
  rw [exists_weighted_homogeneous_monic_relation, mul_add] at height_linear_forms_le
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have := (coeff_degree_le_weighted_degree (a := a) hi).1
    have key : (G₁.coeff i).natDegree + a * i ≤ a * G₁.natDegree := by linarith
    exact_mod_cast key
  · have := (coeff_degree_le_weighted_degree (a := a) hi).1
    have key : (G₂.coeff i).natDegree + a * i ≤ a * G₂.natDegree := by linarith
    exact_mod_cast key

end w_arith.D
