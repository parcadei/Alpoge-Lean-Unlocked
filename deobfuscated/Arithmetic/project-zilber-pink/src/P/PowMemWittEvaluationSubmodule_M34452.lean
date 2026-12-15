module
public import P.PairCostLeOfMinimal_M14627

@[expose] public section

namespace w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial
open MvPolynomial

section Lemmas

private theorem PolynomialGrowthFiltration.pow_mem_witt_evaluation_submodule {K R : Type} [Field K] [CommRing R] [Algebra K R] {s H : ℕ} (Φ : PolynomialGrowthFiltration K R s H) {x : R}
    (hx : x ∈ Φ.F 1) (k : ℕ) : x ^ k ∈ Φ.F k := by
  induction k with
  | zero => simpa using Φ.one
  | succ k ih => rw [pow_succ]; exact Φ.mul ih hx

private theorem PolynomialGrowthFiltration.prod_mem_both_filtrations {K R : Type} [Field K] [CommRing R] [Algebra K R] {s H : ℕ} (Φ : PolynomialGrowthFiltration K R s H) {ι : Type}
    (t : Finset ι) (y : ι → R) (e : ι → ℕ) (h : ∀ i ∈ t, y i ∈ Φ.F (e i)) :
    ∏ i ∈ t, y i ∈ Φ.F (∑ i ∈ t, e i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact Φ.mul (h a (Finset.mem_insert_self a t)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem PolynomialGrowthFiltration.filtration_degree_comparison {K R : Type} [Field K] [CommRing R] [Algebra K R] {s H : ℕ} (Φ : PolynomialGrowthFiltration K R s H)
    {ξ coordinate_values : R} (hξ : ξ * coordinate_values = 1) (h₁ : ξ ∈ Φ.F 1) (h₂ : coordinate_values ∈ Φ.F 1) {N d e : ℕ} (hle : d ≤ N + e)
    (has_independent_restrictions : N ≤ d + e) : coordinate_values ^ N * ξ ^ d ∈ Φ.F e := by
  rcases le_total N d with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have hk : coordinate_values ^ N * ξ ^ (N + k) = ξ ^ k := by
      rw [pow_add, ← mul_assoc, ← mul_pow, mul_comm coordinate_values, hξ, one_pow, one_mul]
    rw [hk]
    exact Φ.mono (by omega) (Φ.pow_mem_witt_evaluation_submodule h₁ k)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have hk : coordinate_values ^ (d + k) * ξ ^ d = coordinate_values ^ k := by
      rw [pow_add, mul_comm (coordinate_values ^ d), mul_assoc, ← mul_pow, mul_comm coordinate_values, hξ, one_pow, mul_one]
    rw [hk]
    exact Φ.mono (by omega) (Φ.pow_mem_witt_evaluation_submodule h₂ k)

variable (p : ℕ) [Fact p.Prime]

theorem prod_powers_eq_prod_block_weights {R : Type} [CommRing R] {s m : ℕ} (ξ : Fin s → R) (b : Fin s × Fin m →₀ ℕ) :
    (b.prod fun v k => (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) ^ k) = ∏ i, ξ i ^ Finsupp.weight (block_coordinate_index p i) b := by
  classical
  rw [Finsupp.prod]
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_eq_single v.1 (fun i _ hi => by simp [block_coordinate_index, Ne.symm hi]) (by simp)]
  rw [block_coordinate_index, if_pos rfl, ← pow_mul, mul_comm]

theorem bind_scaled_monomial {R : Type} [CommRing R] {s m : ℕ} (ξ : Fin s → R) (b : Fin s × Fin m →₀ ℕ) (r : R) :
    aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) (monomial b r) =
      monomial b (r * ∏ i, ξ i ^ Finsupp.weight (block_coordinate_index p i) b) := by
  rw [aeval_monomial, monomial_eq, algebraMap_eq, C_mul, mul_assoc]
  congr 1
  simp only [mul_pow, Finsupp.prod_mul]
  rw [← prod_powers_eq_prod_block_weights p ξ b]
  simp only [Finsupp.prod, map_prod, map_pow]

theorem coeff_bind_scaled_variables {R : Type} [CommRing R] {s m : ℕ} (ξ : Fin s → R) (Q : GradedVanishingFiltration R s m)
    (b : Fin s × Fin m →₀ ℕ) :
    (aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) Q).coeff b =
      Q.coeff b * ∏ i, ξ i ^ Finsupp.weight (block_coordinate_index p i) b := by
  classical
  conv_lhs => rw [Q.as_sum]
  rw [map_sum, coeff_sum]
  simp only [bind_scaled_monomial, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp only [mem_support_iff, not_not] at h
    rw [h, zero_mul]

theorem scaled_coeff_eq_weighted_product {R : Type} [CommRing R] {s m : ℕ} (ξ coordinate_values : Fin s → R) (N : ℕ) (Q : GradedVanishingFiltration R s m)
    (b : Fin s × Fin m →₀ ℕ) :
    (polynomial_coordinate_transform_1 p ξ coordinate_values N Q).coeff b = (∏ i, coordinate_values i) ^ N * (Q.coeff b * ∏ i, ξ i ^ Finsupp.weight (block_coordinate_index p i) b) := by
  rw [polynomial_coordinate_transform_1, coeff_C_mul, coeff_bind_scaled_variables]

theorem eval_scaled_of_vanishing_filtration {R A : Type} [CommRing R] [CommRing A] {s m : ℕ} (ξ coordinate_values : Fin s → R)
    (hξ : ∀ i, ξ i * coordinate_values i = 1) (f : R →+* A) (x : Fin s × Fin m → A) (Q : GradedVanishingFiltration R s m) :
    eval₂ f (fun v => x v * f (coordinate_values v.1) ^ p ^ ((v.2 : ℕ) + 1))
        (aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) Q) = eval₂ f x Q := by
  have h : (eval₂Hom f fun v : Fin s × Fin m => x v * f (coordinate_values v.1) ^ p ^ ((v.2 : ℕ) + 1)).comp
      (aeval (R := R) (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v)).toRingHom =
      eval₂Hom f x := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun v => ?_)
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, algebraMap_eq,
        coe_eval₂Hom, eval₂_C]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, coe_eval₂Hom,
        eval₂_mul, eval₂_C, eval₂_X]
      rw [map_pow, mul_left_comm, ← mul_pow, ← map_mul, hξ, map_one, one_pow, mul_one]
  exact RingHom.congr_fun h Q

end Lemmas

end w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial

open MvPolynomial in
theorem w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.witt_auxiliary_polynomial_property : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.eval_scaled_variables_identity p K := by
  intro p _ K _ _ s H m l c w₀ D R _ _ Φ ξ coordinate_values Q hξ hQ hD
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    rw [mem_support_iff, w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.scaled_coeff_eq_weighted_product] at hb
    have hb' : Q.coeff b ≠ 0 := fun h => hb (by rw [h, zero_mul, mul_zero])
    exact (hQ b (mem_support_iff.mpr hb')).2.1
  · intro b
    rw [w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.scaled_coeff_eq_weighted_product]
    by_cases hb : b ∈ Q.support
    · obtain ⟨hd, -, -⟩ := hQ b hb
      have key : (∏ i, coordinate_values i) ^ (l * p ^ m) * (Q.coeff b * ∏ i, ξ i ^ Finsupp.weight (w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.block_coordinate_index p i) b) =
          Q.coeff b * ∏ i, (coordinate_values i ^ (l * p ^ m) * ξ i ^ Finsupp.weight (w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.block_coordinate_index p i) b) := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow]
        ring
      rw [key]
      refine Φ.mono ?_ (Φ.mul (hD b) (Φ.prod_mem_both_filtrations Finset.univ _ (fun _ => c * p ^ m) fun i _ => ?_))
      · simp [Finset.sum_const, mul_assoc]
      · have hi := abs_le.mp (hd i)
        refine Φ.filtration_degree_comparison (hξ i).1 (hξ i).2.1 (hξ i).2.2 ?_ ?_
        · zify
          linarith [hi.1, hi.2]
        · zify
          linarith [hi.1, hi.2]
    · have h0 : Q.coeff b = 0 := by simpa using hb
      rw [h0, zero_mul, mul_zero]
      exact (Φ.F _).zero_mem
  · intro A _ f x
    rw [w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.polynomial_coordinate_transform_1, eval₂_mul, eval₂_C,
      w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.eval_scaled_of_vanishing_filtration p ξ coordinate_values (fun i => (hξ i).1), ← mul_assoc, map_pow f (∏ i, coordinate_values i), ← mul_pow, ← map_mul,
      ← Finset.prod_mul_distrib, Finset.prod_eq_one (fun i _ => (hξ i).1), map_one, one_pow, one_mul]
