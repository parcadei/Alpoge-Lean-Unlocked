module
public import P.PoleBoundData_M70210

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith.ridout_form_condition
open MvPolynomial NumberField w_arith.translated_modular_norm

namespace auxiliary_coefficient_bound_1
variable {F : Type} [Field F] [NumberField F]

theorem integer_invariant_nonneg (x : 𝓞 F) : 0 ≤ lie_hom_of_commutator x := Real.log_nonneg (le_max_left _ _)

theorem modular_size_mul_le (x y : 𝓞 F) : lie_hom_of_commutator (x * y) ≤ lie_hom_of_commutator x + lie_hom_of_commutator y := by
  have h : house ((x * y : 𝓞 F) : F) ≤ house (x : F) * house (y : F) := by
    push_cast
    exact house_mul_le _ _
  unfold lie_hom_of_commutator
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · exact h.trans (mul_le_mul (le_max_right _ _) (le_max_right _ _) (house_nonneg _) (by positivity))

theorem norm_neg_2 (x : 𝓞 F) : lie_hom_of_commutator (-x) = lie_hom_of_commutator x := by
  unfold lie_hom_of_commutator house
  push_cast
  rw [map_neg, norm_neg]

theorem log_height_int_cast (n : ℤ) : lie_hom_of_commutator (n : 𝓞 F) = derivation_finset_prod n := by
  have h : ((n : 𝓞 F) : F) = (n : F) := map_intCast (algebraMap (𝓞 F) F) n
  unfold lie_hom_of_commutator derivation_finset_prod
  rw [h, house_intCast, Int.cast_abs]

theorem translated_modular_norm_one : lie_hom_of_commutator (1 : 𝓞 F) = 0 := by
  have h := log_height_int_cast (F := F) 1
  push_cast at h
  rw [h]
  simp [derivation_finset_prod]

theorem lie_hom_map_zero : lie_hom_of_commutator (0 : 𝓞 F) = 0 := by
  have h := log_height_int_cast (F := F) 0
  push_cast at h
  rw [h]
  simp [derivation_finset_prod]

theorem height_pow_le_mul (x : 𝓞 F) (n : ℕ) : lie_hom_of_commutator (x ^ n) ≤ n * lie_hom_of_commutator x := by
  induction n with
  | zero => simp [translated_modular_norm_one]
  | succ n ih =>
    rw [pow_succ]
    push_cast
    linarith [modular_size_mul_le (x ^ n) x]

theorem arithmetic_product_nonneg (n : ℤ) : 0 ≤ derivation_finset_prod n := Real.log_nonneg (le_max_left _ _)

section CommonFormallyEtaleHypersurfaceChart
variable {R : Type} [CommRing R] {r : ℕ}

abbrev constraint_pair (r : ℕ) : Fin 2 → SevenIndexConstraint r := ![SevenIndexConstraint.auxiliary_variable_polynomial_transform, SevenIndexConstraint.exists_common_polynomial_denominator]

theorem constraint_pair_injective : Function.Injective (constraint_pair r) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

theorem auxiliary_transform_mem (G : MvPolynomial (Fin 2) R) : padic_coordinate_eval R r G = rename (constraint_pair r) G := by
  unfold padic_coordinate_eval
  rw [rename_eq_aeval]
  congr 2
  funext i
  fin_cases i <;> rfl

theorem coordinate_coeff_zero_or_original (G : MvPolynomial (Fin 2) R) (c : SevenIndexConstraint r →₀ ℕ) :
    (padic_coordinate_eval R r G).coeff c = 0 ∨ ∃ u, (padic_coordinate_eval R r G).coeff c = G.coeff u := by
  rw [auxiliary_transform_mem]
  by_cases h : ∃ u : Fin 2 →₀ ℕ, u.mapDomain (constraint_pair r) = c
  · obtain ⟨u, rfl⟩ := h
    exact Or.inr ⟨u, coeff_rename_mapDomain _ constraint_pair_injective G u⟩
  · exact Or.inl (coeff_rename_eq_zero _ G c fun u hu => absurd ⟨u, hu⟩ h)

theorem coordinate_coeff_zero_outside_range (G : MvPolynomial (Fin 2) R) (c : SevenIndexConstraint r →₀ ℕ) (x : SevenIndexConstraint r)
    (hx : x ∉ Set.range (constraint_pair r)) (hc : c x ≠ 0) : (padic_coordinate_eval R r G).coeff c = 0 := by
  rw [auxiliary_transform_mem]
  refine coeff_rename_eq_zero _ G c fun u hu => ?_
  subst hu
  exact absurd (Finsupp.mapDomain_of_notMem_range u x hx) hc

theorem duplication_index_not_in_range : (SevenIndexConstraint.exists_quartic_duplication_matrix : SevenIndexConstraint r) ∉ Set.range (constraint_pair r) := by
  rintro ⟨i, hi⟩
  fin_cases i <;> simp at hi

theorem comap_index_not_in_range : (SevenIndexConstraint.com_108 : SevenIndexConstraint r) ∉ Set.range (constraint_pair r) := by
  rintro ⟨i, hi⟩
  fin_cases i <;> simp at hi

theorem prod_vars_pow_eq_monomial {ι : Type} (s : Finset ι) (f : ι → SevenIndexConstraint r) (e : ι → ℕ) :
    ∏ j ∈ s, (X (f j) ^ e j : MvPolynomial (SevenIndexConstraint r) R) = monomial (∑ j ∈ s, Finsupp.single (f j) (e j)) 1 := by
  rw [monomial_sum_one]
  simp only [X_pow_eq_monomial]

end CommonFormallyEtaleHypersurfaceChart

theorem coordinate_coeff_height_le {r : ℕ} (G : MvPolynomial (Fin 2) (𝓞 F)) {o : ℝ} (ho : 0 ≤ o)
    (hG : ∀ c, lie_hom_of_commutator (G.coeff c) ≤ o) (c : SevenIndexConstraint r →₀ ℕ) : lie_hom_of_commutator ((padic_coordinate_eval (𝓞 F) r G).coeff c) ≤ o := by
  rcases coordinate_coeff_zero_or_original G c with h | ⟨u, h⟩
  · rw [h, lie_hom_map_zero]
    exact ho
  · rw [h]
    exact hG u

theorem constraint_outside_range_obstruction {r : ℕ} (G : MvPolynomial (Fin 2) (𝓞 F)) {o : ℝ} (ho : 0 ≤ o)
    (hG : ∀ c, lie_hom_of_commutator (G.coeff c) ≤ o) (α : 𝓞 F) (m : SevenIndexConstraint r →₀ ℕ) (x : SevenIndexConstraint r)
    (hx : x ∉ Set.range (constraint_pair r)) (hm : m x ≠ 0) (c : SevenIndexConstraint r →₀ ℕ) :
    lie_hom_of_commutator ((C α * padic_coordinate_eval (𝓞 F) r G - monomial m 1).coeff c) ≤ lie_hom_of_commutator α + o := by
  rw [coeff_sub, coeff_C_mul, coeff_monomial]
  split_ifs with h
  · subst h
    rw [coordinate_coeff_zero_outside_range G m x hx hm, mul_zero, zero_sub, norm_neg_2, translated_modular_norm_one]
    linarith [integer_invariant_nonneg α]
  · rw [sub_zero]
    linarith [modular_size_mul_le α ((padic_coordinate_eval (𝓞 F) r G).coeff c), coordinate_coeff_height_le G ho hG c]

end auxiliary_coefficient_bound_1

open auxiliary_coefficient_bound_1 in
theorem auxiliary_coefficient_bound_2 : auxiliary_coefficient_bound_1 := by
  intro F _ _ r K' G s₀ n₀ M o hr ho hG hs hn hM i c
  have hs1 : derivation_finset_prod s₀ ≤ o := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
    nlinarith [arithmetic_product_nonneg s₀]
  match i with
  | 0 => ?_
  | 1 => ?_
  | 2 => ?_
  | 3 => ?_
  | 4 => ?_
  · simp only [rational_shadow_estimate, Matrix.cons_val_zero]
    rw [← C_pow, X_pow_eq_monomial, ← pow_one (X SevenIndexConstraint.exists_quartic_duplication_matrix), X_pow_eq_monomial, monomial_mul_monomial, one_mul]
    refine (constraint_outside_range_obstruction G ho hG _ _ SevenIndexConstraint.exists_quartic_duplication_matrix duplication_index_not_in_range ?_ c).trans ?_
    · rw [Finsupp.add_apply, Finsupp.single_eq_same]
      omega
    · have := height_pow_le_mul (s₀ : 𝓞 F) r
      rw [log_height_int_cast] at this
      linarith
  · simp only [rational_shadow_estimate, Matrix.cons_val_one]
    rw [seven_index_polynomial_1, prod_vars_pow_eq_monomial, ← pow_one (X SevenIndexConstraint.com_108), X_pow_eq_monomial, monomial_mul_monomial, one_mul]
    refine (constraint_outside_range_obstruction G ho hG _ _ SevenIndexConstraint.com_108 comap_index_not_in_range ?_ c).trans ?_
    · rw [Finsupp.add_apply, Finsupp.single_eq_same]
      omega
    · rw [log_height_int_cast]
      linarith
  · simp only [rational_shadow_estimate, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [← pow_one (X SevenIndexConstraint.zeta), ← pow_one (X SevenIndexConstraint.beta), X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial,
      one_mul, coeff_sub, coeff_monomial, coeff_C]
    split_ifs with h1 h2 h2
    · subst h1
      have := congrArg (fun m : SevenIndexConstraint r →₀ ℕ => m SevenIndexConstraint.zeta) h2
      simp at this
    · rw [sub_zero, translated_modular_norm_one]
      linarith
    · rw [zero_sub, norm_neg_2, log_height_int_cast]
      linarith
    · rw [sub_zero, lie_hom_map_zero]
      linarith
  · simp only [rational_shadow_estimate, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    rw [seven_index_polynomial, prod_vars_pow_eq_monomial, ← pow_one (X SevenIndexConstraint.lead), X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial,
      one_mul, coeff_sub, coeff_monomial, coeff_monomial]
    split_ifs <;> simp only [sub_self, sub_zero, zero_sub, norm_neg_2, translated_modular_norm_one, lie_hom_map_zero] <;> linarith
  · simp only [rational_shadow_estimate, Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons]
    have log_height_add_le_of_finrank_le (p q : MvPolynomial (SevenIndexConstraint r) (𝓞 F)) : (p + q).coeff c = p.coeff c + q.coeff c := by simp
    rw [← pow_one (X SevenIndexConstraint.left_index_constraint), ← pow_one (X SevenIndexConstraint.auxiliary_variable_polynomial_transform), ← pow_one (X SevenIndexConstraint.right_index_constraint),
      ← pow_one (X SevenIndexConstraint.exists_common_polynomial_denominator), X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial,
      monomial_mul_monomial, monomial_mul_monomial, one_mul, coeff_sub, log_height_add_le_of_finrank_le, coeff_monomial, coeff_monomial, coeff_C]
    split_ifs with h1 h2 h3 h4 h5 abv_100 h7
    · have := congrArg (fun m : SevenIndexConstraint r →₀ ℕ => m SevenIndexConstraint.left_index_constraint) (h1.trans h2.symm)
      simp at this
    · have := congrArg (fun m : SevenIndexConstraint r →₀ ℕ => m SevenIndexConstraint.left_index_constraint) (h1.trans h2.symm)
      simp at this
    · have := congrArg (fun m : SevenIndexConstraint r →₀ ℕ => m SevenIndexConstraint.left_index_constraint) (h1.trans h4.symm)
      simp at this
    · rw [add_zero, sub_zero, translated_modular_norm_one]
      linarith
    · have := congrArg (fun m : SevenIndexConstraint r →₀ ℕ => m SevenIndexConstraint.right_index_constraint) (h5.trans abv_100.symm)
      simp at this
    · rw [zero_add, sub_zero, translated_modular_norm_one]
      linarith
    · rw [add_zero, zero_sub, norm_neg_2, log_height_int_cast]
      linarith
    · rw [add_zero, sub_zero, lie_hom_map_zero]
      linarith

end w_arith.ridout_form_condition
