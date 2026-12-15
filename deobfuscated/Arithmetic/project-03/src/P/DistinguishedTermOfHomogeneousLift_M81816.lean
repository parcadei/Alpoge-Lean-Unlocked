module
public import P.PolynomialEstimateOfPrimeIdeal_M04309

@[expose] public section

noncomputable section
namespace w_arith.Roth_1
open MvPolynomial

theorem integer_bound_mono {a b : ℤ} (h : |a| ≤ |b|) : derivation_finset_prod a ≤ derivation_finset_prod b := by
  unfold derivation_finset_prod
  apply Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
  apply max_le_max le_rfl
  rw [← Int.cast_abs, ← Int.cast_abs]
  exact_mod_cast h

theorem integer_size_le_of_dvd_nat_abs {c : ℕ} {y : ℤ} (hy : y ≠ 0) (h : c ∣ y.natAbs) : derivation_finset_prod (c : ℤ) ≤ derivation_finset_prod y := by
  apply integer_bound_mono
  rw [Nat.abs_cast, ← Int.natCast_natAbs]
  exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.2 hy) h

theorem one_le_specialization_factor {r v : ℕ} (hr : 1 ≤ r) (wed_100 : 1 ≤ v) : 1 ≤ valuation_exponent_quotient r v := by
  unfold valuation_exponent_quotient iterate_weight_profile_1
  split_ifs with h
  · simpa using wed_100
  · push_neg at h
    have hrv : r ≤ v := le_trans (Nat.le_self_pow two_ne_zero r) h.le
    have hk : 0 < v / r := by
      rw [Nat.pos_iff_ne_zero, Ne, Nat.div_eq_zero_iff]; omega
    rw [Nat.le_div_iff_mul_le hk, one_mul]
    exact Nat.div_le_self v r

theorem integer_specialization_bound_pos (r e : ℕ) (a₀ y m : ℤ) : 0 < integer_specialization_bound r e a₀ y m :=
  Finset.prod_pos fun l hl =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hl).1).pos _

theorem distinguished_term_of_homogeneous_lift (hM : prime_pow_dvd_eval_one_zero_condition) (hS : polynomial_conversion_condition) {d : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    (hF : F.IsHomogeneous d) (h_loc_14120 : exists_partial_specialization_lift F 1 0 ≠ 0) {x y : ℤ} (hy : y ≠ 0) (hxy : IsCoprime x y)
    (hm : exists_partial_specialization_lift F x y ≠ 0) :
    distinguished_relation_term (exists_partial_specialization_lift F 1 0) y (exists_partial_specialization_lift F x y) * integer_parameter_bound (exists_partial_specialization_lift F 1 0) y (exists_partial_specialization_lift F x y) = y.natAbs ∧
      integer_parameter_bound (exists_partial_specialization_lift F 1 0) y (exists_partial_specialization_lift F x y) ∣ (exists_partial_specialization_lift F 1 0).natAbs ∧
      congruence_bound (exists_partial_specialization_lift F 1 0) y (exists_partial_specialization_lift F x y) ∣ (exists_partial_specialization_lift F x y).natAbs ∧
      (exists_partial_specialization_lift F x y).natAbs / congruence_bound (exists_partial_specialization_lift F 1 0) y (exists_partial_specialization_lift F x y) ∣ (exists_partial_specialization_lift F 1 0).natAbs ∧
      Nat.Coprime (congruence_bound (exists_partial_specialization_lift F 1 0) y (exists_partial_specialization_lift F x y)) (distinguished_relation_term (exists_partial_specialization_lift F 1 0) y (exists_partial_specialization_lift F x y)) :=
  hS _ _ _ h_loc_14120 hy hm fun l k hl h1 h2 => hM d F x y l k hF hxy hl h1 h2

theorem specialization_bound_zero_degree (hM : prime_pow_dvd_eval_one_zero_condition) (hS : polynomial_conversion_condition) {d r : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    (hF : F.IsHomogeneous d) (h_loc_14120 : exists_partial_specialization_lift F 1 0 ≠ 0) {x y : ℤ} (hy : y ≠ 0) (hxy : IsCoprime x y)
    (hm : exists_partial_specialization_lift F x y ≠ 0) (hr : 1 ≤ r) : integer_specialization_bound r 0 (exists_partial_specialization_lift F 1 0) y (exists_partial_specialization_lift F x y) = 1 := by
  have h_loc_8925 := (distinguished_term_of_homogeneous_lift hM hS hF h_loc_14120 hy hxy hm).2.2.1
  unfold integer_specialization_bound
  apply Finset.prod_eq_one
  intro l hl
  exfalso
  obtain ⟨level_ne_one, exc_100⟩ := Finset.mem_filter.1 hl
  have mul_map_div_of_fixed := Nat.prime_of_mem_primeFactors level_ne_one
  have h_diff_61 : l ∣ (exists_partial_specialization_lift F x y).natAbs := (Nat.dvd_of_mem_primeFactors level_ne_one).trans h_loc_8925
  have wed_100 : 1 ≤ (exists_partial_specialization_lift F x y).natAbs.factorization l :=
    (mul_map_div_of_fixed.dvd_iff_one_le_factorization (Int.natAbs_ne_zero.2 hm)).1 h_diff_61
  have := one_le_specialization_factor hr wed_100
  omega

theorem weighted_specialization_bound (hM : prime_pow_dvd_eval_one_zero_condition) (hS : polynomial_conversion_condition) (hT : iterate_weight_inequality_condition) (hE : polynomial_relation_property) {d r : ℕ}
    {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d) (h_loc_14120 : exists_partial_specialization_lift F 1 0 ≠ 0) {x y : ℤ} (hy : 0 < y)
    (hxy : IsCoprime x y) (hm : exists_partial_specialization_lift F x y ≠ 0) (hr : 2 ≤ r) (j : level_polynomial_index (r ^ 2 + 1)) :
    eval (bivariate_coefficient_vector r F x y) (level_polynomial F (r ^ 2 + 1) j) = 0 := by
  obtain ⟨height_bound_prod, -⟩ := distinguished_term_of_homogeneous_lift hM hS hF h_loc_14120 hy.ne' hxy hm
  obtain ⟨hdvd, -⟩ := hE hT r (exists_partial_specialization_lift F 1 0) y (exists_partial_specialization_lift F x y) hr hm
  have h2 : bivariate_coefficient_vector r F x y (Sum.inl 2) = exists_partial_specialization_lift F x y := rfl
  rcases j with j | e
  · fin_cases j
    · show eval (bivariate_coefficient_vector r F x y) (X (Sum.inl 2) - rename (binary_variable_index (r ^ 2 + 1)) F) = 0
      have hc : bivariate_coefficient_vector r F x y ∘ binary_variable_index (r ^ 2 + 1) = ![x, y] := by
        funext i; fin_cases i <;> rfl
      rw [map_sub, eval_X, eval_rename, h2, hc, sub_eq_zero]
      rfl
    · show eval (bivariate_coefficient_vector r F x y) (X (Sum.inl 1) - X (Sum.inl 3) * X (Sum.inl 4)) = 0
      have h : y = (distinguished_relation_term (exists_partial_specialization_lift F 1 0) y (exists_partial_specialization_lift F x y) : ℤ) * (integer_parameter_bound (exists_partial_specialization_lift F 1 0) y (exists_partial_specialization_lift F x y) : ℤ) := by
        rw [← Nat.cast_mul, height_bound_prod, Int.natAbs_of_nonneg hy.le]
      rw [map_sub, map_mul, eval_X, eval_X, eval_X, sub_eq_zero]
      exact h
  · have hd : (integer_specialization_bound r e (exists_partial_specialization_lift F 1 0) y (exists_partial_specialization_lift F x y) : ℤ) ^ (e : ℕ) ∣ exists_partial_specialization_lift F x y := by
      rw [← Int.natAbs_dvd_natAbs]
      simpa [Int.natAbs_pow] using hdvd e
    have h0 : bivariate_coefficient_vector r F x y (Sum.inr (e, 0)) = (integer_specialization_bound r e (exists_partial_specialization_lift F 1 0) y (exists_partial_specialization_lift F x y) : ℤ) := by
      simp [bivariate_coefficient_vector]
    have h1 : bivariate_coefficient_vector r F x y (Sum.inr (e, 1)) =
        exists_partial_specialization_lift F x y / (integer_specialization_bound r e (exists_partial_specialization_lift F 1 0) y (exists_partial_specialization_lift F x y) : ℤ) ^ (e : ℕ) := by
      simp [bivariate_coefficient_vector]
    show eval (bivariate_coefficient_vector r F x y) (X (Sum.inl 2) - X (Sum.inr (e, 0)) ^ (e : ℕ) * X (Sum.inr (e, 1))) = 0
    rw [map_sub, map_mul, map_pow, eval_X, eval_X, eval_X, h0, h1, h2, Int.mul_ediv_cancel' hd, sub_self]

theorem coprime_specialization_estimate_1 (hM : prime_pow_dvd_eval_one_zero_condition) (hS : polynomial_conversion_condition) (hT : iterate_weight_inequality_condition) (hE : polynomial_relation_property) {d r : ℕ}
    {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d) (h_loc_14120 : exists_partial_specialization_lift F 1 0 ≠ 0) {x y : ℤ} (hy : 0 < y)
    (hxy : IsCoprime x y) (hm : exists_partial_specialization_lift F x y ≠ 0) (hr : 2 ≤ r) {B : ℝ} (hxB : derivation_finset_prod x ≤ B) (h_mem_824 : derivation_finset_prod y ≤ B)
    (h_le_1496 : derivation_finset_prod (exists_partial_specialization_lift F x y) ≤ B) (l : level_polynomial_data (r ^ 2 + 1)) : derivation_finset_prod (bivariate_coefficient_vector r F x y l) ≤ B := by
  obtain ⟨height_bound_prod, -⟩ := distinguished_term_of_homogeneous_lift hM hS hF h_loc_14120 hy.ne' hxy hm
  obtain ⟨hdvd, -⟩ := hE hT r (exists_partial_specialization_lift F 1 0) y (exists_partial_specialization_lift F x y) hr hm
  have hB0 : 0 ≤ B := le_trans (Real.log_nonneg (le_max_left _ _)) hxB
  rcases l with i | ⟨e, b⟩
  · fin_cases i
    · exact hxB
    · exact h_mem_824
    · exact h_le_1496
    · exact (integer_size_le_of_dvd_nat_abs hy.ne' (Dvd.intro _ height_bound_prod)).trans h_mem_824
    · exact (integer_size_le_of_dvd_nat_abs hy.ne' (Dvd.intro_left _ height_bound_prod)).trans h_mem_824
  · obtain rfl | rfl : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    · have h0 : bivariate_coefficient_vector r F x y (Sum.inr (e, 0)) = (integer_specialization_bound r e (exists_partial_specialization_lift F 1 0) y (exists_partial_specialization_lift F x y) : ℤ) := by
        simp [bivariate_coefficient_vector]
      rw [h0]
      rcases Nat.eq_zero_or_pos (e : ℕ) with he | he
      · rw [he, specialization_bound_zero_degree hM hS hF h_loc_14120    hy.ne' hxy hm (by omega)]
        simpa [derivation_finset_prod] using hB0
      · exact (integer_size_le_of_dvd_nat_abs hm ((dvd_pow_self    _ he.ne').trans (hdvd e))).trans h_le_1496
    · have h1 : bivariate_coefficient_vector r F x y (Sum.inr (e, 1)) =
          exists_partial_specialization_lift F x y / (integer_specialization_bound r e (exists_partial_specialization_lift F 1 0) y (exists_partial_specialization_lift F x y) : ℤ) ^ (e : ℕ) := by
        simp [bivariate_coefficient_vector]
      rw [h1]
      exact (integer_bound_mono (Int.abs_ediv_le_abs   _ _)).trans h_le_1496

theorem coprime_specialization_estimate (hM : prime_pow_dvd_eval_one_zero_condition) (hS : polynomial_conversion_condition) {d r : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    (hF : F.IsHomogeneous d) (h_loc_14120 : exists_partial_specialization_lift F 1 0 ≠ 0) {x y : ℤ} (hx : 0 < x) (hy : 0 < y) (hxy : IsCoprime x y)
    (hm : exists_partial_specialization_lift F x y ≠ 0) (j : ℕ) (f : bounded_index_type (r ^ 2 + 1)) :
    0 < eval (bivariate_coefficient_vector r F x y) (auxiliary_substitution (r ^ 2 + 1) j f) := by
  obtain ⟨height_bound_prod, -⟩ := distinguished_term_of_homogeneous_lift hM hS hF h_loc_14120 hy.ne' hxy hm
  have hu0 : 0 < distinguished_relation_term (exists_partial_specialization_lift F 1 0) y (exists_partial_specialization_lift F x y) := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_mul] at height_bound_prod
    exact (Int.natAbs_pos.2 hy.ne').ne height_bound_prod
  rcases j with _ | j <;> rcases f with i | e
  · fin_cases i <;> simp [auxiliary_substitution, bivariate_coefficient_vector, hu0]
  · simp [auxiliary_substitution, bivariate_coefficient_vector, integer_specialization_bound_pos]
  · fin_cases i <;> simp [auxiliary_substitution, bivariate_coefficient_vector, hx, hy]
  · simp [auxiliary_substitution]

theorem pairwise_coprime_specializations (hS : polynomial_conversion_condition) (hT : iterate_weight_inequality_condition) (hE : polynomial_relation_property) {r : ℕ}
    {F : MvPolynomial (Fin 2) ℤ} {x y : ℤ} (hxy : IsCoprime x y) (hm : exists_partial_specialization_lift F x y ≠ 0) (hr : 2 ≤ r) (j : ℕ) :
    Pairwise fun f f' : bounded_index_type (r ^ 2 + 1) =>
      IsCoprime (eval (bivariate_coefficient_vector r F x y) (auxiliary_substitution (r ^ 2 + 1) j f))
        (eval (bivariate_coefficient_vector r F x y) (auxiliary_substitution (r ^ 2 + 1) j f')) := by
  obtain ⟨-, h_loc_108, h_loc_1940⟩ := hE hT r (exists_partial_specialization_lift F 1 0) y (exists_partial_specialization_lift F x y) hr hm
  intro f f' hff
  rcases j with _ | j <;> rcases f with i | e <;> rcases f' with i' | e'
  · fin_cases i <;> fin_cases i' <;> simp [auxiliary_substitution, bivariate_coefficient_vector, isCoprime_one_left, isCoprime_one_right] at hff ⊢
  · fin_cases i <;> simp [auxiliary_substitution, bivariate_coefficient_vector, isCoprime_one_left]
    exact (h_loc_1940 e').symm
  · fin_cases i' <;> simp [auxiliary_substitution, bivariate_coefficient_vector, isCoprime_one_right]
    exact h_loc_1940 e
  · simp [auxiliary_substitution, bivariate_coefficient_vector]
    exact h_loc_108 _ _ fun h => hff (congrArg Sum.inr (Fin.ext h))
  · fin_cases i <;> fin_cases i' <;> simp [auxiliary_substitution, bivariate_coefficient_vector] at hff ⊢
    · exact hxy
    · exact hxy.symm
  · simp [auxiliary_substitution, isCoprime_one_right]
  · simp [auxiliary_substitution, isCoprime_one_left]
  · simp [auxiliary_substitution, isCoprime_one_left]

end w_arith.Roth_1
