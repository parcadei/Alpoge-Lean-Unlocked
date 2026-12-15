import Mathlib
import P.PowDvdOfMemSupSpan_M24465
import P.ExistsIntegralCommutatorExpansion_M60321

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.M.IntegralGenerators_1

open Polynomial

noncomputable section

section Coeff

variable {exists_integral_lift_of_integer : Type} [Field exists_integral_lift_of_integer]

theorem coeff_square_mul_derivative (G : (exists_integral_lift_of_integer[X])[X]) (i : ℕ) :
    ((X : (exists_integral_lift_of_integer[X])[X]) ^ 2 * derivative G).coeff i = ((i : exists_integral_lift_of_integer[X]) - 1) * (X * G).coeff i := by
  rcases i with _ | _ | j
  · rw [coeff_X_pow_mul', if_neg (by omega), coeff_X_mul_zero]; simp
  · rw [coeff_X_pow_mul', if_neg (by omega)]; simp
  · rw [coeff_X_pow_mul', if_pos (by omega), coeff_X_mul, coeff_derivative]
    push_cast; ring_nf

theorem polynomial_coefficient_recurrence (G : (exists_integral_lift_of_integer[X])[X]) (i : ℕ) :
    (transform_nested_polynomial G).coeff i = 2 * X * (X - 1) * derivative (G.coeff i)
      - (X ^ 2 - X) * (G.coeff (i + 1) * ((i : exists_integral_lift_of_integer[X]) + 1)) - ((i : exists_integral_lift_of_integer[X]) - 1) * (X * G).coeff i := by
  rw [transform_nested_polynomial, coeff_sub, coeff_C_mul, coeff_transform_bivariate, add_mul, coeff_add, coeff_C_mul, coeff_derivative,
    coeff_square_mul_derivative]
  ring

theorem coeff_linear_factor_mul_1 (G : (exists_integral_lift_of_integer[X])[X]) (b c : exists_integral_lift_of_integer[X]) (i : ℕ) :
    ((C b - C c * X) * G).coeff i = b * G.coeff i - c * (X * G).coeff i := by
  rw [sub_mul, coeff_sub, coeff_C_mul, mul_assoc, coeff_C_mul]

end Coeff

section IntegralMatrixHypotheses

variable {exists_integral_lift_of_integer K : Type} [Field exists_integral_lift_of_integer] [Field K] [Algebra exists_integral_lift_of_integer K]

theorem primitive_polynomial_degree_constraint (l r : K) (G : (exists_integral_lift_of_integer[X])[X]) (hG : G ≠ 0) (exi_115 : ev l r G = 0)
    (hm1 : 1 ≤ G.natDegree)
    (stable_subspace_of_commuting_span : ∀ H : (exists_integral_lift_of_integer[X])[X], ev l r H = 0 → H.natDegree < G.natDegree → H = 0)
    (hprim : ∀ c : exists_integral_lift_of_integer[X], C c ∣ G → IsUnit c) (hL : ev l r (transform_nested_polynomial G) = 0) :
    ∃ b : exists_integral_lift_of_integer[X], transform_nested_polynomial G = (C b - C (G.natDegree : exists_integral_lift_of_integer[X]) * X) * G := by
  set m := G.natDegree with hm
  set g := G.leadingCoeff with hg
  have hg0 : g ≠ 0 := leadingCoeff_ne_zero.mpr hG
  set H := transform_nested_polynomial G + C (m : exists_integral_lift_of_integer[X]) * X * G with hH
  have h_loc_1738 : ∀ i, m < i → H.coeff i = 0 := by
    intro i hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [hH, coeff_add, polynomial_coefficient_recurrence, show C (m : exists_integral_lift_of_integer[X]) * X * G = C (m : exists_integral_lift_of_integer[X]) * (X * G) by ring,
      coeff_C_mul, coeff_X_mul,
      coeff_eq_zero_of_natDegree_lt (show m < j + 1 by omega),
      coeff_eq_zero_of_natDegree_lt (show m < j + 1 + 1 by omega)]
    by_cases hj : j = m
    · subst hj; simp only [derivative_zero, mul_zero, zero_mul, sub_zero]; push_cast; ring
    · rw [coeff_eq_zero_of_natDegree_lt (show m < j by omega)]; simp
  have h_loc_20960 : H.natDegree ≤ m := natDegree_le_iff_coeff_eq_zero.mpr h_loc_1738
  have h_ne_zero_1038 : ev l r H = 0 := by
    rw [hH, ev_add, ev_mul_congr, ev_mul_congr, hL, exi_115]; simp
  set H' := C g * H - C (H.coeff m) * G with h_le_7456
  have h_loc_6605 : ev l r H' = 0 := by
    rw [h_le_7456, eval_aeval_sum_option, ev_mul_congr, ev_mul_congr, h_ne_zero_1038, exi_115]; simp
  have h_lt_122 : ∀ i, m - 1 < i → H'.coeff i = 0 := by
    intro i hi
    rw [h_le_7456, coeff_sub, coeff_C_mul, coeff_C_mul]
    by_cases has_fderiv_at_im_of_has_deriv_at : i = m
    · subst has_fderiv_at_im_of_has_deriv_at
      have : G.coeff m = g := by rw [hg, hm]; rfl
      rw [this]; ring
    · rw [h_loc_1738 i (by omega), coeff_eq_zero_of_natDegree_lt (show G.natDegree < i by omega)]; ring
  have measure_consistency : H' = 0 := stable_subspace_of_commuting_span H' h_loc_6605 (by
    have := natDegree_le_iff_coeff_eq_zero.mpr h_lt_122
    omega)
  have height_ratio_le : C g ∣ C (H.coeff m) * G := ⟨H, by rw [h_le_7456, sub_eq_zero] at measure_consistency; rw [measure_consistency]⟩
  obtain ⟨b, hb⟩ := pow_dvd_of_mem_sup_span G hprim g hg0 (H.coeff m) height_ratio_le
  refine ⟨b, ?_⟩
  have h1 : C g * H = C g * (C b * G) := by
    rw [h_le_7456, sub_eq_zero] at measure_consistency; rw [measure_consistency, hb, C_mul, mul_assoc]
  have h2 : H = C b * G := mul_left_cancel₀ (by simpa using hg0) h1
  rw [hH] at h2
  linear_combination h2

end IntegralMatrixHypotheses

section Pure

variable {exists_integral_lift_of_integer : Type} [Field exists_integral_lift_of_integer]

theorem box_divisibility_of_separation (p : exists_integral_lift_of_integer[X]) (n : ℕ) : (2 * X * (X - 1) * derivative p).coeff (n + 1) =
    2 * ((n : exists_integral_lift_of_integer) * p.coeff n - ((n : exists_integral_lift_of_integer) + 1) * p.coeff (n + 1)) := by
  have e : (2 * X * (X - 1) * derivative p : exists_integral_lift_of_integer[X]) =
      C 2 * (X ^ 2 * derivative p) - C 2 * (X * derivative p) := by simp only [map_ofNat]; ring
  rw [e, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul', coeff_X_mul, coeff_derivative]
  rcases n with _ | n
  · simp [coeff_derivative]
  · rw [if_pos (by omega), coeff_derivative]
    simp only [show n + 1 + 1 - 2 = n by omega]
    push_cast; ring

theorem constant_coeff_legendre_derivative_zero (p : exists_integral_lift_of_integer[X]) : (2 * X * (X - 1) * derivative p).coeff 0 = 0 := by
  simp [mul_coeff_zero]

theorem is_term_grouped_coefficients (q : exists_integral_lift_of_integer[X]) (n : ℕ) : ((X ^ 2 - X) * q).coeff (n + 1) = (X * q).coeff n - q.coeff n := by
  rw [sub_mul, coeff_sub, pow_two, mul_assoc, coeff_X_mul, coeff_X_mul]

theorem constant_coeff_quadratic_mul_zero (q : exists_integral_lift_of_integer[X]) : ((X ^ 2 - X) * q).coeff 0 = 0 := by
  simp [mul_coeff_zero]

variable (G : (exists_integral_lift_of_integer[X])[X]) (b : exists_integral_lift_of_integer[X])

theorem coeff_derivative_recurrence (h_ne_zero_1086 : transform_nested_polynomial G = (C b - C (G.natDegree : exists_integral_lift_of_integer[X]) * X) * G) (i : ℕ) :
    2 * X * (X - 1) * derivative (G.coeff i) - (X ^ 2 - X) * (C ((i : exists_integral_lift_of_integer) + 1) * G.coeff (i + 1))
      - C ((i : exists_integral_lift_of_integer) - 1) * (X * G).coeff i
      = b * G.coeff i - C (G.natDegree : exists_integral_lift_of_integer) * (X * G).coeff i := by
  have h := congrArg (fun p => p.coeff i) h_ne_zero_1086
  simp only [polynomial_coefficient_recurrence, coeff_linear_factor_mul_1] at h
  simp only [map_add, map_sub, map_natCast, map_one]
  linear_combination h

theorem eval_eq_zero_of_idempotent (hprim : ∀ c : exists_integral_lift_of_integer[X], C c ∣ G → IsUnit c)
    (h_ne_zero_1086 : transform_nested_polynomial G = (C b - C (G.natDegree : exists_integral_lift_of_integer[X]) * X) * G) (c : exists_integral_lift_of_integer) (hc : c * (c - 1) = 0) :
    b.eval c = 0 := by
  have hex : ∃ i, (G.coeff i).eval c ≠ 0 := by
    by_contra szp_100
    simp only [not_exists, not_not] at szp_100
    have : C (X - C c) ∣ G := (C_dvd_iff_dvd_coeff _ _).mpr (fun i => dvd_iff_isRoot.mpr (szp_100 i))
    exact not_isUnit_X_sub_C c (hprim _ this)
  classical
  obtain ⟨j, hj, h_arg_3068⟩ : ∃ j, (G.coeff j).eval c ≠ 0 ∧ ∀ i < j, (G.coeff i).eval c = 0 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => not_not.mp (Nat.find_min hex hi)⟩
  have hxg : ((X * G).coeff j).eval c = 0 := by
    rcases j with _ | j'
    · simp
    · rw [coeff_X_mul]; exact h_arg_3068 j' (by omega)
  have h := congrArg (eval c) (coeff_derivative_recurrence G b h_ne_zero_1086 j)
  simp only [eval_sub, eval_mul, eval_X, eval_pow, eval_ofNat, eval_C, eval_one, hxg] at h
  have h3 : b.eval c * (G.coeff j).eval c = 0 := by
    linear_combination (-1 : exists_integral_lift_of_integer) * h + (2 * eval c (derivative (G.coeff j))
      - (((j : exists_integral_lift_of_integer) + 1) * eval c (G.coeff (j + 1)))) * hc
  exact (mul_eq_zero.mp h3).resolve_right hj

end Pure

section h_arg_11970

variable {exists_integral_lift_of_integer : Type} [Field exists_integral_lift_of_integer] (G : (exists_integral_lift_of_integer[X])[X])

theorem exists_nonzero_weighted_fiber (hG : G ≠ 0) : ∃ k i₀ : ℕ, (∀ i, G.coeff i ≠ 0 → (G.coeff i).natDegree + i ≤ k) ∧
    G.coeff i₀ ≠ 0 ∧ (G.coeff i₀).natDegree + i₀ = k := by
  obtain ⟨i₀, hi₀, matrix_comparison_of_local_data⟩ := Finset.exists_mem_eq_sup G.support (support_nonempty.mpr hG)
    (fun i => (G.coeff i).natDegree + i)
  refine ⟨_, i₀, fun i hi => ?_, mem_support_iff.mp hi₀, matrix_comparison_of_local_data.symm⟩
  exact Finset.le_sup (f := fun i => (G.coeff i).natDegree + i) (mem_support_iff.mpr hi)

theorem nested_coeff_shift_zero (k : ℕ) (hk : ∀ i, G.coeff i ≠ 0 → (G.coeff i).natDegree + i ≤ k) (i n : ℕ)
    (h : k + 1 < n + i) : ((X * G).coeff i).coeff n = 0 := by
  rcases i with _ | j
  · simp
  · rw [coeff_X_mul]
    by_cases hj : G.coeff j = 0
    · simp [hj]
    · exact coeff_eq_zero_of_natDegree_lt (by have := hk j hj; omega)

theorem eq_zero_of_derivation_relation (b : exists_integral_lift_of_integer[X]) (h_ne_zero_1086 : transform_nested_polynomial G = (C b - C (G.natDegree : exists_integral_lift_of_integer[X]) * X) * G) (hG : G ≠ 0)
    (analytic_polynomial_condition_of_special_linear : b.eval 0 = 0) (hb1 : b.eval 1 = 0) : b = 0 := by
  by_contra hb
  have hb2 : 2 ≤ b.natDegree := by
    by_contra h
    have e := eq_X_add_C_of_natDegree_le_one (show b.natDegree ≤ 1 by omega)
    rw [e] at analytic_polynomial_condition_of_special_linear hb1 hb
    simp at analytic_polynomial_condition_of_special_linear hb1
    rw [analytic_polynomial_condition_of_special_linear, add_zero] at hb1
    apply hb; rw [analytic_polynomial_condition_of_special_linear, hb1]; simp
  obtain ⟨k, i₀, hk, hgi, matrix_comparison_of_local_data⟩ := exists_nonzero_weighted_fiber G hG
  set d := (G.coeff i₀).natDegree with hd
  have h := congrArg (fun p => p.coeff (b.natDegree + d)) (coeff_derivative_recurrence G b h_ne_zero_1086 i₀)
  simp only [coeff_sub, coeff_C_mul] at h
  have t1 : (2 * X * (X - 1) * derivative (G.coeff i₀)).coeff (b.natDegree + d) = 0 := by
    by_cases has_matrix_derivative_at_ratio : d = 0
    · rw [eq_C_of_natDegree_eq_zero has_matrix_derivative_at_ratio]; simp
    · apply coeff_eq_zero_of_natDegree_lt
      have e1 : (2 * X * (X - 1) : exists_integral_lift_of_integer[X]).natDegree ≤ 2 := by compute_degree
      have e2 := natDegree_derivative_le (G.coeff i₀)
      have spe_100 := natDegree_mul_le (p := (2 * X * (X - 1) : exists_integral_lift_of_integer[X])) (q := derivative (G.coeff i₀))
      omega
  have t2 : ((X ^ 2 - X) * (C ((i₀ : exists_integral_lift_of_integer) + 1) * G.coeff (i₀ + 1))).coeff (b.natDegree + d) = 0 := by
    by_cases hz : G.coeff (i₀ + 1) = 0
    · simp [hz]
    · apply coeff_eq_zero_of_natDegree_lt
      have e1 : (X ^ 2 - X : exists_integral_lift_of_integer[X]).natDegree ≤ 2 := by compute_degree
      have e2 := natDegree_C_mul_le ((i₀ : exists_integral_lift_of_integer) + 1) (G.coeff (i₀ + 1))
      have spe_100 := natDegree_mul_le (p := (X ^ 2 - X : exists_integral_lift_of_integer[X])) (q := C ((i₀ : exists_integral_lift_of_integer) + 1) * G.coeff (i₀ + 1))
      have finite_prime_condition_of_max_valuation_diff := hk (i₀ + 1) hz
      omega
  have matrix_submodule_bound_combined := nested_coeff_shift_zero G k hk i₀ (b.natDegree + d) (by omega)
  have integral_base_of_positive_level : (b * G.coeff i₀).coeff (b.natDegree + d) = b.leadingCoeff * (G.coeff i₀).leadingCoeff := by
    rw [hd]; exact coeff_mul_degree_add_degree _ _
  rw [t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level] at h
  simp at h
  rcases h with h | h
  · exact hb h
  · exact hgi h

end h_arg_11970

section Top

variable {exists_integral_lift_of_integer : Type} [Field exists_integral_lift_of_integer] [CharZero exists_integral_lift_of_integer] (G : (exists_integral_lift_of_integer[X])[X])

theorem positive_degree_equation_impossible (h_ne_zero_1086 : transform_nested_polynomial G = (C 0 - C (G.natDegree : exists_integral_lift_of_integer[X]) * X) * G) (hG : G ≠ 0)
    (hm1 : 1 ≤ G.natDegree) : False := by
  obtain ⟨k, i₀, hk, hgi, matrix_comparison_of_local_data⟩ := exists_nonzero_weighted_fiber G hG
  set m := G.natDegree with hm
  have constraint_indicator_product : ∀ i n, k < n + i → (G.coeff i).coeff n = 0 := by
    intro i n h
    by_cases hi : G.coeff i = 0
    · simp [hi]
    · exact coeff_eq_zero_of_natDegree_lt (by have := hk i hi; omega)
  have uniform_intermediate_valuation_condition_1 : m ≤ k := by
    have hgm : G.coeff m ≠ 0 := leadingCoeff_ne_zero.mpr hG
    have := hk m hgm; omega
  have inverse_matrix_relations : ∀ i, 2 * X * (X - 1) * derivative (G.coeff i)
      - (X ^ 2 - X) * (C ((i : exists_integral_lift_of_integer) + 1) * G.coeff (i + 1))
      - C ((i : exists_integral_lift_of_integer) - 1) * (X * G).coeff i + C (m : exists_integral_lift_of_integer) * (X * G).coeff i = 0 := by
    intro i; linear_combination coeff_derivative_recurrence G 0 h_ne_zero_1086 i
  set a : ℕ → exists_integral_lift_of_integer := fun i => (G.coeff i).coeff (k - i) with ha
  have h_loc_15676 : ∀ j, k < j → a j = 0 := fun j hj => constraint_indicator_product j (k - j) (by omega)
  have hXC : ∀ (c : exists_integral_lift_of_integer) (p : exists_integral_lift_of_integer[X]) (n : ℕ), (X * (C c * p)).coeff n = c * (X * p).coeff n := by
    intro c p n; rw [show X * (C c * p) = C c * (X * p) by ring, coeff_C_mul]
  have h_loc_2332 : ∀ i, (X * G.coeff i).coeff (k + 1 - i) = a i := by
    intro i
    by_cases hi : k + 1 - i = 0
    · rw [hi, coeff_X_mul_zero]; exact (h_loc_15676 i (by omega)).symm
    · obtain ⟨n, hn⟩ : ∃ n, k + 1 - i = n + 1 := ⟨k - i, by omega⟩
      rw [hn, coeff_X_mul]; simp only [ha]; congr 1; omega
  have local_pair_relation : 2 * (k : exists_integral_lift_of_integer) * a 0 - a 1 = 0 := by
    obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have h := congrArg (fun p => p.coeff (k + 1)) (inverse_matrix_relations 0)
    simp only [coeff_add, coeff_sub, coeff_zero, box_divisibility_of_separation, is_term_grouped_coefficients, coeff_C_mul, coeff_X_mul_zero, hXC] at h
    have e1 := h_loc_2332 1
    rw [constraint_indicator_product 0 (k + 1) (by omega), constraint_indicator_product (0 + 1) k (by omega), show k + 1 - 1 = k by omega] at *
    simp only [ha, Nat.sub_zero] at e1 ⊢
    rw [e1] at h
    linear_combination h
  have RationalSymplecticTransport : ∀ j, 2 * ((k : exists_integral_lift_of_integer) - j - 1) * a (j + 1) - ((j : exists_integral_lift_of_integer) + 2) * a (j + 2)
      + ((m : exists_integral_lift_of_integer) - j) * a j = 0 := by
    intro j
    by_cases hjk : k < j
    · rw [h_loc_15676 j hjk, h_loc_15676 (j + 1) (by omega), h_loc_15676 (j + 2) (by omega)]; ring
    by_cases h_lt_250 : j = k
    · subst h_lt_250
      have h := congrArg (fun p => p.coeff 0) (inverse_matrix_relations (j + 1))
      simp only [coeff_add, coeff_sub, constant_coeff_legendre_derivative_zero, constant_coeff_quadratic_mul_zero, coeff_C_mul, coeff_X_mul, coeff_zero] at h
      rw [h_loc_15676 (j + 1) (by omega), h_loc_15676 (j + 2) (by omega)]
      have e : a j = (G.coeff j).coeff 0 := by simp [ha]
      rw [e]; push_cast at h ⊢; linear_combination h
    obtain ⟨n, hn⟩ : ∃ n, k = n + j + 1 := ⟨k - j - 1, by omega⟩
    have h := congrArg (fun p => p.coeff (n + 1)) (inverse_matrix_relations (j + 1))
    simp only [coeff_add, coeff_sub, box_divisibility_of_separation, is_term_grouped_coefficients, coeff_C_mul, hXC, coeff_X_mul, coeff_zero] at h
    have e1 : (X * G.coeff (j + 1 + 1)).coeff n = a (j + 2) := by
      rw [show n = k + 1 - (j + 2) by omega]; exact h_loc_2332 (j + 2)
    have e2 : (G.coeff (j + 1)).coeff n = a (j + 1) := by simp only [ha]; congr 1; omega
    have spe_100 : (G.coeff (j + 1)).coeff (n + 1) = 0 := constraint_indicator_product _ _ (by omega)
    have finite_prime_condition_of_max_valuation_diff : (G.coeff (j + 1 + 1)).coeff n = 0 := constraint_indicator_product _ _ (by omega)
    have integral_polynomial_hypothesis_of_aux_conditions : (G.coeff j).coeff (n + 1) = a j := by simp only [ha]; congr 1; omega
    rw [e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions] at h
    have hn' : (n : exists_integral_lift_of_integer) = (k : exists_integral_lift_of_integer) - j - 1 := by rw [hn]; push_cast; ring
    rw [hn'] at h; push_cast at h ⊢; linear_combination h
  set A : exists_integral_lift_of_integer[X] := ∑ i ∈ Finset.range (k + 2), monomial i (a i) with h_arg_14139
  have h_loc_13737 : ∀ j, A.coeff j = a j := by
    intro j
    simp only [h_arg_14139, finsetSum_coeff, coeff_monomial]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · intro hj; simp only [Finset.mem_range, not_lt] at hj; simp [h_loc_15676 j (by omega)]
  have hA : (X + C 1) ^ 2 * derivative A = (C (2 * (k : exists_integral_lift_of_integer)) + C (m : exists_integral_lift_of_integer) * X) * A := by
    have e : (X + C (1 : exists_integral_lift_of_integer)) ^ 2 * derivative A =
        X ^ 2 * derivative A + C 2 * (X * derivative A) + derivative A := by
      simp only [map_one, map_ofNat]; ring
    rw [e]
    ext j
    simp only [coeff_add, coeff_C_mul, add_mul, mul_assoc]
    rcases j with _ | _ | t
    · simp [coeff_derivative, h_loc_13737]
      linear_combination -local_pair_relation
    · simp [coeff_X_pow_mul', coeff_derivative, h_loc_13737, coeff_X_mul]
      linear_combination -(RationalSymplecticTransport 0)
    · rw [coeff_X_pow_mul', if_pos (by omega)]
      simp [coeff_derivative, h_loc_13737, coeff_X_mul]
      have := RationalSymplecticTransport (t + 1)
      push_cast at this ⊢
      linear_combination -this
  have h_ne_zero_861 : A ≠ 0 := by
    intro h0
    have := h_loc_13737 i₀
    rw [h0, coeff_zero] at this
    have e : a i₀ = (G.coeff i₀).leadingCoeff := by
      simp only [ha, leadingCoeff]; congr 1; omega
    exact leadingCoeff_ne_zero.mpr hgi (e ▸ this.symm)
  refine no_solution_polynomial_differential_equation A h_ne_zero_861 (2 * (k : exists_integral_lift_of_integer)) (m : exists_integral_lift_of_integer) hA ?_
  have e : (2 * (k : exists_integral_lift_of_integer) - m) = ((2 * k - m : ℕ) : exists_integral_lift_of_integer) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [e]; exact_mod_cast (show 2 * k - m ≠ 0 by omega)

end Top

section Main

theorem polynomial_field_criterion_4 : matrix_field_condition_3 := by
  intro exists_integral_lift_of_integer K _ _ _ _ s exists_continuous_polynomial_divided_difference l hS r h_loc_19846
  obtain ⟨-, hfin, hdl, -, -⟩ := hS
  have hl := transcendental_of_derivation_ne_zero exists_continuous_polynomial_divided_difference l hdl
  have hinj : Function.Injective (aeval l : exists_integral_lift_of_integer[X] →ₐ[exists_integral_lift_of_integer] K) := transcendental_iff_injective.mp hl
  obtain ⟨period_function_space, hne_106, h_loc_5497⟩ := exists_relation_of_general_position l r hl (algebraic_over_adjoin_singleton s l hfin hl r)
  classical
  have hex : ∃ m, ∃ G : (exists_integral_lift_of_integer[X])[X], G ≠ 0 ∧ ev l r G = 0 ∧ G.natDegree = m :=
    ⟨_, period_function_space, hne_106, h_loc_5497, rfl⟩
  have h_exists_9 : ∃ d, ∃ G : (exists_integral_lift_of_integer[X])[X], (G ≠ 0 ∧ ev l r G = 0 ∧ G.natDegree = Nat.find hex) ∧
      G.leadingCoeff.natDegree = d := by
    obtain ⟨G, hG⟩ := Nat.find_spec hex; exact ⟨_, G, hG, rfl⟩
  obtain ⟨G, ⟨hG, exi_115, hm⟩, hd⟩ := Nat.find_spec h_exists_9
  have stable_subspace_of_commuting_span : ∀ H : (exists_integral_lift_of_integer[X])[X], ev l r H = 0 → H.natDegree < G.natDegree → H = 0 := by
    intro H hH hlt
    by_contra h_ne_zero_173
    rw [hm] at hlt
    exact Nat.find_min hex hlt ⟨H, h_ne_zero_173, hH, rfl⟩
  have hprim : ∀ c : exists_integral_lift_of_integer[X], C c ∣ G → IsUnit c := by
    rintro c ⟨extend_with_witnesses, continuous_matrix_eq⟩
    have hc0 : c ≠ 0 := by rintro rfl; simp at continuous_matrix_eq; exact hG continuous_matrix_eq
    have h_le_7418 : extend_with_witnesses ≠ 0 := by rintro rfl; simp at continuous_matrix_eq; exact hG continuous_matrix_eq
    have h_lt_42 : ev l r extend_with_witnesses = 0 := by
      rw [continuous_matrix_eq, ev_mul_congr, ev_const] at exi_115
      exact (mul_eq_zero.mp exi_115).resolve_left (fun h => hc0 (hinj (by rw [h, map_zero])))
    have h_loc_18111 : extend_with_witnesses.natDegree = Nat.find hex := by rw [← hm, continuous_matrix_eq, natDegree_C_mul hc0]
    have hlc : G.leadingCoeff.natDegree = c.natDegree + extend_with_witnesses.leadingCoeff.natDegree := by
      rw [continuous_matrix_eq, leadingCoeff_mul, leadingCoeff_C, natDegree_mul hc0 (leadingCoeff_ne_zero.mpr h_le_7418)]
    have h1 := Nat.find_min' h_exists_9 ⟨extend_with_witnesses, ⟨h_le_7418, h_lt_42, h_loc_18111⟩, rfl⟩
    have hc : c.natDegree = 0 := by omega
    rw [natDegree_eq_zero] at hc
    obtain ⟨c0, rfl⟩ := hc
    have : c0 ≠ 0 := by rintro rfl; exact hc0 (by simp)
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr this)
  have hm1 : 1 ≤ G.natDegree := by
    by_contra h0
    have h_loc_19828 : G.natDegree = 0 := by omega
    rw [eq_C_of_natDegree_eq_zero h_loc_19828, ev_const] at exi_115
    have : G.coeff 0 = 0 := hinj (by rw [exi_115, map_zero])
    exact hG (by rw [eq_C_of_natDegree_eq_zero h_loc_19828, this, map_zero])
  have hL := derivation_relation_of_eval_eq_zero exists_continuous_polynomial_divided_difference l r hdl h_loc_19846 G exi_115
  obtain ⟨b, hb⟩ := primitive_polynomial_degree_constraint l r G hG exi_115 hm1 stable_subspace_of_commuting_span hprim hL
  have analytic_polynomial_condition_of_special_linear := eval_eq_zero_of_idempotent G b hprim hb 0 (by ring)
  have hb1 := eval_eq_zero_of_idempotent G b hprim hb 1 (by ring)
  have hbz := eq_zero_of_derivation_relation G b hb hG analytic_polynomial_condition_of_special_linear hb1
  rw [hbz] at hb
  exact positive_degree_equation_impossible G hb hG hm1

theorem analytic_indices_of_lie_functionals (hM2 : lie_word_functionals) : lie_word_functional_list := analytic_indices_of_field_criterion hM2 polynomial_field_criterion_4

end Main

end

end residue_matrix_condition_6.M.IntegralGenerators_1
