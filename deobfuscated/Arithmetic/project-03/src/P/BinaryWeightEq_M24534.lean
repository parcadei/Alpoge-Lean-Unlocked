module
public import P.DyadicScaleBounds_M53251
public import Q.ExistsBoundedCounterexampleCondition_M18194

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.NaturalScalarFamilyCondition
open MvPolynomial MultivariatePolynomial_2.PolynomialRelations_4

private theorem binary_weight_eq (a b : ℕ) (u : Fin 2 →₀ ℕ) :
    Finsupp.weight (w_arith.Roth_1.wt a b) u = u 0 * a + u 1 * b := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp [Fin.sum_univ_two, w_arith.Roth_1.wt]

private theorem weighted_homogeneous_left_of_mul {σ K : Type*} [Field K] {w : σ → ℕ}
    {P Q : MvPolynomial σ K} {n : ℕ} (h : (P * Q).IsWeightedHomogeneous w n) (h0 : P * Q ≠ 0) :
    ∃ k, P.IsWeightedHomogeneous w k := by
  classical
  have hP : P ≠ 0 := left_ne_zero_of_mul h0
  have hQ : Q ≠ 0 := right_ne_zero_of_mul h0
  have h_loc_3506 : exists_homogenization w P ≠ 0 := fun e => hP (zero_of_homogenization_zero e)
  have h_loc_12673 : exists_homogenization w Q ≠ 0 := fun e => hQ (zero_of_homogenization_zero e)
  have h_monic_17 : exists_homogenization w P * exists_homogenization w Q = Polynomial.monomial n (P * Q) := by
    rw [← map_mul]
    refine Polynomial.ext fun j => ?_
    rw [homogenization_coeff, Polynomial.coeff_monomial]
    split_ifs with hj
    · subst hj
      exact h.weightedHomogeneousComponent_same
    · exact h.weightedHomogeneousComponent_ne j (fun e => hj e.symm)
  have exists_weighted_homogeneous_monic_relation : (exists_homogenization w P).natDegree + (exists_homogenization w Q).natDegree = n := by
    rw [← Polynomial.natDegree_mul h_loc_3506 h_loc_12673, h_monic_17, Polynomial.natDegree_monomial, if_neg h0]
  have trace_bound_of_entry_bounds : (exists_homogenization w P).natTrailingDegree + (exists_homogenization w Q).natTrailingDegree = n := by
    rw [← Polynomial.natTrailingDegree_mul h_loc_3506 h_loc_12673, h_monic_17, Polynomial.natTrailingDegree_monomial h0]
  have h1 := Polynomial.natTrailingDegree_le_natDegree (p := exists_homogenization w P)
  have h2 := Polynomial.natTrailingDegree_le_natDegree (p := exists_homogenization w Q)
  refine ⟨(exists_homogenization w P).natDegree, fun d hd => ?_⟩
  have hc : (exists_homogenization w P).coeff (Finsupp.weight w d) ≠ 0 := by
    rw [homogenization_coeff]
    intro e
    have e' := MultivariatePolynomial_2.coeff_congr_1 d e
    rw [coeff_weightedHomogeneousComponent, if_pos rfl, MultivariatePolynomial_2.coeff_zero_mem_weight_filtration] at e'
    exact hd e'
  have h3 := Polynomial.natTrailingDegree_le_of_ne_zero hc
  have h4 := Polynomial.le_natDegree_of_ne_zero hc
  omega

private theorem eq_constant_of_weighted_degree_zero {K : Type*} [CommRing K] {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {P : MvPolynomial (Fin 2) K} (hP : P.IsWeightedHomogeneous (w_arith.Roth_1.wt a b) 0) :
    P = C (P.coeff 0) := by
  classical
  ext u
  rw [coeff_C]
  split_ifs with hu
  · rw [hu]
  · by_contra eva_108
    have hw := hP eva_108
    rw [binary_weight_eq] at hw
    have h0 : u 0 = 0 := by
      rcases Nat.eq_zero_or_pos (u 0) with h | h
      · exact h
      · have := Nat.mul_pos h ha
        omega
    have h1 : u 1 = 0 := by
      rcases Nat.eq_zero_or_pos (u 1) with h | h
      · exact h
      · have := Nat.mul_pos h hb
        omega
    exact hu (Finsupp.ext (Fin.forall_fin_two.2 ⟨by simp [h0], by simp [h1]⟩))

private theorem eval_int_cast_map {K : Type*} [CommRing K] (x : Fin 2 → ℤ) (P : MvPolynomial (Fin 2) ℤ) :
    eval (fun i => (x i : K)) (map (Int.castRingHom K) P) = ((eval x P : ℤ) : K) := by
  induction P using MvPolynomial.induction_on <;> simp_all

theorem auxiliary_polynomial_estimate_1 : weighted_polynomial_condition_4 := by
  intro p _ a b δ Φ x hD _ _ hx
  classical
  have ha : 0 < a := hD.pos
  have hb : 0 < b := lt_of_lt_of_le hD.pos hD.le
  have hxK : ((x 0 : preserves_product_and_polynomial p) * (x 1 : preserves_product_and_polynomial p)) * ((eval x Φ : ℤ) : preserves_product_and_polynomial p) ≠ 0 := by
    intro h0
    apply hx
    rw [← CharP.intCast_eq_zero_iff (preserves_product_and_polynomial p) p]
    push_cast
    exact h0
  have h_ne_zero_926 := mul_ne_zero_iff.1 (mul_ne_zero_iff.1 hxK).1
  have h_diff_47 := (mul_ne_zero_iff.1 hxK).2
  have c1 : ((x 1 : preserves_product_and_polynomial p)) ^ a ≠ 0 := pow_ne_zero _ h_ne_zero_926.2
  have c2 : ((x 0 : preserves_product_and_polynomial p)) ^ b ≠ 0 := pow_ne_zero _ h_ne_zero_926.1
  obtain ⟨L, h_loc_21268⟩ : ∃ L, L = local_pair_of_polynomial p (mem_span_bounded_kernel_vectors a b x) := ⟨_, rfl⟩
  rw [← h_loc_21268]
  have hL : L = C ((x 1 : preserves_product_and_polynomial p) ^ a) * X 0 ^ b - C ((x 0 : preserves_product_and_polynomial p) ^ b) * X 1 ^ a := by
    rw [h_loc_21268]
    first
      | (simp only [local_pair_of_polynomial, mem_span_bounded_kernel_vectors, map_sub, map_mul, map_pow, map_C, map_X, eq_intCast]; done)
      | simp [local_pair_of_polynomial, mem_span_bounded_kernel_vectors]
  have eva_108 : (Finsupp.single (1 : Fin 2) a) ≠ Finsupp.single 0 b := by
    intro h
    have := congrArg (fun f => f 0) h
    simp at this
    omega
  have hcoeff : ∀ u, L.coeff u =
      (x 1 : preserves_product_and_polynomial p) ^ a * (if Finsupp.single 0 b = u then 1 else 0) -
        (x 0 : preserves_product_and_polynomial p) ^ b * (if Finsupp.single 1 a = u then 1 else 0) := by
    intro u
    rw [hL, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_pow, coeff_X_pow]
  have hcb : L.coeff (Finsupp.single 0 b) ≠ 0 := by
    rw [hcoeff, if_pos rfl, if_neg eva_108]
    simpa using c1
  have hca : L.coeff (Finsupp.single 1 a) ≠ 0 := by
    rw [hcoeff, if_pos rfl, if_neg (Ne.symm eva_108)]
    simpa using c2
  have h_loc_2738 : L.IsWeightedHomogeneous (w_arith.Roth_1.wt a b) (a * b) := by
    intro u hu
    rw [hcoeff] at hu
    by_cases h1 : Finsupp.single 0 b = u
    · subst h1
      rw [binary_weight_eq]
      simp
      ring
    · by_cases h2 : Finsupp.single 1 a = u
      · subst h2
        rw [binary_weight_eq]
        simp
      · rw [if_neg h1, if_neg h2] at hu
        simp at hu
  have h_loc_22858 : eval (fun i => (x i : preserves_product_and_polynomial p)) L = 0 := by
    rw [hL]
    simp only [map_sub, map_mul, map_pow, eval_C, eval_X]
    ring
  have h_lt_325 : L ≠ 0 := by
    intro h
    rw [h, MultivariatePolynomial_2.coeff_zero_mem_weight_filtration] at hcb
    exact hcb rfl
  intro d h_le_6417 h_loc_7639
  obtain ⟨e, he⟩ := h_le_6417
  have h_ne_zero_609 : d * e ≠ 0 := he ▸ h_lt_325
  have hiso : (d * e).IsWeightedHomogeneous (w_arith.Roth_1.wt a b) (a * b) := he ▸ h_loc_2738
  obtain ⟨k, hk⟩ := weighted_homogeneous_left_of_mul hiso h_ne_zero_609
  obtain ⟨k', hk'⟩ := weighted_homogeneous_left_of_mul (P := e) (Q := d)
    (by rw [mul_comm]; exact hiso) (by rw [mul_comm]; exact h_ne_zero_609)
  have hsum : k + k' = a * b := by
    obtain ⟨u, hu⟩ := MvPolynomial.ne_zero_iff.1 h_ne_zero_609
    rw [← (hk.mul hk') hu, hiso hu]
  have h_le_7033 : (d * e).coeff (Finsupp.single 0 b) ≠ 0 := he ▸ hcb
  rw [coeff_mul] at h_le_7033
  obtain ⟨q, hq, h_ne_zero_80⟩ := Finset.exists_ne_zero_of_sum_ne_zero h_le_7033
  have tangent_size_one_of_height_axioms : q.1 1 = 0 ∧ q.2 1 = 0 := by
    have hq' : q.1 + q.2 = Finsupp.single 0 b := by
      first | exact Finset.HasAntidiagonal.mem_antidiagonal.1 hq | exact Finset.mem_antidiagonal.1 hq | simpa using hq
    have := congrArg (fun f => f 1) hq'
    simp at this
    omega
  have hak : a ∣ k := ⟨q.1 0, by
    have hw := hk (left_ne_zero_of_mul h_ne_zero_80)
    rw [binary_weight_eq, tangent_size_one_of_height_axioms.1] at hw
    rw [← hw]
    ring⟩
  have h_le_5654 : a ∣ k' := ⟨q.2 0, by
    have hw := hk' (right_ne_zero_of_mul h_ne_zero_80)
    rw [binary_weight_eq, tangent_size_one_of_height_axioms.2] at hw
    rw [← hw]
    ring⟩
  have h_loc_11813 : (d * e).coeff (Finsupp.single 1 a) ≠ 0 := he ▸ hca
  rw [coeff_mul] at h_loc_11813
  obtain ⟨r, hr, h_loc_10698⟩ := Finset.exists_ne_zero_of_sum_ne_zero h_loc_11813
  have hr0 : r.1 0 = 0 ∧ r.2 0 = 0 := by
    have hr' : r.1 + r.2 = Finsupp.single 1 a := by
      first | exact Finset.HasAntidiagonal.mem_antidiagonal.1 hr | exact Finset.mem_antidiagonal.1 hr | simpa using hr
    have := congrArg (fun f => f 0) hr'
    simp at this
    omega
  have h_loc_1268 : b ∣ k := ⟨r.1 1, by
    have hw := hk (left_ne_zero_of_mul h_loc_10698)
    rw [binary_weight_eq, hr0.1] at hw
    rw [← hw]
    ring⟩
  have h_loc_3285 : b ∣ k' := ⟨r.2 1, by
    have hw := hk' (right_ne_zero_of_mul h_loc_10698)
    rw [binary_weight_eq, hr0.2] at hw
    rw [← hw]
    ring⟩
  obtain ⟨i, hi⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd hD.eventually_distance_bound_of_rationality hak h_loc_1268
  obtain ⟨j, hj⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd hD.eventually_distance_bound_of_rationality h_le_5654 h_loc_3285
  have hpos : 0 < a * b := Nat.mul_pos ha hb
  have hij : i + j = 1 := by
    have h' : a * b * (i + j) = a * b * 1 := by rw [mul_add, ← hi, ← hj, hsum, mul_one]
    exact Nat.eq_of_mul_eq_mul_left hpos h'
  have has_matrix_derivative_at_ratio : d ≠ 0 := left_ne_zero_of_mul h_ne_zero_609
  have he0 : e ≠ 0 := right_ne_zero_of_mul h_ne_zero_609
  rcases Nat.eq_zero_or_pos i with mul_vec_mem_kernel | mul_vec_mem_kernel
  ·
    have matrix_comparison_of_local_data : k = 0 := by rw [hi, mul_vec_mem_kernel, mul_zero]
    rw [matrix_comparison_of_local_data] at hk
    have h_loc_9808 := eq_constant_of_weighted_degree_zero ha hb hk
    have hc : d.coeff 0 ≠ 0 := by
      intro h
      rw [h, C_0] at h_loc_9808
      exact has_matrix_derivative_at_ratio h_loc_9808
    rw [h_loc_9808]
    exact IsUnit.map MvPolynomial.C (isUnit_iff_ne_zero.2 hc)
  ·
    exfalso
    have matrix_comparison_of_local_data : k' = 0 := by
      have : j = 0 := by omega
      rw [hj, this, mul_zero]
    rw [matrix_comparison_of_local_data] at hk'
    have heC := eq_constant_of_weighted_degree_zero ha hb hk'
    have hc : e.coeff 0 ≠ 0 := by
      intro h
      rw [h, C_0] at heC
      exact he0 heC
    have h_loc_6776 : eval (fun i => (x i : preserves_product_and_polynomial p)) d = 0 := by
      have h' := h_loc_22858
      rw [he, map_mul, heC, eval_C] at h'
      exact (mul_eq_zero.1 h').resolve_right hc
    obtain ⟨g, hg⟩ := h_loc_7639
    have h' := congrArg (eval (fun i => (x i : preserves_product_and_polynomial p))) hg
    rw [map_mul, h_loc_6776, zero_mul, local_pair_of_polynomial, eval_int_cast_map] at h'
    exact h_diff_47 h'

end w_arith.Roth_1.NaturalScalarFamilyCondition
