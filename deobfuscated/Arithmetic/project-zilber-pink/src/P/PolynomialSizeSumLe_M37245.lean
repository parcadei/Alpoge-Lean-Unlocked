module
public import P.IntegralMatrixWitness_M46906

@[expose] public section

noncomputable section
namespace w_arith.V.CoprimeSumHypotheses
open Polynomial w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.FiniteIndexData w_arith.V.SeparatingFormFamily

section norm
variable {σ : Type}

private def iterated_polynomial_size (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem polynomial_size_add_le (P Q : MvPolynomial σ ℤ) :
    iterated_polynomial_size (P + Q) ≤ iterated_polynomial_size P + iterated_polynomial_size Q := by
  classical
  have hP : iterated_polynomial_size P = ∑ a ∈ P.support ∪ Q.support, (P.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_left fun a _ ha => by
      simp [MvPolynomial.notMem_support_iff.mp ha]
  have hQ : iterated_polynomial_size Q = ∑ a ∈ P.support ∪ Q.support, (Q.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_right fun a _ ha => by
      simp [MvPolynomial.notMem_support_iff.mp ha]
  calc iterated_polynomial_size (P + Q) = ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_subset MvPolynomial.support_add fun a _ ha => by
          rw [MvPolynomial.notMem_support_iff.mp ha, Int.natAbs_zero]
    _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P.coeff a).natAbs + (Q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)
    _ = iterated_polynomial_size P + iterated_polynomial_size Q := by rw [Finset.sum_add_distrib, hP, hQ]

private theorem polynomial_size_sum_le_1 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    iterated_polynomial_size (∑ i ∈ s, f i) ≤ ∑ i ∈ s, iterated_polynomial_size (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [iterated_polynomial_size]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (polynomial_size_add_le _ _).trans (Nat.add_le_add_left ih _)

private theorem polynomial_size_monomial_le (d : σ →₀ ℕ) (r : ℤ) :
    iterated_polynomial_size (MvPolynomial.monomial d r) = r.natAbs := by
  classical
  by_cases h : r = 0 <;> simp [iterated_polynomial_size, MvPolynomial.support_monomial, h]

private theorem polynomial_size_const_int (r : ℤ) :
    iterated_polynomial_size (MvPolynomial.C r : MvPolynomial σ ℤ) = r.natAbs := by
  rw [MvPolynomial.C_apply, polynomial_size_monomial_le]

private theorem polynomial_size_one_1 : iterated_polynomial_size (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← MvPolynomial.C_1, polynomial_size_const_int]
  rfl

private theorem polynomial_size_nat_cast (n : ℕ) : iterated_polynomial_size (n : MvPolynomial σ ℤ) = n := by
  rw [← map_natCast (MvPolynomial.C : ℤ →+* MvPolynomial σ ℤ), polynomial_size_const_int, Int.natAbs_natCast]

private theorem polynomial_size_neg_1 (P : MvPolynomial σ ℤ) : iterated_polynomial_size (-P) = iterated_polynomial_size P := by
  simp [iterated_polynomial_size, MvPolynomial.support_neg]

private theorem polynomial_size_mul_le (P Q : MvPolynomial σ ℤ) :
    iterated_polynomial_size (P * Q) ≤ iterated_polynomial_size P * iterated_polynomial_size Q := by
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      MvPolynomial.monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
    simp_rw [MvPolynomial.monomial_mul_monomial]
  rw [h]
  refine (polynomial_size_sum_le_1 _ _).trans ?_
  refine (Finset.sum_le_sum fun a _ => polynomial_size_sum_le_1 _ _).trans_eq ?_
  simp only [polynomial_size_monomial_le, Int.natAbs_mul]
  rw [iterated_polynomial_size, iterated_polynomial_size, Finset.sum_mul_sum]

private theorem polynomial_size_prod_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    iterated_polynomial_size (∏ i ∈ s, f i) ≤ ∏ i ∈ s, iterated_polynomial_size (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, polynomial_size_one_1]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (polynomial_size_mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

end norm

section h_arg_6321
variable (N : ℕ)

private def bidegree_relation_polynomial (j : ℕ) : MvPolynomial (Fin N) ℤ :=
  if h : j < N then MvPolynomial.X ⟨j, h⟩ else if j = N then 1 else 0

private def indexed_integer_mv_polynomial (j : ℕ) : MvPolynomial (Fin N) ℤ := if j ≤ N then bidegree_relation_polynomial N (N - j) else 0

private def newton_power_sum : ℕ → MvPolynomial (Fin N) ℤ
  | 0 => N
  | m + 1 => -((m + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * indexed_integer_mv_polynomial N (m + 1) -
      ∑ i ∈ Finset.range m, indexed_integer_mv_polynomial N (i + 1) * newton_power_sum (m - i)

private def auxiliary_int_mv_polynomial (E : ℕ) : MvPolynomial (Fin N) ℤ :=
  ∑ f : Fin E → Fin (N + 1),
    (∏ t, (((f t : ℕ) + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * bidegree_relation_polynomial N (f t + 1)) *
      newton_power_sum N (∑ t, ((f t : ℕ) + 1))

end h_arg_6321

section evaluation
open w_arith.V.SeparatingFormFamily
variable {S : Type} [CommRing S] {N : ℕ} (ε : Fin N → S)

private theorem coeff_prod_linear_factors {k : ℕ} (hk : k ≤ N) :
    (∏ i, (X - C (ε i))).coeff k =
      (-1) ^ (N - k) * (Finset.univ.val.map ε).esymm (N - k) := by
  have h : ∏ i, (X - C (ε i)) = ((Finset.univ.val.map ε).map fun t => X - C t).prod := by
    rw [Multiset.map_map]
    rfl
  rw [h, Multiset.prod_X_sub_C_coeff _ (by simpa using hk)]
  simp

private theorem nat_degree_prod_linear_le_1 : (∏ i, (X - C (ε i))).natDegree ≤ N :=
  (natDegree_prod_le _ _).trans <|
    (Finset.sum_le_sum fun i _ => natDegree_X_sub_C_le (ε i)).trans (by simp)

private theorem aeval_relation_coeff (j : ℕ) :
    MvPolynomial.aeval (fun l : Fin N => (∏ i, (X - C (ε i))).coeff l) (bidegree_relation_polynomial N j) =
      (∏ i, (X - C (ε i))).coeff j := by
  unfold bidegree_relation_polynomial
  split_ifs with h h'
  · simp
  · subst h'
    rw [coeff_prod_linear_factors ε le_rfl]
    simp
  · rw [map_zero, coeff_eq_zero_of_natDegree_lt
      ((nat_degree_prod_linear_le_1 ε).trans_lt (by omega))]

private theorem esymm_eq_zero_of_card_lt_1 {j : ℕ} (hj : N < j) : (Finset.univ.val.map ε).esymm j = 0 := by
  rw [Multiset.esymm, Multiset.powersetCard_eq_empty _ (by simpa using hj)]
  simp

private theorem eval_indexed_polynomial_eq_signed_esymm (j : ℕ) :
    MvPolynomial.aeval (fun l : Fin N => (∏ i, (X - C (ε i))).coeff l) (indexed_integer_mv_polynomial N j) =
      (-1) ^ j * (Finset.univ.val.map ε).esymm j := by
  unfold indexed_integer_mv_polynomial
  split_ifs with h
  · rw [aeval_relation_coeff, coeff_prod_linear_factors ε (Nat.sub_le N j), Nat.sub_sub_self h]
  · rw [map_zero, esymm_eq_zero_of_card_lt_1 ε (by omega), mul_zero]

private theorem sum_antidiagonal_interior {M : Type} [AddCommMonoid M] (m : ℕ) (F : ℕ × ℕ → M) :
    ∑ a ∈ Finset.HasAntidiagonal.antidiagonal (m + 1) with a.1 ∈ Set.Ioo 0 (m + 1), F a =
      ∑ i ∈ Finset.range m, F (i + 1, m - i) := by
  rw [Finset.sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_succ']
  simp only [Set.mem_Ioo, lt_self_iff_false, false_and, and_false, ite_false, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [Finset.mem_range.mp hi]

private theorem exists_lift_of_jacobian_ne_zero (m : ℕ) :
    ∑ i, ε i ^ (m + 1) =
      -((m + 1 : ℕ) : S) * ((-1) ^ (m + 1) * (Finset.univ.val.map ε).esymm (m + 1)) -
        ∑ i ∈ Finset.range m,
          (-1) ^ (i + 1) * (Finset.univ.val.map ε).esymm (i + 1) * ∑ l, ε l ^ (m - i) := by
  have h := congrArg (MvPolynomial.aeval ε)
    (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin N) ℤ (m + 1) m.succ_pos)
  rw [sum_antidiagonal_interior] at h
  simp only [MvPolynomial.psum, map_sub, map_mul, map_sum, map_pow, map_neg, map_one, map_natCast,
    MvPolynomial.aeval_X, MvPolynomial.aeval_esymm_eq_multiset_esymm] at h
  rw [h]
  ring

private theorem eval_newton_power_sum (k : ℕ) :
    MvPolynomial.aeval (fun l : Fin N => (∏ i, (X - C (ε i))).coeff l) (newton_power_sum N k) =
      ∑ i, ε i ^ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [newton_power_sum]
    | succ m =>
      rw [newton_power_sum, exists_lift_of_jacobian_ne_zero ε m]
      simp only [map_sub, map_mul, map_neg, map_natCast, map_sum, eval_indexed_polynomial_eq_signed_esymm]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [ih (m - i) (by omega)]

private theorem wei_101 (j : Fin N) :
    weighted_norm_mul_le ε j = ∑ n : Fin (N + 1), (((n : ℕ) + 1 : ℕ) : S) *
      (∏ i, (X - C (ε i))).coeff ((n : ℕ) + 1) * ε j ^ ((n : ℕ) + 1) := by
  have hd : (derivative (∏ i, (X - C (ε i)))).natDegree < N + 1 :=
    (natDegree_derivative_le _).trans_lt (by have := nat_degree_prod_linear_le_1 ε; omega)
  rw [weighted_norm_mul_le, eval_eq_sum_range' hd, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [coeff_derivative]
  push_cast
  ring

private theorem auxiliary_polynomial_size_le (E : ℕ) : integer_mv_polynomial_size_bound E (auxiliary_int_mv_polynomial N E) := by
  intro S _ ε
  simp only [auxiliary_int_mv_polynomial, map_sum, map_mul, map_prod, map_natCast, aeval_relation_coeff,
    eval_newton_power_sum, wei_101, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Fin.prod_const E, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

end evaluation

section absolute_value_extension_estimate
variable (N : ℕ)

private theorem total_degree_nat_cast (n : ℕ) : (n : MvPolynomial (Fin N) ℤ).totalDegree = 0 := by
  rw [← map_natCast (MvPolynomial.C : ℤ →+* MvPolynomial (Fin N) ℤ), MvPolynomial.totalDegree_C]

private theorem relation_total_degree_le_one (j : ℕ) : (bidegree_relation_polynomial N j).totalDegree ≤ 1 := by
  unfold bidegree_relation_polynomial
  split_ifs
  · exact (MvPolynomial.totalDegree_X _).le
  · simp
  · simp

private theorem relation_size_le_one (j : ℕ) : iterated_polynomial_size (bidegree_relation_polynomial N j) ≤ 1 := by
  unfold bidegree_relation_polynomial
  split_ifs
  · rw [MvPolynomial.X, polynomial_size_monomial_le]
    rfl
  · rw [polynomial_size_one_1]
  · simp [iterated_polynomial_size]

private theorem indexed_total_degree_le_one (j : ℕ) : (indexed_integer_mv_polynomial N j).totalDegree ≤ 1 := by
  unfold indexed_integer_mv_polynomial
  split_ifs
  · exact relation_total_degree_le_one N _
  · simp

private theorem indexed_size_le_one (j : ℕ) : iterated_polynomial_size (indexed_integer_mv_polynomial N j) ≤ 1 := by
  unfold indexed_integer_mv_polynomial
  split_ifs
  · exact relation_size_le_one N _
  · simp [iterated_polynomial_size]

private theorem total_degree_newton_power_sum_le (k : ℕ) : (newton_power_sum N k).totalDegree ≤ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [newton_power_sum, total_degree_nat_cast]
    | succ m =>
      rw [newton_power_sum]
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_neg, total_degree_nat_cast]
        have := indexed_total_degree_le_one N (m + 1)
        omega
      · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have h1 := indexed_total_degree_le_one N (i + 1)
        have h2 := ih (m - i) (by omega)
        omega

private theorem newton_power_sum_size_le (k : ℕ) :
    iterated_polynomial_size (newton_power_sum N k) ≤ (N + 1) * (k + 1).factorial := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [newton_power_sum, polynomial_size_nat_cast]
    | succ m =>
      have hsum : iterated_polynomial_size (∑ i ∈ Finset.range m, indexed_integer_mv_polynomial N (i + 1) * newton_power_sum N (m - i)) ≤
          m * ((N + 1) * (m + 1).factorial) := by
        refine (polynomial_size_sum_le_1 _ _).trans ((Finset.sum_le_card_nsmul _ _
          ((N + 1) * (m + 1).factorial) fun i hi => ?_).trans (by simp))
        refine (polynomial_size_mul_le _ _).trans ?_
        calc iterated_polynomial_size (indexed_integer_mv_polynomial N (i + 1)) * iterated_polynomial_size (newton_power_sum N (m - i))
            ≤ 1 * ((N + 1) * (m - i + 1).factorial) :=
              Nat.mul_le_mul (indexed_size_le_one N _) (ih _ (by omega))
          _ ≤ (N + 1) * (m + 1).factorial := by
              rw [one_mul]
              exact Nat.mul_le_mul_left _ (Nat.factorial_le (by omega))
      have h_loc_15793 :
          iterated_polynomial_size (-((m + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * indexed_integer_mv_polynomial N (m + 1)) ≤ m + 1 := by
        refine (polynomial_size_mul_le _ _).trans ?_
        rw [polynomial_size_neg_1, polynomial_size_nat_cast]
        simpa using Nat.mul_le_mul_left (m + 1) (indexed_size_le_one N (m + 1))
      rw [newton_power_sum, sub_eq_add_neg]
      refine (polynomial_size_add_le _ _).trans ?_
      rw [polynomial_size_neg_1, Nat.factorial_succ (m + 1)]
      have hf := Nat.self_le_factorial (m + 1)
      generalize (m + 1).factorial = F at hf hsum ⊢
      nlinarith

private theorem scaled_relation_prod_bound {E : ℕ} (f : Fin E → Fin (N + 1)) :
    (∏ t, (((f t : ℕ) + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * bidegree_relation_polynomial N (f t + 1)).totalDegree ≤ E ∧
      iterated_polynomial_size (∏ t, (((f t : ℕ) + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * bidegree_relation_polynomial N (f t + 1)) ≤
        (N + 1) ^ E ∧ ∑ t, ((f t : ℕ) + 1) ≤ E * (N + 1) := by
  refine ⟨(MvPolynomial.totalDegree_finsetProd _ _).trans ?_,
    (polynomial_size_prod_le _ _).trans ?_, (Finset.sum_le_card_nsmul _ _ (N + 1) fun t _ => ?_).trans ?_⟩
  · refine (Finset.sum_le_card_nsmul _ _ 1 fun t _ => ?_).trans (by simp)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [total_degree_nat_cast, zero_add]
    exact relation_total_degree_le_one N _
  · refine (Finset.prod_le_pow_card _ _ (N + 1) fun t _ => ?_).trans (by simp)
    refine (polynomial_size_mul_le _ _).trans ?_
    rw [polynomial_size_nat_cast]
    have := (f t).isLt
    have := relation_size_le_one N ((f t : ℕ) + 1)
    nlinarith
  · exact Nat.succ_le_of_lt (f t).isLt
  · simp

private theorem total_degree_auxiliary_polynomial_le (E : ℕ) :
    (auxiliary_int_mv_polynomial N E).totalDegree ≤ E + E * (N + 1) := by
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun f _ => ?_)
  obtain ⟨h1, -, h3⟩ := scaled_relation_prod_bound N f
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have := total_degree_newton_power_sum_le N (∑ t, ((f t : ℕ) + 1))
  omega

private theorem auxiliary_polynomial_factorial_bound (E : ℕ) :
    iterated_polynomial_size (auxiliary_int_mv_polynomial N E) ≤
      (N + 1) ^ E * ((N + 1) ^ E * ((N + 1) * (E * (N + 1) + 1).factorial)) := by
  refine (polynomial_size_sum_le_1 _ _).trans ((Finset.sum_le_card_nsmul _ _
    ((N + 1) ^ E * ((N + 1) * (E * (N + 1) + 1).factorial)) fun f _ => ?_).trans (by simp))
  obtain ⟨-, h2, h3⟩ := scaled_relation_prod_bound N f
  refine (polynomial_size_mul_le _ _).trans (Nat.mul_le_mul h2 ?_)
  exact (newton_power_sum_size_le N _).trans
    (Nat.mul_le_mul_left _ (Nat.factorial_le (Nat.succ_le_succ h3)))

private theorem factorial_bound_le_exponential (N E : ℕ) :
    E + E * (N + 1) ≤ (N + E + 2) ^ 5 ∧
      (N + 1) ^ E * ((N + 1) ^ E * ((N + 1) * (E * (N + 1) + 1).factorial)) ≤
        2 ^ (N + E + 2) ^ 5 := by
  have hN : N + 1 ≤ N + E + 2 := by omega
  have hE : E + 1 ≤ N + E + 2 := by omega
  have hA : (N + 1) * E ≤ (N + E + 2) * (N + E + 2) := Nat.mul_le_mul hN (by omega)
  have hK : E * (N + 1) + 1 ≤ (N + E + 2) * (N + E + 2) := by nlinarith
  have h_le_7632 : (E * (N + 1) + 1) * (E * (N + 1) + 1) ≤
      (N + E + 2) * (N + E + 2) * ((N + E + 2) * (N + E + 2)) := Nat.mul_le_mul hK hK
  generalize hc : N + E + 2 = c at hN hE hA hK h_le_7632 ⊢
  have nor_101 : 2 ≤ c := by omega
  have h_loc_5346 : 2 * 2 ≤ c * c := Nat.mul_le_mul nor_101 nor_101
  have hcc : 2 * c ≤ c * c := Nat.mul_le_mul_right c nor_101
  have h_le_3210 : 4 * (c * c) ≤ c * c * (c * c) := Nat.mul_le_mul_right (c * c) h_loc_5346
  have h4 : 2 * (c * c) + c ≤ c * c * (c * c) := by linarith
  have h5 : c * c * (c * c) * 2 ≤ c ^ 5 := by
    have : c ^ 5 = c * c * (c * c) * c := by ring
    rw [this]
    exact Nat.mul_le_mul_left _ nor_101
  refine ⟨by nlinarith, ?_⟩
  have h2 : ∀ n : ℕ, n ≤ 2 ^ n := fun n => Nat.lt_two_pow_self.le
  calc _ ≤ (2 ^ (N + 1)) ^ E * ((2 ^ (N + 1)) ^ E *
        (2 ^ (N + 1) * (2 ^ (E * (N + 1) + 1)) ^ (E * (N + 1) + 1))) := by
        gcongr
        · exact h2 _
        · exact h2 _
        · exact h2 _
        · exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (h2 _) _)
    _ = 2 ^ ((N + 1) * E + ((N + 1) * E +
        ((N + 1) + (E * (N + 1) + 1) * (E * (N + 1) + 1)))) := by
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    _ ≤ 2 ^ c ^ 5 := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

private theorem fifth_power_le_growth_bound (a b : ℕ) : (b + 2) ^ 5 ≤ power_growth_bound a b := by
  unfold power_growth_bound
  calc (b + 2) ^ 5 ≤ (a + b + 2) ^ 5 := Nat.pow_le_pow_left (by omega) _
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
      ((by norm_num : 5 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))

private theorem le_of_siegel_generator_step {a : ℕ} {G G' : ℕ → ℕ} (h : SiegelGeneratorStep a G G') (b : ℕ) : G b ≤ G' b := by
  obtain ⟨⟨hmono, h_le_3110⟩, h_loc_102⟩ := h
  have hle : ∀ x, x ≤ G x := fun x => by
    refine le_trans ?_ (h_le_3110 x)
    unfold power_growth_bound
    exact (by omega : x ≤ a + x + 2).trans (Nat.le_self_pow (by positivity) _)
  have h_loc_11490 := hmono.monotone_iterate_of_le_map (hle b)
  calc G b = G^[1] b := rfl
    _ ≤ G^[9] b := h_loc_11490 (by norm_num : 1 ≤ 9)
    _ ≤ G' b := h_loc_102 b

end absolute_value_extension_estimate

theorem IntegralMatrixEstimates.integral_matrix_witness : IntegralMatrixWitness exists_bounded_small_polynomial := by
  intro a G G' hS N E
  have hG : (N + E + 2) ^ 5 ≤ G' (N + E) :=
    (fifth_power_le_growth_bound a (N + E)).trans ((hS.1.2 (N + E)).trans (le_of_siegel_generator_step hS (N + E)))
  obtain ⟨exists_weighted_homogeneous_monic_relation, hnorm⟩ := factorial_bound_le_exponential N E
  refine ⟨auxiliary_int_mv_polynomial N E, ⟨?_, ?_⟩, auxiliary_polynomial_size_le E⟩
  · exact (total_degree_auxiliary_polynomial_le N E).trans (exists_weighted_homogeneous_monic_relation.trans hG)
  · exact (auxiliary_polynomial_factorial_bound N E).trans
      (hnorm.trans (Nat.pow_le_pow_right (by norm_num) hG))

end w_arith.V.CoprimeSumHypotheses
