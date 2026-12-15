import Mathlib
import P.LogProductRatioLeMatrixBound_M49818
import P.SumMapProductsFactor_M05466
import P.PolynomialNormMulLe_M72770
import P.ExistsEmbeddingOfDvdDiscr_M95921

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.X.DedekindPolynomial

open MvPolynomial NumberField IsDedekindDomain residue_matrix_condition_6.G residue_matrix_condition_6.E

noncomputable section

def exists_factorial_unit_bound (P : Polynomial LocalScaleSystem) : ℕ := ∑ i ∈ P.support, coefficient_complexity (P.coeff i)

theorem coefficient_complexity_zero : coefficient_complexity (0 : LocalScaleSystem) = 0 := by simp [coefficient_complexity]

theorem complexity_eq_sum_of_support_subset_2 (P : Polynomial LocalScaleSystem) (S : Finset ℕ) (h : P.support ⊆ S) :
    exists_factorial_unit_bound P = ∑ i ∈ S, coefficient_complexity (P.coeff i) := by
  unfold exists_factorial_unit_bound
  apply Finset.sum_subset h
  intro i _ hi
  rw [Polynomial.notMem_support_iff.1 hi, coefficient_complexity_zero]

theorem coefficient_complexity_add_le_2 (a b : LocalScaleSystem) : coefficient_complexity (a + b) ≤ coefficient_complexity a + coefficient_complexity b := by
  have := (polynomial_degree_result (Fin 10) (Fin 2) Finset.univ ![a, b]).1
  simpa [Fin.sum_univ_two] using this

theorem polynomial_norm_mul_le (a b : LocalScaleSystem) : coefficient_complexity (a * b) ≤ coefficient_complexity a * coefficient_complexity b := (polynomial_coefficient_result _ a b).1

theorem factorial_unit_bound_add (P Q : Polynomial LocalScaleSystem) : exists_factorial_unit_bound (P + Q) ≤ exists_factorial_unit_bound P + exists_factorial_unit_bound Q := by
  classical
  rw [complexity_eq_sum_of_support_subset_2 (P + Q) (P.support ∪ Q.support) Polynomial.support_add,
    complexity_eq_sum_of_support_subset_2 P (P.support ∪ Q.support) Finset.subset_union_left,
    complexity_eq_sum_of_support_subset_2 Q _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [Polynomial.coeff_add]; exact coefficient_complexity_add_le_2 _ _

theorem factorial_bound_sum_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial LocalScaleSystem) :
    exists_factorial_unit_bound (∑ i ∈ s, f i) ≤ ∑ i ∈ s, exists_factorial_unit_bound (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [exists_factorial_unit_bound]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (factorial_unit_bound_add _ _).trans (Nat.add_le_add_left ih _)

theorem monomial_complexity_le (n : ℕ) (a : LocalScaleSystem) : exists_factorial_unit_bound (Polynomial.monomial n a) ≤ coefficient_complexity a := by
  classical
  rw [complexity_eq_sum_of_support_subset_2 _ {n} (Polynomial.support_monomial_subset n a)]
  simp

theorem factorial_bound_mul_le (P Q : Polynomial LocalScaleSystem) : exists_factorial_unit_bound (P * Q) ≤ exists_factorial_unit_bound P * exists_factorial_unit_bound Q := by
  rw [Polynomial.mul_eq_sum_sum]
  calc _ ≤ ∑ i ∈ P.support, exists_factorial_unit_bound (Q.sum fun j a => Polynomial.monomial (i + j) (P.coeff i * a)) :=
        factorial_bound_sum_le _ _
    _ ≤ ∑ i ∈ P.support, ∑ j ∈ Q.support, coefficient_complexity (P.coeff i) * coefficient_complexity (Q.coeff j) :=
        Finset.sum_le_sum fun i _ => by
          simp only [Polynomial.sum]
          exact (factorial_bound_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
            (monomial_complexity_le _ _).trans (polynomial_norm_mul_le _ _))
    _ = exists_factorial_unit_bound P * exists_factorial_unit_bound Q := by rw [exists_factorial_unit_bound, exists_factorial_unit_bound, Finset.sum_mul_sum]

theorem coefficient_complexity_one : coefficient_complexity (1 : LocalScaleSystem) = 1 := by simp [coefficient_complexity]

theorem constant_complexity_le (a : LocalScaleSystem) : exists_factorial_unit_bound (Polynomial.C a) ≤ coefficient_complexity a := by
  rw [← Polynomial.monomial_zero_left]; exact monomial_complexity_le _ _

theorem factorial_unit_bound_variable_le_one : exists_factorial_unit_bound (Polynomial.X : Polynomial LocalScaleSystem) ≤ 1 := by
  rw [← Polynomial.monomial_one_one_eq_X]
  exact (monomial_complexity_le _ _).trans coefficient_complexity_one.le

theorem factorial_unit_bound_pow_le (P : Polynomial LocalScaleSystem) (i : ℕ) : exists_factorial_unit_bound (P ^ i) ≤ exists_factorial_unit_bound P ^ i := by
  induction i with
  | zero => simpa using (constant_complexity_le 1).trans coefficient_complexity_one.le
  | succ i ih => rw [pow_succ, pow_succ]; exact (factorial_bound_mul_le _ _).trans (Nat.mul_le_mul ih le_rfl)

theorem factorial_bound_map_le (f : LocalScaleSystem →+* LocalScaleSystem) (P : Polynomial LocalScaleSystem) (d Mf : ℕ)
    (hf : ∀ a : LocalScaleSystem, a.totalDegree ≤ d → coefficient_complexity (f a) ≤ coefficient_complexity a * Mf)
    (hd : ∀ n, (P.coeff n).totalDegree ≤ d) : exists_factorial_unit_bound (P.map f) ≤ exists_factorial_unit_bound P * Mf := by
  rw [complexity_eq_sum_of_support_subset_2 _ P.support (Polynomial.support_map_subset f P), exists_factorial_unit_bound, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by rw [Polynomial.coeff_map]; exact hf _ (hd i)

def BoundedLatticePairs (P : Polynomial LocalScaleSystem) (a b : ℕ) : Prop := ∀ n, (P.coeff n).totalDegree ≤ a + b * n

theorem bounded_lattice_pairs_mono {P : Polynomial LocalScaleSystem} {a b a' b' : ℕ} (h : BoundedLatticePairs P a b) (ha : a ≤ a') (hb : b ≤ b') :
    BoundedLatticePairs P a' b' := fun n => (h n).trans (Nat.add_le_add ha (Nat.mul_le_mul_right n hb))

theorem bounded_lattice_pairs_add {P Q : Polynomial LocalScaleSystem} {a b : ℕ} (hP : BoundedLatticePairs P a b) (hQ : BoundedLatticePairs Q a b) : BoundedLatticePairs (P + Q) a b :=
  fun n => by
    rw [Polynomial.coeff_add]
    exact (totalDegree_add _ _).trans (max_le (hP n) (hQ n))

theorem bounded_lattice_pairs_zero (a b : ℕ) : BoundedLatticePairs 0 a b := fun n => by simp

theorem bounded_lattice_pairs_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial LocalScaleSystem) {a b : ℕ}
    (h : ∀ i ∈ s, BoundedLatticePairs (f i) a b) : BoundedLatticePairs (∑ i ∈ s, f i) a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bounded_lattice_pairs_zero a b
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact bounded_lattice_pairs_add (h x (Finset.mem_insert_self x s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem bounded_lattice_pairs_mul {P Q : Polynomial LocalScaleSystem} {a a' b : ℕ} (hP : BoundedLatticePairs P a b) (hQ : BoundedLatticePairs Q a' b) :
    BoundedLatticePairs (P * Q) (a + a') b := fun n => by
  rw [Polynomial.coeff_mul]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x hx => ?_)
  have hx := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  refine (totalDegree_mul _ _).trans ?_
  calc _ ≤ (a + b * x.1) + (a' + b * x.2) := Nat.add_le_add (hP x.1) (hQ x.2)
    _ = a + a' + b * n := by rw [← hx]; ring

theorem bounded_lattice_pairs_const (p : LocalScaleSystem) (a b : ℕ) (h : p.totalDegree ≤ a) : BoundedLatticePairs (Polynomial.C p) a b := fun n => by
  rw [Polynomial.coeff_C]
  split_ifs
  · exact h.trans (Nat.le_add_right _ _)
  · simp

theorem bounded_lattice_pairs_monomial (p : LocalScaleSystem) (m a b : ℕ) (h : p.totalDegree ≤ a + b * m) :
    BoundedLatticePairs (Polynomial.C p * Polynomial.X ^ m) a b := fun n => by
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hn
  · rw [hn]; exact h
  · simp

theorem bounded_lattice_pairs_variable (b : ℕ) : BoundedLatticePairs (Polynomial.X : Polynomial LocalScaleSystem) 0 b := fun n => by
  rw [Polynomial.coeff_X]
  split_ifs <;> simp

theorem bounded_lattice_pairs_one (a b : ℕ) : BoundedLatticePairs (1 : Polynomial LocalScaleSystem) a b := by
  simpa using bounded_lattice_pairs_const 1 a b (by simp)

theorem bounded_lattice_pairs_pow {P : Polynomial LocalScaleSystem} {a b : ℕ} (h : BoundedLatticePairs P a b) (i : ℕ) : BoundedLatticePairs (P ^ i) (i * a) b := by
  induction i with
  | zero => simpa using bounded_lattice_pairs_one 0 b
  | succ i ih => rw [pow_succ, Nat.succ_mul]; exact bounded_lattice_pairs_mul ih h

theorem lattice_bound_of_constant_zero {P : Polynomial LocalScaleSystem} {a b : ℕ} (h : BoundedLatticePairs P a b) (h0 : P.coeff 0 = 0) :
    BoundedLatticePairs P 0 (a + b) := fun n => by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [h0]
  · calc _ ≤ a + b * n := h n
      _ ≤ 0 + (a + b) * n := by nlinarith

theorem bounded_pairs_map (f : LocalScaleSystem →+* LocalScaleSystem) {P : Polynomial LocalScaleSystem} {a b : ℕ}
    (hf : ∀ p : LocalScaleSystem, (f p).totalDegree ≤ p.totalDegree) (h : BoundedLatticePairs P a b) : BoundedLatticePairs (P.map f) a b :=
  fun n => by rw [Polynomial.coeff_map]; exact (hf _).trans (h n)

theorem coefficient_complexity_const_le (a : ℤ) : coefficient_complexity (C a : LocalScaleSystem) ≤ a.natAbs := by
  classical
  by_cases ha : a = 0
  · simp [ha, coefficient_complexity]
  · rw [MvPolynomial.C_apply, coefficient_complexity, MvPolynomial.support_monomial, if_neg ha,
      Finset.sum_singleton, MvPolynomial.coeff_monomial, if_pos rfl]

theorem coefficient_complexity_variable_1 (i : Fin 10) : coefficient_complexity (X i : LocalScaleSystem) = 1 := by
  classical
  simp [coefficient_complexity, MvPolynomial.support_X]

theorem degree_and_complexity_reduction_le (b : Y) : (local_scale_at b).totalDegree ≤ b.totalDegree ∧ coefficient_complexity (local_scale_at b) ≤ coefficient_complexity b := by
  have h := effective_valuation_condition_holds (Fin 5) (Fin 10) b integral_coordinate_polynomial
  refine ⟨h.2 fun i => by simp [integral_coordinate_polynomial], ?_⟩
  have := h.1 1 le_rfl fun i => by simp [integral_coordinate_polynomial, coefficient_complexity_variable_1]
  simpa [local_scale_at] using this

theorem iterated_derivation_complexity (j : ℕ) (i : Fin 5) : (local_scale_at ((D ℤ)^[j] (X i))).totalDegree ≤ 1 + 2 * j ∧
    coefficient_complexity (local_scale_at ((D ℤ)^[j] (X i))) ≤ (100 * (j + 1)) ^ j := by
  have h := iterate_derivation_degree_and_coeff_bounds j i
  have h2 := degree_and_complexity_reduction_le ((D ℤ)^[j] (X i))
  exact ⟨h2.1.trans h.1, h2.2.trans h.2⟩

theorem total_degree_nat_mul (n : ℕ) (p : LocalScaleSystem) : (C ((n : ℕ) : ℤ) * p).totalDegree ≤ p.totalDegree := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]

theorem local_scale_polynomial_bound (μ T c : ℕ) : BoundedLatticePairs (local_scale_polynomial μ T c) (2 * μ + 3) 2 := by
  unfold local_scale_polynomial
  refine bounded_lattice_pairs_add (bounded_lattice_pairs_const _ _ _ (by rw [totalDegree_C]; exact Nat.zero_le _)) (bounded_lattice_pairs_sum _ _ fun i _ => bounded_lattice_pairs_sum _ _ fun j hj => ?_)
  refine bounded_lattice_pairs_monomial _ _ _ _ ((total_degree_nat_mul _ _).trans ((iterated_derivation_complexity j _).1.trans ?_))
  have := (Finset.mem_Ioo.1 hj).1
  omega

theorem bounded_lattice_pairs_local_scale (μ T c : ℕ) : BoundedLatticePairs (local_scale_polynomial μ T c) (2 * T) 0 := by
  unfold local_scale_polynomial
  refine bounded_lattice_pairs_add (bounded_lattice_pairs_const _ _ _ (by rw [totalDegree_C]; exact Nat.zero_le _)) (bounded_lattice_pairs_sum _ _ fun i _ => bounded_lattice_pairs_sum _ _ fun j hj => ?_)
  refine bounded_lattice_pairs_monomial _ _ _ _ ((total_degree_nat_mul _ _).trans ((iterated_derivation_complexity j _).1.trans ?_))
  have := (Finset.mem_Ioo.1 hj).2
  omega

theorem factorial_unit_bound_monomial_le (p : LocalScaleSystem) (m : ℕ) : exists_factorial_unit_bound (Polynomial.C p * Polynomial.X ^ m) ≤ coefficient_complexity p := by
  rw [Polynomial.C_mul_X_pow_eq_monomial]
  exact monomial_complexity_le _ _

theorem local_scale_factorial_bound (μ T c : ℕ) :
    exists_factorial_unit_bound (local_scale_polynomial μ T c) ≤ (3 * T + 1) * ((c + 1) ^ 3 * μ.factorial * T.factorial * (100 * T) ^ T) := by
  unfold local_scale_polynomial
  set has_normalized_inverse_data := (c + 1) ^ 3 * μ.factorial * T.factorial * (100 * T) ^ T
  have hT : 1 ≤ (100 * T) ^ T := by
    rcases Nat.eq_zero_or_pos T with h | h
    · simp [h]
    · exact Nat.one_le_pow _ _ (by omega)
  have hc0 : coefficient_complexity (C ((μ.factorial * T.factorial : ℕ) : ℤ) : LocalScaleSystem) ≤ has_normalized_inverse_data := by
    refine (coefficient_complexity_const_le _).trans ?_
    simp only [Int.natAbs_natCast, has_normalized_inverse_data]
    have : 1 ≤ (c + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    calc μ.factorial * T.factorial = 1 * μ.factorial * T.factorial * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul this le_rfl) le_rfl) hT
  have h_loc_5629 : ∀ i : Fin 3, ∀ j ∈ Finset.Ioo μ T,
      exists_factorial_unit_bound (Polynomial.C (C ((c ^ (i.val + 1) * μ.factorial * (T.factorial / j.factorial) : ℕ) : ℤ) *
        local_scale_at ((D ℤ)^[j] (X (residue_matrix_condition_6.M.triple_index_map_2 i)))) * Polynomial.X ^ (j - μ - 1)) ≤ has_normalized_inverse_data := by
    intro i j hj
    have h_loc_10535 : j < T := (Finset.mem_Ioo.1 hj).2
    refine (factorial_unit_bound_monomial_le _ _).trans ((polynomial_norm_mul_le _ _).trans ?_)
    refine Nat.mul_le_mul ((coefficient_complexity_const_le _).trans ?_) ((iterated_derivation_complexity j _).2.trans ?_)
    · simp only [Int.natAbs_natCast]
      refine Nat.mul_le_mul (Nat.mul_le_mul ?_ le_rfl) (Nat.div_le_self _ _)
      calc c ^ (i.val + 1) ≤ (c + 1) ^ (i.val + 1) := Nat.pow_le_pow_left (by omega) _
        _ ≤ (c + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    · calc (100 * (j + 1)) ^ j ≤ (100 * T) ^ j := Nat.pow_le_pow_left (by omega) _
        _ ≤ (100 * T) ^ T := Nat.pow_le_pow_right (by omega) h_loc_10535.le
  refine (factorial_unit_bound_add _ _).trans ?_
  refine (Nat.add_le_add ((constant_complexity_le _).trans hc0) ((factorial_bound_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    (factorial_bound_sum_le _ _).trans (Finset.sum_le_sum (h_loc_5629 i))))).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.card_Ioo, smul_eq_mul]
  have : T - μ - 1 ≤ T := by omega
  nlinarith

theorem total_degree_mul_nat_cast_le (p : LocalScaleSystem) (n : ℕ) : (p * C ((n : ℕ) : ℤ)).totalDegree ≤ p.totalDegree := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, add_zero]

theorem coefficient_complexity_mul_nat_cast_le (p : LocalScaleSystem) (n : ℕ) : coefficient_complexity (p * C ((n : ℕ) : ℤ)) ≤ coefficient_complexity p * n :=
  (polynomial_norm_mul_le _ _).trans (Nat.mul_le_mul le_rfl ((coefficient_complexity_const_le _).trans (by simp)))

theorem coeff_complexity_nat_mul_le (p : LocalScaleSystem) (n : ℕ) : coefficient_complexity (C ((n : ℕ) : ℤ) * p) ≤ n * coefficient_complexity p :=
  (polynomial_norm_mul_le _ _).trans (Nat.mul_le_mul ((coefficient_complexity_const_le _).trans (by simp)) le_rfl)

theorem local_scale_coefficient_degree_bound (lam : Fin 10 → LocalScaleSystem) (μ T' c : ℕ) (N subset_polynomial : Polynomial LocalScaleSystem) (α β' : LocalScaleSystem)
    (a1 b dα h_loc_12375 integral_exponent_matrix bounded_bilinear_relation_complexity : ℕ)
    (hX : BoundedLatticePairs (Polynomial.X * (local_scale_polynomial μ (T' + μ) c).map (bind₁ lam)) a1 b)
    (hα : α.totalDegree ≤ dα) (hβ : β'.totalDegree ≤ h_loc_12375) (hN : BoundedLatticePairs N integral_exponent_matrix 0)
    (hP : ∀ n, (subset_polynomial.coeff n).totalDegree ≤ bounded_bilinear_relation_complexity) :
    BoundedLatticePairs (local_scale_polynomial_1 lam μ T' c N subset_polynomial α β') (dα + integral_exponent_matrix + (h_loc_12375 + (bounded_bilinear_relation_complexity + subset_polynomial.natDegree * a1))) b := by
  unfold local_scale_polynomial_1
  refine bounded_lattice_pairs_add (bounded_lattice_pairs_mono (a' := dα + integral_exponent_matrix + (h_loc_12375 + (bounded_bilinear_relation_complexity + subset_polynomial.natDegree * a1)))
    (bounded_lattice_pairs_mul (bounded_lattice_pairs_const _ dα b ((total_degree_nat_mul _ _).trans hα)) (bounded_lattice_pairs_mono hN le_rfl (Nat.zero_le b)))
    (by omega) le_rfl) (bounded_lattice_pairs_mono (a' := dα + integral_exponent_matrix + (h_loc_12375 + (bounded_bilinear_relation_complexity + subset_polynomial.natDegree * a1)))
    (bounded_lattice_pairs_mul (bounded_lattice_pairs_const _ h_loc_12375 b hβ) (bounded_lattice_pairs_sum (a := bounded_bilinear_relation_complexity + subset_polynomial.natDegree * a1) _ _ fun i hi => ?_)) (by omega) le_rfl)
  have hi : i ≤ subset_polynomial.natDegree := by simpa [Nat.lt_succ_iff] using hi
  exact bounded_lattice_pairs_mono (bounded_lattice_pairs_mul (bounded_lattice_pairs_const _ bounded_bilinear_relation_complexity b ((total_degree_mul_nat_cast_le _ _).trans (hP _))) (bounded_lattice_pairs_pow hX i))
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _) le_rfl

theorem local_scale_auxiliary_bound (lam : Fin 10 → LocalScaleSystem) (μ T' c : ℕ) (N subset_polynomial : Polynomial LocalScaleSystem) (α β' : LocalScaleSystem) (P : ℕ)
    (hP1 : 1 ≤ P) (h_le_8345 : exists_factorial_unit_bound (Polynomial.X * (local_scale_polynomial μ (T' + μ) c).map (bind₁ lam)) ≤ P) :
    exists_factorial_unit_bound (local_scale_polynomial_1 lam μ T' c N subset_polynomial α β') ≤ (T' + μ).factorial ^ subset_polynomial.natDegree * coefficient_complexity α * exists_factorial_unit_bound N +
      coefficient_complexity β' * ((∑ n ∈ Finset.range (subset_polynomial.natDegree + 1), coefficient_complexity (subset_polynomial.coeff n)) *
        (T' + μ).factorial ^ subset_polynomial.natDegree * P ^ subset_polynomial.natDegree) := by
  unfold local_scale_polynomial_1
  set k := subset_polynomial.natDegree
  set ThetaTransformationLaw := (T' + μ).factorial
  refine (factorial_unit_bound_add _ _).trans (Nat.add_le_add ((factorial_bound_mul_le _ _).trans (Nat.mul_le_mul
    ((constant_complexity_le _).trans ((polynomial_norm_mul_le _ _).trans (Nat.mul_le_mul ((coefficient_complexity_const_le _).trans (by simp)) le_rfl)))
    le_rfl)) ((factorial_bound_mul_le _ _).trans (Nat.mul_le_mul (constant_complexity_le _) ?_)))
  refine (factorial_bound_sum_le _ _).trans ?_
  have h_finite_34 : ∀ i ∈ Finset.range (k + 1), ThetaTransformationLaw ^ (k - i) ≤ ThetaTransformationLaw ^ k := fun i _ =>
    Nat.pow_le_pow_right (Nat.factorial_pos _) (Nat.sub_le _ _)
  calc _ ≤ ∑ i ∈ Finset.range (k + 1), coefficient_complexity (subset_polynomial.coeff (k - i)) * ThetaTransformationLaw ^ k * P ^ k :=
        Finset.sum_le_sum fun i hi => by
          have hi' : i ≤ k := by simpa [Nat.lt_succ_iff] using hi
          refine (factorial_bound_mul_le _ _).trans (Nat.mul_le_mul ((constant_complexity_le _).trans ((coefficient_complexity_mul_nat_cast_le _ _).trans
            (Nat.mul_le_mul le_rfl (h_finite_34 i hi)))) ((factorial_unit_bound_pow_le _ _).trans ?_))
          exact (Nat.pow_le_pow_left h_le_8345 i).trans (Nat.pow_le_pow_right hP1 hi')
    _ = _ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      congr 2
      exact Finset.sum_range_reflect (fun n => coefficient_complexity (subset_polynomial.coeff n)) (k + 1)

theorem local_scale_substitution_bound (lam : Fin 10 → LocalScaleSystem) (M : ℕ) (hM : 1 ≤ M) (homogeneous_pred : ∀ i, coefficient_complexity (lam i) ≤ M)
    (μ T c : ℕ) :
    exists_factorial_unit_bound (Polynomial.X * (local_scale_polynomial μ T c).map (bind₁ lam)) ≤ exists_factorial_unit_bound (local_scale_polynomial μ T c) * M ^ (2 * T) := by
  refine (factorial_bound_mul_le _ _).trans ?_
  refine (Nat.mul_le_mul factorial_unit_bound_variable_le_one le_rfl).trans ?_
  rw [one_mul]
  refine factorial_bound_map_le _ _ (2 * T) _ (fun a ha => ?_) (fun n => by simpa using bounded_lattice_pairs_local_scale μ T c n)
  refine ((effective_valuation_condition_holds (Fin 10) (Fin 10) a lam).1 M hM homogeneous_pred).trans (Nat.mul_le_mul le_rfl ?_)
  exact Nat.pow_le_pow_right hM ha

end
end residue_matrix_condition_6.X.DedekindPolynomial
