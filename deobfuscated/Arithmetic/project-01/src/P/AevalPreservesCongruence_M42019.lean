module
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.AlgebraMap

@[expose] public section

namespace w_arith.PolynomialHomogenization

variable {R : Type*} [CommRing R]

structure IsSubmultiplicativeSize (ν : R → ℕ) : Prop where
  zero : ν 0 = 0
  one_le : ν 1 ≤ 1
  add_le : ∀ x y, ν (x + y) ≤ ν x + ν y
  mul_le : ∀ x y, ν (x * y) ≤ ν x * ν y
  neg : ∀ x, ν (-x) = ν x

structure IsSubadditiveDegree (δ : R → ℕ) : Prop where
  zero : δ 0 = 0
  one : δ 1 = 0
  add_le : ∀ x y, δ (x + y) ≤ max (δ x) (δ y)
  mul_le : ∀ x y, δ (x * y) ≤ δ x + δ y
  neg : ∀ x, δ (-x) = δ x

namespace IsSubmultiplicativeSize
variable {ν : R → ℕ}

theorem functional_sub_le_of_replacement (h : IsSubmultiplicativeSize ν) (x y : R) : ν (x - y) ≤ ν x + ν y := by
  rw [sub_eq_add_neg, ← h.neg y]; exact h.add_le _ _

theorem bound_of_disjoint_prime_supports (h : IsSubmultiplicativeSize ν) {ι : Type*} (s : Finset ι) (f : ι → R) :
    ν (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ν (f i) :=
  Finset.le_sum_of_subadditive ν h.zero.le h.add_le s f

theorem nonarchimedean_prod_bound (h : IsSubmultiplicativeSize ν) {ι : Type*} (s : Finset ι) (f : ι → R) :
    ν (∏ i ∈ s, f i) ≤ ∏ i ∈ s, ν (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.one_le
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h.mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

theorem pow_le_span_bounded_monomials (h : IsSubmultiplicativeSize ν) (x : R) (k : ℕ) : ν (x ^ k) ≤ ν x ^ k := by
  induction k with
  | zero => simpa using h.one_le
  | succ k ih => rw [pow_succ, pow_succ]; exact (h.mul_le _ _).trans (Nat.mul_le_mul_right _ ih)

theorem aeval_mem_complexity_filtration (h : IsSubmultiplicativeSize ν) {τ : Type*} (f : τ → R) (hf : ∀ i, ν (f i) ≤ 1)
    (hc : ∀ c : ℤ, ν (algebraMap ℤ R c) ≤ c.natAbs) (P : MvPolynomial τ ℤ) :
    ν (MvPolynomial.aeval f P) ≤ ∑ d ∈ P.support, (P.coeff d).natAbs := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine (h.bound_of_disjoint_prime_supports _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  have hp : ν (∏ i ∈ d.support, f i ^ d i) ≤ 1 :=
    (h.nonarchimedean_prod_bound _ _).trans (Finset.prod_le_one
      fun i _ => (h.pow_le_span_bounded_monomials _ _).trans (pow_le_one₀ (Nat.zero_le _) (hf i)))
  calc ν (algebraMap ℤ R (P.coeff d) * ∏ i ∈ d.support, f i ^ d i)
      ≤ ν (algebraMap ℤ R (P.coeff d)) * ν (∏ i ∈ d.support, f i ^ d i) := h.mul_le _ _
    _ ≤ (P.coeff d).natAbs * 1 := Nat.mul_le_mul (hc _) hp
    _ = (P.coeff d).natAbs := mul_one _

theorem aeval_le_sum_abs_coeff (h : IsSubmultiplicativeSize ν) (x : R) (hx : ν x ≤ 1)
    (hc : ∀ c : ℤ, ν (algebraMap ℤ R c) ≤ c.natAbs) (Φ : Polynomial ℤ) :
    ν (Polynomial.aeval x Φ) ≤ ∑ i ∈ Finset.range (Φ.natDegree + 1), (Φ.coeff i).natAbs := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (h.bound_of_disjoint_prime_supports _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Algebra.smul_def]
  calc ν (algebraMap ℤ R (Φ.coeff i) * x ^ i) ≤ ν (algebraMap ℤ R (Φ.coeff i)) * ν (x ^ i) :=
      h.mul_le _ _
    _ ≤ (Φ.coeff i).natAbs * 1 := Nat.mul_le_mul (hc _) ((h.pow_le_span_bounded_monomials _ _).trans (pow_le_one₀
        (Nat.zero_le _) hx))
    _ = (Φ.coeff i).natAbs := mul_one _

end IsSubmultiplicativeSize

namespace IsSubadditiveDegree
variable {δ : R → ℕ}

theorem bound_of_disjoint_prime_supports (h : IsSubadditiveDegree δ) {ι : Type*} (s : Finset ι) (f : ι → R) {c : ℕ} (hf : ∀ i ∈ s,
    δ (f i) ≤ c) :
    δ (∑ i ∈ s, f i) ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h.add_le _ _).trans (max_le (hf i (Finset.mem_insert_self _ _))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem nonarchimedean_prod_bound (h : IsSubadditiveDegree δ) {ι : Type*} (s : Finset ι) (f : ι → R) :
    δ (∏ i ∈ s, f i) ≤ ∑ i ∈ s, δ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h.mul_le _ _).trans (Nat.add_le_add_left ih _)

theorem pow_le_span_bounded_monomials (h : IsSubadditiveDegree δ) (x : R) (k : ℕ) : δ (x ^ k) ≤ k * δ x := by
  induction k with
  | zero => simp [h.one]
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact (h.mul_le _ _).trans (Nat.add_le_add_right ih _)

theorem aeval_mem_complexity_filtration (h : IsSubadditiveDegree δ) {τ : Type*} (f : τ → R) (hf : ∀ i, δ (f i) ≤ 1)
    (hc : ∀ c : ℤ, δ (algebraMap ℤ R c) = 0) (P : MvPolynomial τ ℤ) :
    δ (MvPolynomial.aeval f P) ≤ P.totalDegree := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine h.bound_of_disjoint_prime_supports _ _ fun d hd => (h.mul_le _ _).trans ?_
  rw [hc, Nat.zero_add]
  refine (h.nonarchimedean_prod_bound _ _).trans ((Finset.sum_le_sum fun i _ => (h.pow_le_span_bounded_monomials _ _).trans
    (Nat.mul_le_mul_left _ (hf i))).trans ?_)
  simp only [mul_one]
  exact MvPolynomial.le_totalDegree hd

theorem aeval_le_sum_abs_coeff (h : IsSubadditiveDegree δ) (x : R) (hx : δ x ≤ 1)
    (hc : ∀ c : ℤ, δ (algebraMap ℤ R c) = 0) (Φ : Polynomial ℤ) :
    δ (Polynomial.aeval x Φ) ≤ Φ.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine h.bound_of_disjoint_prime_supports _ _ fun i hi => ?_
  rw [Algebra.smul_def]
  refine (h.mul_le _ _).trans ?_
  rw [hc, Nat.zero_add]
  exact (h.pow_le_span_bounded_monomials _ _).trans ((Nat.mul_le_mul_left _ hx).trans (by simp at hi; omega))

end IsSubadditiveDegree

theorem nat_abs_submultiplicative : IsSubmultiplicativeSize Int.natAbs :=
  ⟨rfl, by simp, Int.natAbs_add_le, fun x y => (Int.natAbs_mul x y).le, Int.natAbs_neg⟩

theorem total_degree_is_subadditive {σ : Type*} : IsSubadditiveDegree (MvPolynomial.totalDegree : MvPolynomial σ R → ℕ) :=
  ⟨MvPolynomial.totalDegree_zero, MvPolynomial.totalDegree_one, MvPolynomial.totalDegree_add,
    MvPolynomial.totalDegree_mul, MvPolynomial.totalDegree_neg⟩

section Lift
variable {σ : Type*} {ν δ : R → ℕ}

def coefficient_complexity (ν : R → ℕ) (p : MvPolynomial σ R) : ℕ := ∑ m ∈ p.support, ν (p.coeff m)

def coefficient_degree_bound (δ : R → ℕ) (p : MvPolynomial σ R) : ℕ := p.support.sup fun m => δ (p.coeff m)

def place_polynomial_value (ν : R → ℕ) (p : Polynomial R) : ℕ := ∑ i ∈ p.support, ν (p.coeff i)

def polynomial_coefficient_function_bound (δ : R → ℕ) (p : Polynomial R) : ℕ := p.support.sup fun i => δ (p.coeff i)

theorem coefficient_complexity_eq_sum (h0 : ν 0 = 0) {p : MvPolynomial σ R} {s : Finset (σ →₀ ℕ)}
    (hs : p.support ⊆ s) : coefficient_complexity ν p = ∑ m ∈ s, ν (p.coeff m) :=
  Finset.sum_subset hs fun m _ hm => by rw [MvPolynomial.notMem_support_iff.1 hm, h0]

theorem place_polynomial_value_eq_sum (h0 : ν 0 = 0) {p : Polynomial R} {s : Finset ℕ} (hs : p.support ⊆ s)
    :
    place_polynomial_value ν p = ∑ i ∈ s, ν (p.coeff i) :=
  Finset.sum_subset hs fun i _ hi => by rw [Polynomial.notMem_support_iff.1 hi, h0]

theorem coeff_le_coefficient_complexity (h0 : ν 0 = 0) (p : MvPolynomial σ R) (m : σ →₀ ℕ) : ν (p.coeff m) ≤ coefficient_complexity ν p
    := by
  by_cases hm : m ∈ p.support
  · exact Finset.single_le_sum (f := fun m => ν (p.coeff m)) (fun _ _ => Nat.zero_le _) hm
  · rw [MvPolynomial.notMem_support_iff.1 hm, h0]; exact Nat.zero_le _

theorem coeff_le_place_polynomial_value (h0 : ν 0 = 0) (p : Polynomial R) (i : ℕ) : ν (p.coeff i) ≤ place_polynomial_value ν p := by
  by_cases hi : i ∈ p.support
  · exact Finset.single_le_sum (f := fun i => ν (p.coeff i)) (fun _ _ => Nat.zero_le _) hi
  · rw [Polynomial.notMem_support_iff.1 hi, h0]; exact Nat.zero_le _

theorem support_card_le_coefficient_complexity (hpos : ∀ x : R, x ≠ 0 → 1 ≤ ν x) (p : MvPolynomial σ R) :
    p.support.card ≤ coefficient_complexity ν p := by
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun m hm => hpos _ (MvPolynomial.mem_support_iff.1 hm)

theorem coefficient_complexity_monomial_le (h0 : ν 0 = 0) (m : σ →₀ ℕ) (c : R) : coefficient_complexity ν (MvPolynomial.monomial m
    c) ≤ ν c := by
  classical
  rw [coefficient_complexity_eq_sum h0 MvPolynomial.support_monomial_subset, Finset.sum_singleton,
    MvPolynomial.coeff_monomial]
  simp

theorem place_value_monomial_le (h0 : ν 0 = 0) (i : ℕ) (c : R) : place_polynomial_value ν (Polynomial.monomial i c)
    ≤ ν c := by
  classical
  rw [place_polynomial_value_eq_sum h0 (Polynomial.support_monomial_subset i c), Finset.sum_singleton,
    Polynomial.coeff_monomial]
  simp

theorem coefficient_complexity_add_le_2 (h : IsSubmultiplicativeSize ν) (p q : MvPolynomial σ R) : coefficient_complexity ν (p + q) ≤ coefficient_complexity ν p +
    coefficient_complexity ν q := by
  classical
  rw [coefficient_complexity_eq_sum h.zero MvPolynomial.support_add,
    coefficient_complexity_eq_sum (p := p) (s := p.support ∪ q.support) h.zero Finset.subset_union_left,
    coefficient_complexity_eq_sum (p := q) (s := p.support ∪ q.support) h.zero Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using h.add_le (p.coeff m) (q.coeff m)

theorem place_polynomial_value_add_le (h : IsSubmultiplicativeSize ν) (p q : Polynomial R) : place_polynomial_value ν (p + q) ≤ place_polynomial_value ν p +
    place_polynomial_value ν q := by
  classical
  rw [place_polynomial_value_eq_sum h.zero Polynomial.support_add,
    place_polynomial_value_eq_sum (p := p) (s := p.support ∪ q.support) h.zero Finset.subset_union_left,
    place_polynomial_value_eq_sum (p := q) (s := p.support ∪ q.support) h.zero Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by simpa using h.add_le (p.coeff i) (q.coeff i)

theorem IsSubmultiplicativeSize.aeval_preserves_congruence (h : IsSubmultiplicativeSize ν) : IsSubmultiplicativeSize (coefficient_complexity ν : MvPolynomial σ R → ℕ) where
  zero := by simp [coefficient_complexity]
  one_le := by
    have := coefficient_complexity_monomial_le (σ := σ) h.zero 0 (1 : R)
    rw [← MvPolynomial.C_apply, MvPolynomial.C_1] at this
    exact this.trans h.one_le
  add_le := coefficient_complexity_add_le_2 h
  mul_le p q := by
    classical
    have e : p * q = ∑ m ∈ p.support, ∑ n ∈ q.support,
        MvPolynomial.monomial (m + n) (p.coeff m * q.coeff n) := by
      conv_lhs => rw [MvPolynomial.as_sum p, MvPolynomial.as_sum q]
      rw [Finset.sum_mul_sum]
      simp only [MvPolynomial.monomial_mul_monomial]
    have hs := Finset.le_sum_of_subadditive (ι := σ →₀ ℕ) (coefficient_complexity ν : MvPolynomial σ R → ℕ) (by
        simp [coefficient_complexity]) (coefficient_complexity_add_le_2 h)
    rw [e]
    calc coefficient_complexity ν (∑ m ∈ p.support, ∑ n ∈ q.support,
        MvPolynomial.monomial (m + n) (p.coeff m * q.coeff n))
        ≤ ∑ m ∈ p.support, ∑ n ∈ q.support, ν (p.coeff m) * ν (q.coeff n) :=
          (hs _ _).trans (Finset.sum_le_sum fun m _ => (hs _ _).trans
            (Finset.sum_le_sum fun n _ => (coefficient_complexity_monomial_le h.zero _ _).trans (h.mul_le _ _)))
      _ = coefficient_complexity ν p * coefficient_complexity ν q := by rw [coefficient_complexity, coefficient_complexity, Finset.sum_mul_sum]
  neg p := by simp [coefficient_complexity, h.neg]

theorem IsSubmultiplicativeSize.map_pow_and_aeval_of_map_mul_right (h : IsSubmultiplicativeSize ν) : IsSubmultiplicativeSize (place_polynomial_value ν : Polynomial R → ℕ) where
  zero := by simp [place_polynomial_value]
  one_le := by
    have := place_value_monomial_le h.zero 0 (1 : R)
    rw [Polynomial.monomial_zero_left, Polynomial.C_1] at this
    exact this.trans h.one_le
  add_le := place_polynomial_value_add_le h
  mul_le p q := by
    classical
    have e : p * q = ∑ m ∈ p.support, ∑ n ∈ q.support,
        Polynomial.monomial (m + n) (p.coeff m * q.coeff n) := by
      conv_lhs => rw [Polynomial.as_sum_support p, Polynomial.as_sum_support q]
      rw [Finset.sum_mul_sum]
      simp only [Polynomial.monomial_mul_monomial]
    have hs := Finset.le_sum_of_subadditive (ι := ℕ) (place_polynomial_value ν : Polynomial R → ℕ) (by simp
        [place_polynomial_value])
      (place_polynomial_value_add_le h)
    rw [e]
    calc place_polynomial_value ν (∑ m ∈ p.support, ∑ n ∈ q.support,
        Polynomial.monomial (m + n) (p.coeff m * q.coeff n))
        ≤ ∑ m ∈ p.support, ∑ n ∈ q.support, ν (p.coeff m) * ν (q.coeff n) :=
          (hs _ _).trans (Finset.sum_le_sum fun m _ => (hs _ _).trans
            (Finset.sum_le_sum fun n _ => (place_value_monomial_le h.zero _ _).trans (h.mul_le _ _)))
      _ = place_polynomial_value ν p * place_polynomial_value ν q := by rw [place_polynomial_value, place_polynomial_value, Finset.sum_mul_sum]
  neg p := by simp [place_polynomial_value, Polynomial.support_neg, Polynomial.coeff_neg, h.neg]

theorem coeff_bound_le_iff (h0 : δ 0 = 0) {p : MvPolynomial σ R} {c : ℕ} : coefficient_degree_bound δ p ≤ c ↔ ∀ m,
    δ (p.coeff m) ≤ c := by
  refine ⟨fun hp m => ?_, fun hp => Finset.sup_le fun m _ => hp m⟩
  by_cases hm : m ∈ p.support
  · exact (Finset.le_sup (f := fun m => δ (p.coeff m)) hm).trans hp
  · rw [MvPolynomial.notMem_support_iff.1 hm, h0]; exact Nat.zero_le _

theorem coefficient_bound_le_iff (h0 : δ 0 = 0) {p : Polynomial R} {c : ℕ} : polynomial_coefficient_function_bound δ p ≤ c ↔ ∀ i,
    δ (p.coeff i) ≤ c := by
  refine ⟨fun hp i => ?_, fun hp => Finset.sup_le fun i _ => hp i⟩
  by_cases hi : i ∈ p.support
  · exact (Finset.le_sup (f := fun i => δ (p.coeff i)) hi).trans hp
  · rw [Polynomial.notMem_support_iff.1 hi, h0]; exact Nat.zero_le _

theorem IsSubadditiveDegree.aeval_preserves_congruence (h : IsSubadditiveDegree δ) : IsSubadditiveDegree (coefficient_degree_bound δ : MvPolynomial σ R → ℕ) where
  zero := by simp [coefficient_degree_bound]
  one := by
    classical
    refine Nat.le_zero.1 ((coeff_bound_le_iff h.zero).2 fun m => ?_)
    rw [MvPolynomial.coeff_one]
    split_ifs <;> simp [h.one, h.zero]
  add_le p q := (coeff_bound_le_iff h.zero).2 fun m => by
    have e : (p + q).coeff m = p.coeff m + q.coeff m := by simp
    rw [e]
    exact (h.add_le (p.coeff m) (q.coeff m)).trans (max_le_max ((coeff_bound_le_iff h.zero).1 le_rfl m)
        ((coeff_bound_le_iff h.zero).1 le_rfl m))
  mul_le p q := (coeff_bound_le_iff h.zero).2 fun m => by
    classical
    rw [MvPolynomial.coeff_mul]
    exact h.bound_of_disjoint_prime_supports _ _ fun x _ => (h.mul_le _ _).trans
      (Nat.add_le_add ((coeff_bound_le_iff h.zero).1 le_rfl _) ((coeff_bound_le_iff h.zero).1 le_rfl _))
  neg p := by simp [coefficient_degree_bound, h.neg]

theorem IsSubadditiveDegree.map_pow_and_aeval_of_map_mul_right (h : IsSubadditiveDegree δ) : IsSubadditiveDegree (polynomial_coefficient_function_bound δ : Polynomial R → ℕ) where
  zero := by simp [polynomial_coefficient_function_bound]
  one := by
    refine Nat.le_zero.1 ((coefficient_bound_le_iff h.zero).2 fun i => ?_)
    rw [Polynomial.coeff_one]
    split_ifs <;> simp [h.one, h.zero]
  add_le p q := (coefficient_bound_le_iff h.zero).2 fun i => by
    rw [Polynomial.coeff_add]
    exact (h.add_le _ _).trans (max_le_max ((coefficient_bound_le_iff h.zero).1 le_rfl i) ((coefficient_bound_le_iff
        h.zero).1 le_rfl i))
  mul_le p q := (coefficient_bound_le_iff h.zero).2 fun i => by
    rw [Polynomial.coeff_mul]
    exact h.bound_of_disjoint_prime_supports _ _ fun x _ => (h.mul_le _ _).trans
      (Nat.add_le_add ((coefficient_bound_le_iff h.zero).1 le_rfl _) ((coefficient_bound_le_iff h.zero).1 le_rfl _))
  neg p := by simp [polynomial_coefficient_function_bound, Polynomial.support_neg, Polynomial.coeff_neg, h.neg]

theorem monomial_bound_le_coeff (h0 : δ 0 = 0) (m : σ →₀ ℕ) (c : R) : coefficient_degree_bound δ (MvPolynomial.monomial m c)
    ≤ δ c := by
  classical
  refine (coeff_bound_le_iff h0).2 fun m' => ?_
  rw [MvPolynomial.coeff_monomial]
  split_ifs <;> simp [h0]

theorem monomial_value_le (h0 : δ 0 = 0) (i : ℕ) (c : R) : polynomial_coefficient_function_bound δ (Polynomial.monomial i c) ≤
    δ c := by
  classical
  refine (coefficient_bound_le_iff h0).2 fun i' => ?_
  rw [Polynomial.coeff_monomial]
  split_ifs <;> simp [h0]

theorem coefficient_complexity_const_le (h0 : ν 0 = 0) (c : R) : coefficient_complexity ν (MvPolynomial.C c : MvPolynomial σ R) ≤ ν c
    := by
  rw [MvPolynomial.C_apply]; exact coefficient_complexity_monomial_le h0 0 c

theorem coefficient_complexity_variable_le_one (h0 : ν 0 = 0) (h1 : ν 1 ≤ 1) (i : σ) : coefficient_complexity ν (MvPolynomial.X i :
    MvPolynomial σ R) ≤ 1 := by
  rw [← pow_one (MvPolynomial.X i), MvPolynomial.X_pow_eq_monomial]
  exact (coefficient_complexity_monomial_le h0 _ 1).trans h1

theorem place_polynomial_value_const_le (h0 : ν 0 = 0) (c : R) : place_polynomial_value ν (Polynomial.C c) ≤ ν c := by
  rw [← Polynomial.monomial_zero_left]; exact place_value_monomial_le h0 0 c

theorem place_polynomial_value_var_le (h0 : ν 0 = 0) (h1 : ν 1 ≤ 1) : place_polynomial_value ν (Polynomial.X : Polynomial R) ≤ 1
    := by
  rw [← Polynomial.monomial_one_one_eq_X]; exact (place_value_monomial_le h0 1 1).trans h1

theorem constant_value_le (h0 : δ 0 = 0) (c : R) : coefficient_degree_bound δ (MvPolynomial.C c : MvPolynomial σ R) ≤ δ c :=
    by
  rw [MvPolynomial.C_apply]; exact monomial_bound_le_coeff h0 0 c

theorem mv_polynomial_var_weight_nonpos (h0 : δ 0 = 0) (h1 : δ 1 = 0) (i : σ) : coefficient_degree_bound δ (MvPolynomial.X i : MvPolynomial
    σ R) ≤ 0 := by
  rw [← pow_one (MvPolynomial.X i), MvPolynomial.X_pow_eq_monomial, ← h1]
  exact monomial_bound_le_coeff h0 _ 1

theorem polynomial_const_weight_le (h0 : δ 0 = 0) (c : R) : polynomial_coefficient_function_bound δ (Polynomial.C c) ≤ δ c := by
  rw [← Polynomial.monomial_zero_left]; exact monomial_value_le h0 0 c

theorem polynomial_var_weight_nonpos (h0 : δ 0 = 0) (h1 : δ 1 = 0) : polynomial_coefficient_function_bound δ (Polynomial.X : Polynomial R) ≤ 0 :=
    by
  rw [← Polynomial.monomial_one_one_eq_X, ← h1]; exact monomial_value_le h0 1 1

theorem IsSubadditiveDegree.functional_sub_le_of_replacement (h : IsSubadditiveDegree δ) (x y : R) : δ (x - y) ≤ max (δ x) (δ y) := by
  rw [sub_eq_add_neg, ← h.neg y]; exact h.add_le _ _

end Lift

end w_arith.PolynomialHomogenization
