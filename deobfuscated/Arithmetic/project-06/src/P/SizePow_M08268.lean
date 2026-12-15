module
public import P.DualNumberValuationCondition_M86713

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open Polynomial w_arith.V.EffectiveForm_1

private structure SubadditiveRingSize (R : Type) [CommRing R] where
  size : R → ℕ
  size_zero : size 0 = 0
  alg_of_size_neg : ∀ a, size (-a) = size a
  alg_of_size_add_1 : ∀ a b, size (a + b) ≤ size a + size b
  alg_of_size_mul_2 : ∀ a b, size (a * b) ≤ size a * size b
  size_one : size 1 ≤ 1

variable {R : Type} [CommRing R]

private lemma SubadditiveRingSize.alg_of_size_sub (N : SubadditiveRingSize R) (a b : R) : N.size (a - b) ≤ N.size a + N.size b
    := by
  rw [sub_eq_add_neg, ← N.alg_of_size_neg b]; exact N.alg_of_size_add_1 _ _

private lemma SubadditiveRingSize.residue_perturbation_weight_bound (N : SubadditiveRingSize R) {ι : Type} (s : Finset ι) (f : ι → R) :
    N.size (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N.size (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [N.size_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (N.alg_of_size_add_1 _ _).trans (Nat.add_le_add_left ih _)

private lemma SubadditiveRingSize.polynomial_size_bounds_prod (N : SubadditiveRingSize R) {ι : Type} (s : Finset ι) (f : ι → R) :
    N.size (∏ i ∈ s, f i) ≤ ∏ i ∈ s, N.size (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using N.size_one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (N.alg_of_size_mul_2 _ _).trans (Nat.mul_le_mul_left _ ih)

private lemma SubadditiveRingSize.size_int_unit_smul (N : SubadditiveRingSize R) (u : ℤˣ) (x : R) : N.size (u • x) =
    N.size x := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [one_smul]
  · rw [Units.neg_smul, one_smul, N.alg_of_size_neg]

private def integer_ring_size : SubadditiveRingSize ℤ where
  size := Int.natAbs
  size_zero := rfl
  alg_of_size_neg := Int.natAbs_neg
  alg_of_size_add_1 := Int.natAbs_add_le
  alg_of_size_mul_2 a b := (Int.natAbs_mul a b).le
  size_one := le_rfl

private def weighted_polynomial_size_1 {σ : Type} (N : R → ℕ) (w : (σ →₀ ℕ) → ℕ) (P : MvPolynomial σ R) : ℕ :=
  ∑ a ∈ P.support, N (P.coeff a) * w a

variable {σ : Type}

private lemma weighted_size_eq_sum_of_support_subset (N : SubadditiveRingSize R) (w : (σ →₀ ℕ) → ℕ) {P : MvPolynomial σ
    R} {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) : weighted_polynomial_size_1 N.size w P = ∑ a ∈ s, N.size (P.coeff a) * w a := by
  refine Finset.sum_subset h fun a _ ha => ?_
  rw [show P.coeff a = 0 by simpa using ha, N.size_zero, zero_mul]

private lemma weighted_coeff_le_polynomial_size (N : SubadditiveRingSize R) (w : (σ →₀ ℕ) → ℕ) (P : MvPolynomial σ R) (a
    : σ →₀ ℕ) :
    N.size (P.coeff a) * w a ≤ weighted_polynomial_size_1 N.size w P := by
  by_cases ha : a ∈ P.support
  · exact Finset.single_le_sum (f := fun a => N.size (P.coeff a) * w a)
      (fun _ _ => Nat.zero_le _) ha
  · rw [show P.coeff a = 0 by simpa using ha, N.size_zero, zero_mul]; exact Nat.zero_le _

private lemma weight_le_size_of_mem_support (N : SubadditiveRingSize R) (w : (σ →₀ ℕ) → ℕ) (hN : ∀ r : R, r ≠ 0 → 1
    ≤ N.size r) {P : MvPolynomial σ R}
    {a : σ →₀ ℕ} (ha : a ∈ P.support) : w a ≤ weighted_polynomial_size_1 N.size w P :=
  calc w a ≤ N.size (P.coeff a) * w a := Nat.le_mul_of_pos_left _ (hN _ (by simpa using ha))
    _ ≤ _ := weighted_coeff_le_polynomial_size N w P a

private lemma weighted_size_add_le (N : SubadditiveRingSize R) (w : (σ →₀ ℕ) → ℕ) (P Q : MvPolynomial σ R) :
    weighted_polynomial_size_1 N.size w (P + Q) ≤ weighted_polynomial_size_1 N.size w P + weighted_polynomial_size_1 N.size w Q := by
  classical
  rw [weighted_size_eq_sum_of_support_subset N w (MvPolynomial.support_add (p := P) (q := Q)),
    weighted_size_eq_sum_of_support_subset N w (Finset.subset_union_left : P.support ⊆ P.support ∪ Q.support),
    weighted_size_eq_sum_of_support_subset N w (Finset.subset_union_right : Q.support ⊆ P.support ∪ Q.support),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← add_mul]
  exact Nat.mul_le_mul_right _ (by simpa using N.alg_of_size_add_1 (P.coeff a) (Q.coeff a))

private lemma weighted_polynomial_size_neg (N : SubadditiveRingSize R) (w : (σ →₀ ℕ) → ℕ) (P : MvPolynomial σ R) :
    weighted_polynomial_size_1 N.size w (-P) = weighted_polynomial_size_1 N.size w P := by
  simp [weighted_polynomial_size_1, N.alg_of_size_neg]

private lemma weighted_size_monomial_le (N : SubadditiveRingSize R) (w : (σ →₀ ℕ) → ℕ) (a : σ →₀ ℕ) (r : R) :
    weighted_polynomial_size_1 N.size w (MvPolynomial.monomial a r) ≤ N.size r * w a := by
  classical
  rw [weighted_size_eq_sum_of_support_subset N w MvPolynomial.support_monomial_subset]
  simp

private lemma weighted_size_sum_le (N : SubadditiveRingSize R) (w : (σ →₀ ℕ) → ℕ) {ι : Type} (s : Finset ι) (f :
    ι → MvPolynomial σ R) :
    weighted_polynomial_size_1 N.size w (∑ i ∈ s, f i) ≤ ∑ i ∈ s, weighted_polynomial_size_1 N.size w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weighted_polynomial_size_1]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (weighted_size_add_le N w _ _).trans (Nat.add_le_add_left ih _)

private lemma weighted_polynomial_size_mul_le (N : SubadditiveRingSize R) (w : (σ →₀ ℕ) → ℕ) (hw : ∀ a b, w (a + b) ≤ w a *
    w b) (P Q : MvPolynomial σ R) :
    weighted_polynomial_size_1 N.size w (P * Q) ≤ weighted_polynomial_size_1 N.size w P * weighted_polynomial_size_1 N.size w Q := by
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      MvPolynomial.monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [MvPolynomial.monomial_mul_monomial]
  have e : weighted_polynomial_size_1 N.size w P * weighted_polynomial_size_1 N.size w Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      (N.size (P.coeff a) * w a) * (N.size (Q.coeff b) * w b) := by
    rw [weighted_polynomial_size_1, weighted_polynomial_size_1, Finset.sum_mul_sum]
  rw [h, e]
  refine (weighted_size_sum_le N w _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  refine (weighted_size_sum_le N w _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  refine (weighted_size_monomial_le N w _ _).trans ?_
  calc N.size (P.coeff a * Q.coeff b) * w (a + b)
      ≤ (N.size (P.coeff a) * N.size (Q.coeff b)) * (w a * w b) :=
        Nat.mul_le_mul (N.alg_of_size_mul_2 _ _) (hw _ _)
    _ = _ := by ring

private lemma weighted_size_const_le (N : SubadditiveRingSize R) (w : (σ →₀ ℕ) → ℕ) (r : R) : weighted_polynomial_size_1 N.size w
    (MvPolynomial.C r) ≤ N.size r * w 0 := by
  rw [MvPolynomial.C_apply]; exact weighted_size_monomial_le N w 0 r

private def SubadditiveRingSize.lift (N : SubadditiveRingSize R) (w : (σ →₀ ℕ) → ℕ) (wei_121 : w 0 ≤ 1) (hw : ∀ a b, w (a +
    b) ≤ w a * w b) :
    SubadditiveRingSize (MvPolynomial σ R) where
  size := weighted_polynomial_size_1 N.size w
  size_zero := by simp [weighted_polynomial_size_1]
  alg_of_size_neg := weighted_polynomial_size_neg N w
  alg_of_size_add_1 := weighted_size_add_le N w
  alg_of_size_mul_2 := weighted_polynomial_size_mul_le N w hw
  size_one := by
    rw [← MvPolynomial.C_1]
    exact (weighted_size_const_le N w 1).trans (by simpa using Nat.mul_le_mul N.size_one wei_121)

private def multiindex_weight_2 (t : ℕ) (a : σ →₀ ℕ) : ℕ := t ^ (a.sum fun _ e => e)

private lemma coordinate_weight_zero_le_one (t : ℕ) : multiindex_weight_2 t (0 : σ →₀ ℕ) ≤ 1 := by simp [multiindex_weight_2]

private lemma coordinate_weight_add_le_mul (t : ℕ) (a b : σ →₀ ℕ) :
    multiindex_weight_2 t (a + b) ≤ multiindex_weight_2 t a * multiindex_weight_2 t b := by
  rw [multiindex_weight_2, multiindex_weight_2, multiindex_weight_2,
    Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), pow_add]

private def local_coordinate_height {γ : Type} (t : ℕ) : SubadditiveRingSize (MvPolynomial γ ℤ) :=
  integer_ring_size.lift (multiindex_weight_2 t) (coordinate_weight_zero_le_one t) (coordinate_weight_add_le_mul t)

private lemma one_le_int_size (r : ℤ) (hr : r ≠ 0) : 1 ≤ integer_ring_size.size r := Int.natAbs_pos.mpr hr

private lemma one_le_local_height_of_ne_zero {γ : Type} (t : ℕ) (ht : 1 ≤ t) (r : MvPolynomial γ ℤ) (hr : r ≠ 0) :
    1 ≤ (local_coordinate_height t).size r := by
  obtain ⟨a, ha⟩ := MvPolynomial.ne_zero_iff.mp hr
  have h1 : 1 ≤ multiindex_weight_2 t a := Nat.one_le_pow _ _ ht
  exact (weight_le_size_of_mem_support integer_ring_size (multiindex_weight_2 t) one_le_int_size
    (by simpa using ha : a ∈ r.support)).trans' h1

private lemma coordinate_height_le_of_bounded {γ : Type} (t b : ℕ) (ht : 1 ≤ t) (r : MvPolynomial γ ℤ) (hr : Bounded_1 b
    r) :
    (local_coordinate_height t).size r ≤ 2 ^ b * t ^ b := by
  change ∑ a ∈ r.support, (r.coeff a).natAbs * t ^ (a.sum fun _ e => e) ≤ _
  calc _ ≤ ∑ a ∈ r.support, (r.coeff a).natAbs * t ^ b := Finset.sum_le_sum fun a ha =>
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ht ((MvPolynomial.le_totalDegree ha).trans
            hr.1))
    _ = (∑ a ∈ r.support, (r.coeff a).natAbs) * t ^ b := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hr.2

private lemma local_height_nat_cast_le {γ : Type} (t m : ℕ) : (local_coordinate_height t).size (m : MvPolynomial γ ℤ) ≤ m := by
  have e : (m : MvPolynomial γ ℤ) = MvPolynomial.C (m : ℤ) := (map_natCast _ m).symm
  rw [e]
  exact (weighted_size_const_le integer_ring_size (multiindex_weight_2 t) _).trans (by simp [integer_ring_size, multiindex_weight_2])

private lemma local_height_hasse_coeff_le {γ : Type} (t b : ℕ) (ht : 1 ≤ t) (g : Polynomial (MvPolynomial γ ℤ))
    (hg : height_polynomial_bound b g) (m k : ℕ) : (local_coordinate_height t).size ((hasseDeriv m g).coeff k) ≤ 4 ^ b * t ^ b
        := by
  rw [hasseDeriv_coeff]
  by_cases hk : k + m ≤ b
  · refine ((local_coordinate_height t).alg_of_size_mul_2 _ _).trans ?_
    have h1 : (local_coordinate_height t).size (((k + m).choose m : ℕ) : MvPolynomial γ ℤ) ≤ 2 ^ b :=
      (local_height_nat_cast_le t _).trans ((Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by
          norm_num) hk))
    calc _ ≤ 2 ^ b * (2 ^ b * t ^ b) := Nat.mul_le_mul h1 (coordinate_height_le_of_bounded t b ht _ (hg.2 _))
      _ = 4 ^ b * t ^ b := by rw [show (4 : ℕ) = 2 * 2 from rfl, mul_pow]; ring
  · rw [coeff_eq_zero_of_natDegree_lt (by have := hg.1; omega), mul_zero, (local_coordinate_height t).size_zero]
    exact Nat.zero_le _


private lemma SubadditiveRingSize.size_pow_1 (N : SubadditiveRingSize R) (a : R) (k : ℕ) :
    N.size (a ^ k) ≤ N.size a ^ k := by
  induction k with
  | zero => simpa using N.size_one
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (N.alg_of_size_mul_2 _ _).trans (Nat.mul_le_mul_right _ ih)

private def integer_polynomial_size_2 (N : R → ℕ) (s : ℕ) (p : R[X]) : ℕ := ∑ k ∈ p.support, N (p.coeff k) * s ^ k

private lemma polynomial_size_eq_sum_of_support_subset_1 (N : SubadditiveRingSize R) (s : ℕ) {p : R[X]} {t : Finset ℕ}
    (h : p.support ⊆ t) : integer_polynomial_size_2 N.size s p = ∑ k ∈ t, N.size (p.coeff k) * s ^ k := by
  refine Finset.sum_subset h fun k _ hk => ?_
  rw [show p.coeff k = 0 by simpa using hk, N.size_zero, zero_mul]

private lemma weighted_coeff_le_polynomial_size_1 (N : SubadditiveRingSize R) (s : ℕ) (p : R[X]) (k : ℕ) :
    N.size (p.coeff k) * s ^ k ≤ integer_polynomial_size_2 N.size s p := by
  by_cases hk : k ∈ p.support
  · exact Finset.single_le_sum (f := fun k => N.size (p.coeff k) * s ^ k)
      (fun _ _ => Nat.zero_le _) hk
  · rw [show p.coeff k = 0 by simpa using hk, N.size_zero, zero_mul]; exact Nat.zero_le _

private lemma integer_polynomial_size_add_le (N : SubadditiveRingSize R) (s : ℕ) (p q : R[X]) :
    integer_polynomial_size_2 N.size s (p + q) ≤ integer_polynomial_size_2 N.size s p + integer_polynomial_size_2 N.size s q := by
  classical
  rw [polynomial_size_eq_sum_of_support_subset_1 N s (Polynomial.support_add (p := p) (q := q)),
    polynomial_size_eq_sum_of_support_subset_1 N s (Finset.subset_union_left : p.support ⊆ p.support ∪ q.support),
    polynomial_size_eq_sum_of_support_subset_1 N s (Finset.subset_union_right : q.support ⊆ p.support ∪ q.support),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← add_mul]
  exact Nat.mul_le_mul_right _ (by simpa using N.alg_of_size_add_1 (p.coeff k) (q.coeff k))

private lemma polynomial_size_neg_2 (N : SubadditiveRingSize R) (s : ℕ) (p : R[X]) :
    integer_polynomial_size_2 N.size s (-p) = integer_polynomial_size_2 N.size s p := by
  simp [integer_polynomial_size_2, N.alg_of_size_neg]

private lemma monomial_size_le (N : SubadditiveRingSize R) (s k : ℕ) (r : R) :
    integer_polynomial_size_2 N.size s (monomial k r) ≤ N.size r * s ^ k := by
  classical
  rw [polynomial_size_eq_sum_of_support_subset_1 N s (Polynomial.support_monomial_subset k r)]
  simp

private lemma polynomial_size_sum_le_2 (N : SubadditiveRingSize R) (s : ℕ) {ι : Type} (u : Finset ι) (f : ι → R[X]) :
    integer_polynomial_size_2 N.size s (∑ i ∈ u, f i) ≤ ∑ i ∈ u, integer_polynomial_size_2 N.size s (f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [integer_polynomial_size_2]
  | @insert i u hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (integer_polynomial_size_add_le N s _ _).trans (Nat.add_le_add_left ih _)

private lemma integer_polynomial_size_mul_le (N : SubadditiveRingSize R) (s : ℕ) (p q : R[X]) :
    integer_polynomial_size_2 N.size s (p * q) ≤ integer_polynomial_size_2 N.size s p * integer_polynomial_size_2 N.size s q := by
  have h : p * q = ∑ i ∈ p.support, ∑ j ∈ q.support, monomial (i + j) (p.coeff i * q.coeff j) := by
    conv_lhs => rw [p.as_sum_support, q.as_sum_support]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul_monomial]
  have e : integer_polynomial_size_2 N.size s p * integer_polynomial_size_2 N.size s q = ∑ i ∈ p.support, ∑ j ∈ q.support,
      (N.size (p.coeff i) * s ^ i) * (N.size (q.coeff j) * s ^ j) := by
    rw [integer_polynomial_size_2, integer_polynomial_size_2, Finset.sum_mul_sum]
  rw [h, e]
  refine (polynomial_size_sum_le_2 N s _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (polynomial_size_sum_le_2 N s _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine (monomial_size_le N s _ _).trans ?_
  calc N.size (p.coeff i * q.coeff j) * s ^ (i + j)
      ≤ (N.size (p.coeff i) * N.size (q.coeff j)) * (s ^ i * s ^ j) :=
        Nat.mul_le_mul (N.alg_of_size_mul_2 _ _) (pow_add s i j).le
    _ = _ := by ring

private def SubadditiveRingSize.eval_derivation_dual_numbers (N : SubadditiveRingSize R) (s : ℕ) : SubadditiveRingSize R[X] where
  size := integer_polynomial_size_2 N.size s
  size_zero := by simp [integer_polynomial_size_2]
  alg_of_size_neg := polynomial_size_neg_2 N s
  alg_of_size_add_1 := integer_polynomial_size_add_le N s
  alg_of_size_mul_2 := integer_polynomial_size_mul_le N s
  size_one := by
    rw [← monomial_zero_one]
    exact (monomial_size_le N s 0 1).trans (by simpa using N.size_one)

private lemma polynomial_size_const_le (N : SubadditiveRingSize R) (s : ℕ) (r : R) :
    (N.eval_derivation_dual_numbers s).size (C r) ≤ N.size r := by
  rw [← monomial_zero_left]
  exact (monomial_size_le N s 0 r).trans (by simp)

private lemma polynomial_size_x_le (N : SubadditiveRingSize R) (s : ℕ) : (N.eval_derivation_dual_numbers s).size (X : R[X]) ≤ s := by
  rw [← monomial_one_one_eq_X]
  exact (monomial_size_le N s 1 1).trans (by simpa using Nat.mul_le_mul_right s N.size_one)

private lemma resultant_size_le_factorial_mul {A : Type} [CommRing A] (S : SubadditiveRingSize A) (f g : A[X]) (m n ProductCoordinateModel TorsionUniformization_1 : ℕ)
    (hf : ∀ k, S.size (f.coeff k) ≤ ProductCoordinateModel) (hg : ∀ k, S.size (g.coeff k) ≤ TorsionUniformization_1) :
    S.size (resultant f g m n) ≤ (m + n).factorial * (TorsionUniformization_1 ^ m * ProductCoordinateModel ^ n) := by
  have h_loc_5629 : ∀ p : Equiv.Perm (Fin (m + n)),
      S.size (Equiv.Perm.sign p • ∏ i, sylvester f g m n (p i) i) ≤ TorsionUniformization_1 ^ m * ProductCoordinateModel ^ n := by
    intro p
    rw [S.size_int_unit_smul]
    refine (S.polynomial_size_bounds_prod _ _).trans ?_
    rw [Fin.prod_univ_add]
    refine Nat.mul_le_mul ?_ ?_
    · calc _ ≤ ∏ _i : Fin m, TorsionUniformization_1 := Finset.prod_le_prod fun i _ => ?_
        _ = TorsionUniformization_1 ^ m := by simp
      simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs
      · exact hg _
      · rw [S.size_zero]; exact Nat.zero_le _
    · calc _ ≤ ∏ _i : Fin n, ProductCoordinateModel := Finset.prod_le_prod fun i _ => ?_
        _ = ProductCoordinateModel ^ n := by simp
      simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs
      · exact hf _
      · rw [S.size_zero]; exact Nat.zero_le _
  rw [resultant, Matrix.det_apply]
  refine (S.residue_perturbation_weight_bound _ _).trans ?_
  calc _ ≤ ∑ _p : Equiv.Perm (Fin (m + n)), TorsionUniformization_1 ^ m * ProductCoordinateModel ^ n := Finset.sum_le_sum fun p _ => h_loc_5629 p
    _ = _ := by simp [Finset.card_univ, Fintype.card_perm]

private lemma nat_degree_hasse_product_le {A : Type} [CommRing A] {n : ℕ} (g : A[X])
    (e : Fin n → ℕ) (hg : g.natDegree ≤ n) :
    (∏ m : Fin n, hasseDeriv m g ^ e m).natDegree ≤ n * ∑ m, e m := by
  refine (natDegree_prod_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => natDegree_pow_le.trans ?_
  calc e m * (hasseDeriv m g).natDegree ≤ e m * n :=
        Nat.mul_le_mul_left _ ((natDegree_hasseDeriv_le _ _).trans (by omega))
    _ = n * e m := mul_comm _ _

private lemma polynomial_of_exponents_factorization {Ω : Type} [Field Ω] {n : ℕ} (b : ℕ) (a : Ω) (x : Fin n → Ω)
    (e : Fin n → ℕ) (hb : n * ∑ m, e m ≤ b) : polynomial_of_exponents b (root_polynomial a x) e =
      C (a ^ b) * ∏ i, (1 - X * C (∏ m : Fin n, scaled_coordinate a x m i ^ e m)) := by
  have exists_weighted_homogeneous_monic_relation : (root_polynomial a x).natDegree ≤ n := by
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simp
  have hn : (1 - C X * (∏ m : Fin n, hasseDeriv m (root_polynomial a x) ^ e m).map
      (C : Ω →+* Polynomial Ω)).natDegree ≤ b := by
    refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    refine (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans ?_)
    exact (nat_degree_hasse_product_le _ e exists_weighted_homogeneous_monic_relation).trans hb
  unfold polynomial_of_exponents
  set h := (1 - C X * (∏ m : Fin n, hasseDeriv m (root_polynomial a x) ^ e m).map
    (C : Ω →+* Polynomial Ω)) with hh
  have is_unit_of_matrix_base_change : (root_polynomial a x).map (C : Ω →+* Polynomial Ω) = C (C a) * ∏ i, (X - C (C (x i))) := by
    simp [root_polynomial, Polynomial.map_prod]
  have h_monic_17 : (∏ i : Fin n, (X - C (C (x i) : Polynomial Ω))).natDegree = n := by
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simp
  have height_bound_prod := resultant_prod_left Finset.univ
    (fun i : Fin n => X - C (C (x i) : Polynomial Ω)) h b (by simp) hn
  rw [h_monic_17] at height_bound_prod
  rw [is_unit_of_matrix_base_change, resultant_C_mul_left, height_bound_prod, C_pow]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ hn, hh]
  simp [eval_prod, scaled_coordinate, Polynomial.eval_map, Polynomial.eval₂_at_apply]

private lemma polynomial_of_exponents_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ}
    (b : ℕ) (g : Polynomial R) (e : Fin n → ℕ) :
    polynomial_of_exponents b (g.map φ) e = (polynomial_of_exponents b g e).map φ := by
  rw [show (polynomial_of_exponents b g e).map φ = mapRingHom φ (polynomial_of_exponents b g e) from rfl]
  unfold polynomial_of_exponents
  rw [← resultant_map_map]
  congr 1
  · rw [Polynomial.map_map, Polynomial.map_map, mapRingHom_comp_C]
  · simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
      coe_mapRingHom, Polynomial.map_X, Polynomial.map_map, mapRingHom_comp_C,
      Polynomial.map_prod, Polynomial.map_pow, hasseDeriv_map]

private lemma local_height_hasse_product_coeff_le {γ : Type} {n b : ℕ} (t : ℕ) (ht : 1 ≤ t)
    (g : Polynomial (MvPolynomial γ ℤ)) (e : Fin n → ℕ) (he : ∑ m, e m ≤ b)
    (hg : height_polynomial_bound b g) (k : ℕ) :
    (local_coordinate_height t).size ((∏ m : Fin n, hasseDeriv m g ^ e m).coeff k) ≤
      ((b + 1) * (4 ^ b * t ^ b)) ^ b := by
  set T := (local_coordinate_height (γ := γ) t).eval_derivation_dual_numbers 1
  have hA : 0 < (b + 1) * (4 ^ b * t ^ b) := by positivity
  have hD : ∀ m : ℕ, T.size (hasseDeriv m g) ≤ (b + 1) * (4 ^ b * t ^ b) := by
    intro m
    have hsub : (hasseDeriv m g).support ⊆ Finset.range (b + 1) :=
      supp_subset_range_natDegree_succ.trans (Finset.range_subset_range.mpr (by
        have := natDegree_hasseDeriv_le g m; have := hg.1; omega))
    change integer_polynomial_size_2 (local_coordinate_height t).size 1 (hasseDeriv m g) ≤ _
    rw [polynomial_size_eq_sum_of_support_subset_1 (local_coordinate_height t) 1 hsub]
    calc _ ≤ ∑ _k ∈ Finset.range (b + 1), 4 ^ b * t ^ b := Finset.sum_le_sum fun k _ => by
          rw [one_pow, mul_one]; exact local_height_hasse_coeff_le t b ht g hg m k
      _ = _ := by simp
  calc _ = (local_coordinate_height t).size ((∏ m : Fin n, hasseDeriv m g ^ e m).coeff k) * 1 ^ k := by
        rw [one_pow, mul_one]
    _ ≤ T.size (∏ m : Fin n, hasseDeriv m g ^ e m) := weighted_coeff_le_polynomial_size_1 (local_coordinate_height t) 1 _ k
    _ ≤ ∏ m : Fin n, T.size (hasseDeriv m g ^ e m) := T.polynomial_size_bounds_prod _ _
    _ ≤ ∏ m : Fin n, ((b + 1) * (4 ^ b * t ^ b)) ^ e m := Finset.prod_le_prod fun m _ =>
        (T.size_pow_1 _ _).trans (Nat.pow_le_pow_left (hD m) _)
    _ = ((b + 1) * (4 ^ b * t ^ b)) ^ ∑ m, e m := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ _ := Nat.pow_le_pow_right hA he

private lemma size_polynomial_of_exponents_le {γ : Type} {n b : ℕ} (g : Polynomial (MvPolynomial γ ℤ))
    (e : Fin n → ℕ) (he : ∑ m, e m ≤ b) (hg : height_polynomial_bound b g) (t s : ℕ) (ht : 1 ≤ t)
    (hs : 1 ≤ s) : ((local_coordinate_height t).eval_derivation_dual_numbers s).size (polynomial_of_exponents b g e) ≤
      (n + b).factorial *
        ((2 * s * ((b + 1) * (4 ^ b * t ^ b)) ^ b) ^ n * (2 ^ b * t ^ b) ^ b) := by
  set S := (local_coordinate_height (γ := γ) t).eval_derivation_dual_numbers s
  set A := (b + 1) * (4 ^ b * t ^ b)
  have hA : 0 < A := by positivity
  unfold polynomial_of_exponents
  refine resultant_size_le_factorial_mul S _ _ n b _ _ (fun k => ?_) (fun k => ?_)
  · rw [Polynomial.coeff_map]
    exact (polynomial_size_const_le (local_coordinate_height t) s _).trans (coordinate_height_le_of_bounded t b ht _ (hg.2 k))
  · rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_map]
    have h1 : S.size ((1 : Polynomial (Polynomial (MvPolynomial γ ℤ))).coeff k) ≤ 1 := by
      rw [Polynomial.coeff_one]
      split_ifs
      · exact S.size_one
      · rw [S.size_zero]; exact Nat.zero_le _
    have h2 : S.size (X * C ((∏ m : Fin n, hasseDeriv m g ^ e m).coeff k)) ≤ s * A ^ b :=
      (S.alg_of_size_mul_2 _ _).trans (Nat.mul_le_mul (polynomial_size_x_le (local_coordinate_height t) s)
        ((polynomial_size_const_le (local_coordinate_height t) s _).trans (local_height_hasse_product_coeff_le t ht g e he hg k)))
    have hX : 1 ≤ s * A ^ b := Nat.mul_le_mul hs (Nat.one_le_pow _ _ hA)
    calc _ ≤ 1 + s * A ^ b := (S.alg_of_size_sub _ _).trans (Nat.add_le_add h1 h2)
      _ ≤ 2 * (s * A ^ b) := by omega
      _ = 2 * s * A ^ b := (mul_assoc _ _ _).symm

private lemma four_dimensional_moment_bound (n b : ℕ) (hn : n ≤ b) :
    (n + b).factorial * ((2 * ((b + 1) * 4 ^ b) ^ b) ^ n * (2 ^ b) ^ b) ≤ 2 ^ (9 * b ^ 3) := by
  have h1 : (n + b).factorial ≤ 2 ^ ((n + b) * (n + b)) :=
    calc (n + b).factorial ≤ (n + b) ^ (n + b) := Nat.factorial_le_pow _
      _ ≤ (2 ^ (n + b)) ^ (n + b) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = _ := (pow_mul _ _ _).symm
  have h2 : (b + 1) * 4 ^ b ≤ 2 ^ (3 * b) :=
    calc (b + 1) * 4 ^ b ≤ 2 ^ b * 4 ^ b := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
      _ = 2 ^ (3 * b) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]; congr 1; ring
  have h3 : (2 * ((b + 1) * 4 ^ b) ^ b) ^ n * (2 ^ b) ^ b ≤ 2 ^ ((3 * b * b + 1) * n + b * b) :=
    calc _ ≤ (2 * (2 ^ (3 * b)) ^ b) ^ n * (2 ^ b) ^ b :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _)) _)
      _ = _ := by ring
  have h4 : (n + b) * (n + b) + ((3 * b * b + 1) * n + b * b) ≤ 9 * b ^ 3 := by
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb; have : n = 0 := by omega
      subst this; simp
    · have e1 : n * n ≤ b * b := Nat.mul_le_mul hn hn
      have e2 : n * b ≤ b * b := Nat.mul_le_mul_right _ hn
      have spe_100 : b * b * n ≤ b * b * b := Nat.mul_le_mul_left _ hn
      have finite_prime_condition_of_max_valuation_diff : b * b ≤ b * b * b := Nat.le_mul_of_pos_right _ hb
      have integral_polynomial_hypothesis_of_aux_conditions : b ≤ b * b := Nat.le_mul_of_pos_right _ hb
      nlinarith
  calc _ ≤ 2 ^ ((n + b) * (n + b)) * 2 ^ ((3 * b * b + 1) * n + b * b) := Nat.mul_le_mul h1 h3
    _ = 2 ^ ((n + b) * (n + b) + ((3 * b * b + 1) * n + b * b)) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (9 * b ^ 3) := Nat.pow_le_pow_right (by norm_num) h4

private lemma dist_term_neg_sq (F c s t n b : ℕ) :
    F * ((2 * s * (c * (4 ^ b * t ^ b)) ^ b) ^ n * (2 ^ b * t ^ b) ^ b) =
      F * ((2 * (c * 4 ^ b) ^ b) ^ n * (2 ^ b) ^ b) * (s ^ n * t ^ (b * b * n + b * b)) := by
  ring

private lemma nat_degree_polynomial_of_exponents_le {γ : Type} {n b : ℕ} (g : Polynomial (MvPolynomial γ ℤ))
    (e : Fin n → ℕ) (he : ∑ m, e m ≤ b) (hg : height_polynomial_bound b g) :
    (polynomial_of_exponents b g e).natDegree ≤ n := by
  set K := (n + b).factorial * ((2 * ((b + 1) * 4 ^ b) ^ b) ^ n * (2 ^ b) ^ b)
  have hK : 0 < K := by positivity
  have hbound := size_polynomial_of_exponents_le g e he hg 1 (K + 1) le_rfl (by omega)
  rw [dist_term_neg_sq, one_pow, mul_one] at hbound
  change _ ≤ K * (K + 1) ^ n at hbound
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  by_contra eva_108
  have hw : (K + 1) ^ k ≤ ((local_coordinate_height 1).eval_derivation_dual_numbers (K + 1)).size (polynomial_of_exponents b g e) :=
    calc (K + 1) ^ k ≤ (local_coordinate_height 1).size ((polynomial_of_exponents b g e).coeff k) * (K + 1) ^ k :=
          Nat.le_mul_of_pos_left _ (one_le_local_height_of_ne_zero 1 le_rfl _ eva_108)
      _ ≤ _ := weighted_coeff_le_polynomial_size_1 (local_coordinate_height 1) (K + 1) _ k
  have h4 : (K + 1) ^ (n + 1) ≤ (K + 1) ^ k := Nat.pow_le_pow_right (by omega) (by omega)
  have h5 : K * (K + 1) ^ n < (K + 1) ^ (n + 1) := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self K) (pow_pos (by omega) _)
  omega

private lemma polynomial_of_exponents_coeff_bounded {γ : Type} {n b : ℕ} (g : Polynomial (MvPolynomial γ ℤ))
    (e : Fin n → ℕ) (hn : n ≤ b) (he : ∑ m, e m ≤ b) (hg : height_polynomial_bound b g) (k : ℕ) :
    Bounded_1 (9 * b ^ 3) ((polynomial_of_exponents b g e).coeff k) := by
  set K := (n + b).factorial * ((2 * ((b + 1) * 4 ^ b) ^ b) ^ n * (2 ^ b) ^ b)
  have hK : 0 < K := by positivity
  have hcoeff : ∀ t, 1 ≤ t → (local_coordinate_height t).size ((polynomial_of_exponents b g e).coeff k) ≤
      K * t ^ (b * b * n + b * b) := by
    intro t ht
    have hbound := size_polynomial_of_exponents_le g e he hg t 1 ht le_rfl
    rw [dist_term_neg_sq, one_pow, one_mul] at hbound
    change _ ≤ K * t ^ (b * b * n + b * b) at hbound
    have h := weighted_coeff_le_polynomial_size_1 (local_coordinate_height t) 1 (polynomial_of_exponents b g e) k
    rw [one_pow, mul_one] at h
    exact h.trans hbound
  refine ⟨?_, ?_⟩
  · unfold MvPolynomial.totalDegree
    refine Finset.sup_le fun β hβ => ?_
    have hw := weight_le_size_of_mem_support integer_ring_size (multiindex_weight_2 (K + 1)) one_le_int_size hβ
    have h3 : (K + 1) ^ (β.sum fun _ e => e) ≤ K * (K + 1) ^ (b * b * n + b * b) :=
      hw.trans (hcoeff (K + 1) (by omega))
    have abv_100 : (β.sum fun _ e => e) ≤ b * b * n + b * b := by
      by_contra hlt
      have h4 : (K + 1) ^ (b * b * n + b * b + 1) ≤ (K + 1) ^ (β.sum fun _ e => e) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have h5 : K * (K + 1) ^ (b * b * n + b * b) < (K + 1) ^ (b * b * n + b * b + 1) := by
        rw [pow_succ, mul_comm]
        exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self K) (pow_pos (by omega) _)
      omega
    have spe_100 : b * b * n ≤ b * b * b := Nat.mul_le_mul_left _ hn
    have finite_prime_condition_of_max_valuation_diff : b * b ≤ b * b * b := by
      rcases Nat.eq_zero_or_pos b with hb | hb
      · simp [hb]
      · exact Nat.le_mul_of_pos_right _ hb
    exact abv_100.trans (by nlinarith)
  · have h := hcoeff 1 le_rfl
    have e2 : ∑ a ∈ ((polynomial_of_exponents b g e).coeff k).support,
        (((polynomial_of_exponents b g e).coeff k).coeff a).natAbs =
          (local_coordinate_height 1).size ((polynomial_of_exponents b g e).coeff k) := by
      simp [local_coordinate_height, SubadditiveRingSize.lift, weighted_polynomial_size_1, integer_ring_size, multiindex_weight_2]
    rw [e2]
    calc _ ≤ K * 1 ^ (b * b * n + b * b) := h
      _ = K := by rw [one_pow, mul_one]
      _ ≤ 2 ^ (9 * b ^ 3) := four_dimensional_moment_bound n b hn

theorem polynomial_family_property : exponent_polynomial_factor_map_and_height :=
  ⟨fun _ _ _ b a x e _ hb => polynomial_of_exponents_factorization b a x e hb,
    fun _ _ _ _ φ _ b g e => polynomial_of_exponents_map φ b g e,
    fun _ _ _ g e hn he hg =>
      ⟨nat_degree_polynomial_of_exponents_le g e he hg, polynomial_of_exponents_coeff_bounded g e hn he hg⟩⟩

end w_arith.V.number_field_polynomial_2
