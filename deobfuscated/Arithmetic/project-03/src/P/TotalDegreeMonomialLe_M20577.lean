module
public import P.PolynomialDegreeCondition_M07693

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

variable {ι : Type} {R : Type} [CommRing R]

private def bounded_polynomial_reduction (y : ι) (a G : MvPolynomial ι R) (d k B : ℕ) (V : Finset ι)
    (q : MvPolynomial ι R) : Prop :=
  ∃ Q r : MvPolynomial ι R, a ^ k * q = Q * G + r ∧ r.degreeOf y < d ∧
    Q.totalDegree ≤ B ∧ r.totalDegree ≤ B ∧ Q.vars ⊆ V ∧ r.vars ⊆ V

private theorem degree_eq_sum_2 (m : ι →₀ ℕ) : m.degree = m.sum fun _ e => e := rfl

private theorem bounded_reduction_zero {y : ι} {a G : MvPolynomial ι R} {d k B : ℕ}
    {V : Finset ι} (hd : 0 < d) : bounded_polynomial_reduction y a G d k B V 0 :=
  ⟨0, 0, by simp, by simpa using hd, by simp, by simp, by simp, by simp⟩

private theorem bounded_polynomial_reduction.add {y : ι} {a G : MvPolynomial ι R} {d k B : ℕ}
    {V : Finset ι} {p q : MvPolynomial ι R} (hp : bounded_polynomial_reduction y a G d k B V p)
    (hq : bounded_polynomial_reduction y a G d k B V q) :
    bounded_polynomial_reduction y a G d k B V (p + q) := by
  classical
  obtain ⟨Q₁, r₁, e₁, h₁, hQ₁, hr₁, h_arg_8772, h_arg_5836⟩ := hp
  obtain ⟨Q₂, r₂, e₂, h₂, hQ₂, hr₂, h_arg_4998, h_arg_1617⟩ := hq
  refine ⟨Q₁ + Q₂, r₁ + r₂, by rw [mul_add, e₁, e₂]; ring, ?_, ?_, ?_, ?_, ?_⟩
  · exact (degreeOf_add_le y r₁ r₂).trans_lt (max_lt h₁ h₂)
  · exact (totalDegree_add Q₁ Q₂).trans (max_le hQ₁ hQ₂)
  · exact (totalDegree_add r₁ r₂).trans (max_le hr₁ hr₂)
  · exact (vars_add_subset Q₁ Q₂).trans (Finset.union_subset h_arg_8772 h_arg_4998)
  · exact (vars_add_subset r₁ r₂).trans (Finset.union_subset h_arg_5836 h_arg_1617)

private theorem bounded_reduction_of_monomials {y : ι} {a G : MvPolynomial ι R} {d k B : ℕ}
    {V : Finset ι} (hd : 0 < d) (q : MvPolynomial ι R)
    (h : ∀ m ∈ q.support, bounded_polynomial_reduction y a G d k B V (monomial m (q.coeff m))) :
    bounded_polynomial_reduction y a G d k B V q := by
  rw [← support_sum_monomial_coeff q]
  exact Finset.sum_induction _ (bounded_polynomial_reduction y a G d k B V)
    (fun _ _ => bounded_polynomial_reduction.add) (bounded_reduction_zero hd) h

private theorem degree_of_pow_eq_zero_of_not_mem_vars {y : ι} {a : MvPolynomial ι R}
    (ha : ∀ v ∈ a.vars, v ≠ y) (k : ℕ) : (a ^ k).degreeOf y = 0 := by
  by_contra h
  exact ha y (vars_pow a k (mem_vars_iff_degreeOf_ne_zero.mpr h)) rfl

private theorem vars_monomial_subset_support (m : ι →₀ ℕ) (c : R) :
    (monomial m c).vars ⊆ m.support := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [vars_monomial hc]

private theorem degree_of_monomial_le (y : ι) (m : ι →₀ ℕ) (c : R) :
    (monomial m c).degreeOf y ≤ m y := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [degreeOf_monomial_eq _ _ hc]

private theorem total_degree_monomial_le_1 (m : ι →₀ ℕ) (c : R) :
    (monomial m c).totalDegree ≤ m.degree :=
  (totalDegree_monomial_le m c).trans_eq rfl

private theorem bounded_reduction_of_low_degree_monomial {y : ι} {a G : MvPolynomial ι R}
    {d k B s : ℕ} {V : Finset ι} (ha : ∀ v ∈ a.vars, v ≠ y) (is_unit_of_invertible_change : a.totalDegree ≤ s)
    (h_subset_92 : a.vars ⊆ V) (m : ι →₀ ℕ) (c : R) (hm : m y < d) (hB : m.degree + k * s ≤ B)
    (h_subset_68 : m.support ⊆ V) : bounded_polynomial_reduction y a G d k B V (monomial m c) := by
  classical
  refine ⟨0, a ^ k * monomial m c, by ring, ?_, by simp, ?_, by simp, ?_⟩
  · have h₁ := degreeOf_mul_le y (a ^ k) (monomial m c)
    have h₂ := degree_of_monomial_le y m c
    rw [degree_of_pow_eq_zero_of_not_mem_vars ha] at h₁
    omega
  · have h₁ := totalDegree_mul (a ^ k) (monomial m c)
    have h₂ := (totalDegree_pow a k).trans (Nat.mul_le_mul_left k is_unit_of_invertible_change)
    have h₃ := total_degree_monomial_le_1 m c
    omega
  · exact (vars_mul _ _).trans (Finset.union_subset ((vars_pow a k).trans h_subset_92)
      ((vars_monomial_subset_support m c).trans h_subset_68))

private theorem bounded_reduction_induction_step {y : ι}
    {a R₀ : MvPolynomial ι R} {d k B s : ℕ} {V : Finset ι} (is_unit_of_invertible_change : a.totalDegree ≤ s)
    (h_subset_92 : a.vars ⊆ V) (hR : R₀.degreeOf y < d) (hRs : R₀.totalDegree ≤ s)
    (h_subset_63 : R₀.vars ⊆ V)
    (ih : ∀ q : MvPolynomial ι R, q.degreeOf y < d + k → q.totalDegree + k * s ≤ B →
      q.vars ⊆ V → bounded_polynomial_reduction y a (a * X y ^ d + R₀) d k B V q)
    (m : ι →₀ ℕ) (c : R) (hdm : d ≤ m y) (hm : m y < d + (k + 1))
    (hB : m.degree + (k + 1) * s ≤ B) (h_subset_68 : m.support ⊆ V) :
    bounded_polynomial_reduction y a (a * X y ^ d + R₀) d (k + 1) B V (monomial m c) := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, m = n + Finsupp.single y d :=
    ⟨m - Finsupp.single y d, (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hdm)).symm⟩
  have hy : (n + Finsupp.single y d) y = n y + d := by simp
  have exists_weighted_homogeneous_monic_relation : (n + Finsupp.single y d).degree = n.degree + d := by simp
  rw [hy] at hm
  rw [exists_weighted_homogeneous_monic_relation] at hB
  have h_subset_126 : n.support ⊆ V := fun i hi => h_subset_68 (by
    simp only [Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply] at hi ⊢
    omega)
  have galois_compatibility_of_surjective_hom : (k + 1) * s = k * s + s := add_one_mul k s
  have hsplit : monomial (n + Finsupp.single y d) c = monomial n c * X y ^ d := by
    rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one]
  have hneg : monomial n (-c) = -monomial n c := map_neg _ c
  obtain ⟨Q, r, e, hr, hQ, h_loc_7462, h_loc_2068, vr⟩ := ih (monomial n (-c) * R₀) (by
      have h₁ := degreeOf_mul_le y (monomial n (-c)) R₀
      have h₂ := degree_of_monomial_le y n (-c)
      omega) (by
      have h₁ := totalDegree_mul (monomial n (-c)) R₀
      have h₂ := total_degree_monomial_le_1 n (-c)
      omega)
    ((vars_mul _ _).trans (Finset.union_subset
      ((vars_monomial_subset_support n _).trans h_subset_126) h_subset_63))
  refine ⟨a ^ k * monomial n c + Q, r, ?_, hr, ?_, h_loc_7462, ?_, vr⟩
  · rw [hsplit]
    rw [hneg] at e
    linear_combination e
  · have h₁ := totalDegree_add (a ^ k * monomial n c) Q
    have h₂ := totalDegree_mul (a ^ k) (monomial n c)
    have h₃ := (totalDegree_pow a k).trans (Nat.mul_le_mul_left k is_unit_of_invertible_change)
    have h₄ := total_degree_monomial_le_1 n c
    omega
  · exact (vars_add_subset _ _).trans (Finset.union_subset ((vars_mul _ _).trans
      (Finset.union_subset ((vars_pow a k).trans h_subset_92)
        ((vars_monomial_subset_support n c).trans h_subset_126))) h_loc_2068)

private theorem bounded_polynomial_reduction_1 {y : ι} {a R₀ : MvPolynomial ι R} {d s : ℕ}
    {V : Finset ι} (hd : 0 < d) (ha : ∀ v ∈ a.vars, v ≠ y) (is_unit_of_invertible_change : a.totalDegree ≤ s)
    (h_subset_92 : a.vars ⊆ V) (hR : R₀.degreeOf y < d) (hRs : R₀.totalDegree ≤ s)
    (h_subset_63 : R₀.vars ⊆ V) (k B : ℕ) (q : MvPolynomial ι R) (hq : q.degreeOf y < d + k)
    (hB : q.totalDegree + k * s ≤ B) (hV : q.vars ⊆ V) :
    bounded_polynomial_reduction y a (a * X y ^ d + R₀) d k B V q := by
  induction k generalizing q with
  | zero => exact ⟨0, q, by simp, by simpa using hq, by simp, by simpa using hB, by simp, hV⟩
  | succ k ih =>
    refine bounded_reduction_of_monomials hd q fun m hm => ?_
    have h_loc_12911 : m y < d + (k + 1) := (monomial_le_degreeOf y hm).trans_lt hq
    have h_le_2241 : m.degree + (k + 1) * s ≤ B := by
      have := le_totalDegree hm
      rw [← degree_eq_sum_2] at this
      omega
    have h_subset_68 : m.support ⊆ V := fun i hi => hV ((mem_vars_iff_mem_support i).mpr ⟨m, hm, hi⟩)
    rcases lt_or_ge (m y) d with h | h
    · exact bounded_reduction_of_low_degree_monomial ha is_unit_of_invertible_change h_subset_92 m _ h h_le_2241 h_subset_68
    · exact bounded_reduction_induction_step is_unit_of_invertible_change h_subset_92 hR hRs h_subset_63 ih m _ h h_loc_12911 h_le_2241 h_subset_68

theorem polynomial_coefficient_bound_holds : polynomial_coefficient_bound_4 := by
  intro ι _ R _ y a R₀ d s hR ha is_unit_of_invertible_change h_le_3485 q
  have hd : 0 < d := (Nat.zero_le _).trans_lt hR
  by_cases ha0 : a = 0
  · exact ⟨0, 0, by simp [ha0], by simpa using hd, by simp, by simp, by simp, by simp⟩
  have hcoeff : ∀ n : ι →₀ ℕ, (a * X y ^ d + R₀).coeff n =
      (if Finsupp.single y d ≤ n then a.coeff (n - Finsupp.single y d) else 0) +
        R₀.coeff n := by
    intro n
    have hsum : (a * X y ^ d + R₀).coeff n = (a * X y ^ d).coeff n + R₀.coeff n := by simp
    rw [hsum, X_pow_eq_monomial, coeff_mul_monomial']
    split_ifs <;> simp
  have h_subset_90 : R₀.support ⊆ (a * X y ^ d + R₀).support := by
    intro n hn
    have hny := (monomial_le_degreeOf y hn).trans_lt hR
    have hle : ¬ Finsupp.single y d ≤ n := fun h => by
      have := Finsupp.single_le_iff.mp h
      omega
    rw [mem_support_iff] at hn ⊢
    rw [hcoeff]
    simpa [hle] using hn
  have haG : ∀ n ∈ a.support, n + Finsupp.single y d ∈ (a * X y ^ d + R₀).support := by
    intro n hn
    have hlo_118 : R₀.coeff (n + Finsupp.single y d) = 0 :=
      notMem_support_iff.mp (notMem_support_of_degreeOf_lt y (by simp; omega))
    rw [mem_support_iff] at hn ⊢
    rw [hcoeff, hlo_118, add_zero, ite_eq_left_of_eq_true _ _ (eq_true le_add_self),
      add_tsub_cancel_right]
    exact hn
  have h_subset_92 : a.vars ⊆ (a * X y ^ d + R₀).vars := by
    intro i hi
    obtain ⟨n, hn, combine_arithmetic_bounds⟩ := (mem_vars_iff_mem_support i).mp hi
    refine (mem_vars_iff_mem_support i).mpr ⟨_, haG n hn, ?_⟩
    simp only [Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply] at combine_arithmetic_bounds ⊢
    omega
  have h_subset_63 : R₀.vars ⊆ (a * X y ^ d + R₀).vars := by
    intro i hi
    obtain ⟨n, hn, combine_arithmetic_bounds⟩ := (mem_vars_iff_mem_support i).mp hi
    exact (mem_vars_iff_mem_support i).mpr ⟨n, h_subset_90 hn, combine_arithmetic_bounds⟩
  have hRs : R₀.totalDegree ≤ s := (totalDegree_le_of_support_subset h_subset_90).trans h_le_3485
  have hq : q.degreeOf y < d + (q.totalDegree + 1) := by
    have : q.degreeOf y ≤ q.totalDegree := degreeOf_le_iff.mpr fun m hm =>
      (Finsupp.le_degree y m).trans ((degree_eq_sum_2 m).trans_le (le_totalDegree hm))
    omega
  have hB : q.totalDegree + (q.totalDegree + 1) * s ≤ (q.totalDegree + 1) * (s + 1) := by
    rw [Nat.mul_succ]
    omega
  obtain ⟨Q, r, e, hr, hQ, h_loc_7462, h_loc_2068, vr⟩ := bounded_polynomial_reduction_1
    (V := q.vars ∪ (a * X y ^ d + R₀).vars) hd ha is_unit_of_invertible_change
    (h_subset_92.trans Finset.subset_union_right) hR hRs (h_subset_63.trans Finset.subset_union_right)
    (q.totalDegree + 1) _ q hq hB Finset.subset_union_left
  exact ⟨Q, r, e, hr, hQ, h_loc_7462, fun v wed_100 => Finset.mem_union.mp (h_loc_2068 wed_100),
    fun v wed_100 => Finset.mem_union.mp (vr wed_100)⟩

end w_arith.AbelianHeights_1
