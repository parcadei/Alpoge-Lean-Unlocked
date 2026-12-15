module
public import P.PolynomialDegreeCondition_M07693

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

variable {ι : Type} {R : Type} [CommRing R] {X' : Finset ι}
  {δ : MvPolynomial ι R} {h : ι → MvPolynomial ι R} {s : ℕ}

private def polynomial_derivation_bound (X' : Finset ι) (δ : MvPolynomial ι R) (h : ι → MvPolynomial ι R)
    (s k : ℕ) (p : MvPolynomial ι R) : Prop :=
  p.totalDegree ≤ k ∧ ∃ (q₁ : MvPolynomial ι R) (e : ι → MvPolynomial ι R),
    (∀ v ∈ q₁.vars, v ∉ X') ∧ q₁.totalDegree ≤ k * (s + 1) ∧
      (∀ x, (e x).totalDegree ≤ k * (s + 1)) ∧
      δ ^ k * p - q₁ = ∑ x ∈ X', e x * (δ * X x - h x)

private lemma total_degree_x_le_one (i : ι) : (X i : MvPolynomial ι R).totalDegree ≤ 1 :=
  calc (X i : MvPolynomial ι R).totalDegree
      = (monomial (Finsupp.single i 1) (1 : R)).totalDegree := rfl
    _ ≤ (Finsupp.single i 1).sum fun _ e => e := totalDegree_monomial_le _ _
    _ = 1 := by simp [Finsupp.sum_single_index]

private lemma eq_of_mem_vars_variable {i v : ι} (wed_100 : v ∈ (X i : MvPolynomial ι R).vars) : v = i := by
  classical
  rw [vars_def, Multiset.mem_toFinset] at wed_100
  exact Multiset.mem_singleton.mp (Multiset.mem_of_le (degrees_X' i) wed_100)

private lemma polynomial_bound_const (hδ : ∀ v ∈ δ.vars, v ∉ X') (h_mem_15 : δ.totalDegree ≤ s) (c : R)
    (k : ℕ) : polynomial_derivation_bound X' δ h s k (C c) := by
  classical
  refine ⟨by simp [totalDegree_C], δ ^ k * C c, 0, ?_, ?_, fun x => by simp, by simp⟩
  · intro v wed_100
    have hv' := vars_mul (δ ^ k) (C c) wed_100
    rw [vars_C, Finset.union_empty] at hv'
    exact hδ v (vars_pow δ k hv')
  · calc (δ ^ k * C c).totalDegree ≤ (δ ^ k).totalDegree + (C c).totalDegree :=
          totalDegree_mul _ _
      _ ≤ k * s + 0 := by
          rw [totalDegree_C]
          exact Nat.add_le_add_right ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ h_mem_15)) _
      _ ≤ k * (s + 1) := by nlinarith

private lemma substitution_bound_variable (hδ : ∀ v ∈ δ.vars, v ∉ X')
    (hh : ∀ x ∈ X', ∀ v ∈ (h x).vars, v ∉ X') (h_loc_3445 : ∀ x ∈ X', (h x).totalDegree ≤ s)
    (h_mem_15 : δ.totalDegree ≤ s) (i : ι) : polynomial_derivation_bound X' δ h s 1 (X i) := by
  classical
  refine ⟨total_degree_x_le_one i, ?_⟩
  by_cases hi : i ∈ X'
  · refine ⟨h i, fun x => if x = i then 1 else 0, hh i hi, by linarith [h_loc_3445 i hi], ?_, ?_⟩
    · intro x
      beta_reduce
      split_ifs <;> simp
    · simp [Finset.sum_ite_eq', hi]
  · refine ⟨δ * X i, 0, ?_, ?_, fun x => by simp, by simp⟩
    · intro v wed_100
      rcases Finset.mem_union.mp (vars_mul _ _ wed_100) with wed_100 | wed_100
      · exact hδ v wed_100
      · rw [eq_of_mem_vars_variable wed_100]
        exact hi
    · calc (δ * X i).totalDegree ≤ δ.totalDegree + (X i).totalDegree := totalDegree_mul _ _
        _ ≤ 1 * (s + 1) := by linarith [total_degree_x_le_one (R := R) i]

private lemma substitution_bound_zero (k : ℕ) : polynomial_derivation_bound X' δ h s k 0 :=
  ⟨by simp, 0, 0, by simp, by simp, fun x => by simp, by simp⟩

private lemma substitution_bound_add {k : ℕ} {p p' : MvPolynomial ι R}
    (hp : polynomial_derivation_bound X' δ h s k p) (hp' : polynomial_derivation_bound X' δ h s k p') :
    polynomial_derivation_bound X' δ h s k (p + p') := by
  classical
  obtain ⟨hpk, q₁, e, wed_100, hq, he, heq⟩ := hp
  obtain ⟨h_loc_19243, q₁', e', hv', hq', lie_bracket_eq_zero_of_ne, heq'⟩ := hp'
  refine ⟨(totalDegree_add p p').trans (max_le hpk h_loc_19243), q₁ + q₁', fun x => e x + e' x, ?_,
    (totalDegree_add _ _).trans (max_le hq hq'),
    fun x => (totalDegree_add _ _).trans (max_le (he x) (lie_bracket_eq_zero_of_ne x)), ?_⟩
  · intro v hv''
    rcases Finset.mem_union.mp (vars_add_subset _ _ hv'') with hv'' | hv''
    exacts [wed_100 v hv'', hv' v hv'']
  · beta_reduce
    simp only [add_mul, Finset.sum_add_distrib, ← heq, ← heq']
    ring

private lemma polynomial_derivation_bound_mul (h_mem_15 : δ.totalDegree ≤ s) {k l : ℕ} {p p' : MvPolynomial ι R}
    (hp : polynomial_derivation_bound X' δ h s k p) (hp' : polynomial_derivation_bound X' δ h s l p') :
    polynomial_derivation_bound X' δ h s (k + l) (p * p') := by
  classical
  obtain ⟨hpk, q₁, e, wed_100, hq, he, heq⟩ := hp
  obtain ⟨mat_106, q₁', e', hv', hq', lie_bracket_eq_zero_of_ne, heq'⟩ := hp'
  have hB : (δ ^ l * p').totalDegree ≤ l * s + l :=
    (totalDegree_mul _ _).trans
      (add_le_add ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ h_mem_15)) mat_106)
  refine ⟨(totalDegree_mul p p').trans (add_le_add hpk mat_106), q₁ * q₁',
    fun x => e x * (δ ^ l * p') + q₁ * e' x, ?_, ?_, ?_, ?_⟩
  · intro v hv''
    rcases Finset.mem_union.mp (vars_mul _ _ hv'') with hv'' | hv''
    exacts [wed_100 v hv'', hv' v hv'']
  · calc (q₁ * q₁').totalDegree ≤ q₁.totalDegree + q₁'.totalDegree := totalDegree_mul _ _
      _ ≤ (k + l) * (s + 1) := by nlinarith
  · intro x
    beta_reduce
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · calc (e x * (δ ^ l * p')).totalDegree
          ≤ (e x).totalDegree + (δ ^ l * p').totalDegree := totalDegree_mul _ _
        _ ≤ (k + l) * (s + 1) := by nlinarith [he x]
    · calc (q₁ * e' x).totalDegree ≤ q₁.totalDegree + (e' x).totalDegree := totalDegree_mul _ _
        _ ≤ (k + l) * (s + 1) := by nlinarith [lie_bracket_eq_zero_of_ne x]
  · beta_reduce
    have hsplit : ∑ x ∈ X', (e x * (δ ^ l * p') + q₁ * e' x) * (δ * X x - h x) =
        (∑ x ∈ X', e x * (δ * X x - h x)) * (δ ^ l * p') +
          q₁ * ∑ x ∈ X', e' x * (δ * X x - h x) := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [hsplit, ← heq, ← heq']
    ring

private lemma substitution_bound_variable_pow (hδ : ∀ v ∈ δ.vars, v ∉ X')
    (hh : ∀ x ∈ X', ∀ v ∈ (h x).vars, v ∉ X') (h_loc_3445 : ∀ x ∈ X', (h x).totalDegree ≤ s)
    (h_mem_15 : δ.totalDegree ≤ s) (i : ι) (n : ℕ) : polynomial_derivation_bound X' δ h s n (X i ^ n) := by
  induction n with
  | zero => simpa using polynomial_bound_const (h := h) hδ h_mem_15 (1 : R) 0
  | succ n ih =>
    rw [pow_succ]
    exact polynomial_derivation_bound_mul h_mem_15 ih (substitution_bound_variable hδ hh h_loc_3445 h_mem_15 i)

private lemma substitution_bound_product (hδ : ∀ v ∈ δ.vars, v ∉ X')
    (hh : ∀ x ∈ X', ∀ v ∈ (h x).vars, v ∉ X') (h_loc_3445 : ∀ x ∈ X', (h x).totalDegree ≤ s)
    (h_mem_15 : δ.totalDegree ≤ s) (n : ι → ℕ) (S : Finset ι) :
    polynomial_derivation_bound X' δ h s (∑ i ∈ S, n i) (∏ i ∈ S, X i ^ n i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using polynomial_bound_const (h := h) hδ h_mem_15 (1 : R) 0
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact polynomial_derivation_bound_mul h_mem_15 (substitution_bound_variable_pow hδ hh h_loc_3445 h_mem_15 i (n i)) ih

private lemma substitution_bound_monomial (hδ : ∀ v ∈ δ.vars, v ∉ X')
    (hh : ∀ x ∈ X', ∀ v ∈ (h x).vars, v ∉ X') (h_loc_3445 : ∀ x ∈ X', (h x).totalDegree ≤ s)
    (h_mem_15 : δ.totalDegree ≤ s) {m : ℕ} (a : ι →₀ ℕ) (c : R)
    (ha : (a.sum fun _ e => e) ≤ m) : polynomial_derivation_bound X' δ h s m (monomial a c) := by
  have hD : ∑ i ∈ a.support, a i ≤ m := ha
  have hmul := polynomial_derivation_bound_mul h_mem_15 (polynomial_bound_const hδ h_mem_15 c (m - ∑ i ∈ a.support, a i))
    (substitution_bound_product hδ hh h_loc_3445 h_mem_15 a a.support)
  rw [Nat.sub_add_cancel hD] at hmul
  rw [monomial_eq]
  exact hmul

theorem polynomial_relation_condition_holds_2 : polynomial_degree_condition_18 := by
  intro ι _ R _ X' δ h s hδ hh h_mem_15 h_loc_3445 q
  have key : polynomial_derivation_bound X' δ h s q.totalDegree (∑ v ∈ q.support, monomial v (q.coeff v)) :=
    Finset.sum_induction _ (polynomial_derivation_bound X' δ h s q.totalDegree)
      (fun _ _ => substitution_bound_add) (substitution_bound_zero _)
      fun v wed_100 => substitution_bound_monomial hδ hh h_loc_3445 h_mem_15 v _ (le_totalDegree wed_100)
  rw [← q.as_sum] at key
  obtain ⟨-, q₁, e, wed_100, hq, he, heq⟩ := key
  exact ⟨q₁, e, wed_100, hq, fun x => (he x).trans (Nat.mul_le_mul_right _ (Nat.le_succ _)), heq⟩

end w_arith.AbelianHeights_1
