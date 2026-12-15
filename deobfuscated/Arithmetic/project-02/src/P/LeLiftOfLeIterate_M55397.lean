module
public import P.BoundedIntegralPolynomialData_M76093
public import P.BombieriLangHeightConjectureHolds_M88644

@[expose] public section

noncomputable section
namespace w_arith.scalar_extension_condition_1.EffectiveForm_1
open MvPolynomial w_arith.V.EffectiveForm_1

section Taylor

variable {R : Type*} [CommRing R]

private def polynomial_increment (f : Polynomial R) (a e : R) : R :=
  f.eval (a + e) - f.eval a - f.derivative.eval a * e

private theorem taylor_remainder_sub_factorization (f : Polynomial R) (a e e' : R) :
    ∃ t : R, polynomial_increment f a e - polynomial_increment f a e' =
      (e - e') * (f.derivative.eval (a + e') - f.derivative.eval a + t * (e - e')) := by
  obtain ⟨t, ht⟩ := f.binomExpansion (a + e') (e - e')
  refine ⟨t, ?_⟩
  rw [show a + e' + (e - e') = a + e by ring] at ht
  unfold polynomial_increment
  linear_combination ht

private theorem polynomial_difference_mem_ideal_mul (f : Polynomial R) (a : R) {I J : Ideal R} {e e' : R}
    (lie_bracket_eq_zero_of_ne : e' ∈ I) (blo_104 : e - e' ∈ J) (hI : e - e' ∈ I) :
    polynomial_increment f a e - polynomial_increment f a e' ∈ J * I := by
  obtain ⟨t, ht⟩ := taylor_remainder_sub_factorization f a e e'
  rw [ht]
  refine Ideal.mul_mem_mul blo_104 (I.add_mem ?_ (I.mul_mem_left _ hI))
  obtain ⟨c, hc⟩ := Polynomial.sub_dvd_eval_sub (a + e') a f.derivative
  rw [hc, add_sub_cancel_left]
  exact I.mul_mem_right _ lie_bracket_eq_zero_of_ne

private theorem taylor_remainder_mem_ideal (f : Polynomial R) (a : R) {I : Ideal R} {e : R} (he : e ∈ I) :
    polynomial_increment f a e ∈ I := by
  have h := polynomial_difference_mem_ideal_mul f a (J := I) (zero_mem I) (by rwa [sub_zero]) (by rwa [sub_zero])
  have h0 : polynomial_increment f a 0 = 0 := by simp [polynomial_increment]
  rw [h0, sub_zero] at h
  exact Ideal.mul_le_left h

private theorem taylor_remainder_eq_sum (f : Polynomial R) (a e : R) :
    polynomial_increment f a e =
      ∑ n ∈ Finset.range f.natDegree, (Polynomial.taylor a f).coeff (n + 2) * e ^ (n + 2) := by
  have h := Polynomial.eval_eq_sum_range' (p := Polynomial.taylor a f) (n := f.natDegree + 2)
    (by rw [Polynomial.natDegree_taylor]; omega) e
  rw [Polynomial.taylor_eval, Finset.sum_range_succ', Finset.sum_range_succ',
    Polynomial.taylor_coeff_zero, Polynomial.taylor_coeff_one, add_comm e a] at h
  rw [polynomial_increment, h]
  simp only [pow_zero, pow_one, mul_one, zero_add]
  ring

private def iterate_witt_step (f : Polynomial R) (a w y : R) : ℕ → R
  | 0 => 0
  | k + 1 => -(w * (y + polynomial_increment f a (iterate_witt_step f a w y k)))

variable (f : Polynomial R) (a w y : R) {I : Ideal R}

private theorem iterate_witt_step_mem (hy : y ∈ I) (k : ℕ) : iterate_witt_step f a w y k ∈ I := by
  induction k with
  | zero => exact zero_mem I
  | succ k ih => exact neg_mem (I.mul_mem_left _ (add_mem hy (taylor_remainder_mem_ideal f a ih)))

private theorem witt_step_sub_mem_pow (hy : y ∈ I) (k : ℕ) :
    iterate_witt_step f a w y (k + 1) - iterate_witt_step f a w y k ∈ I ^ (k + 1) := by
  induction k with
  | zero =>
    rw [zero_add, pow_one]
    exact sub_mem (iterate_witt_step_mem f a w y hy 1) (iterate_witt_step_mem f a w y hy 0)
  | succ k ih =>
    have hQ := polynomial_difference_mem_ideal_mul f a (iterate_witt_step_mem f a w y hy k) ih
      (sub_mem (iterate_witt_step_mem f a w y hy (k + 1)) (iterate_witt_step_mem f a w y hy k))
    have h2 : iterate_witt_step f a w y (k + 2) =
        -(w * (y + polynomial_increment f a (iterate_witt_step f a w y (k + 1)))) := rfl
    have h1 : iterate_witt_step f a w y (k + 1) = -(w * (y + polynomial_increment f a (iterate_witt_step f a w y k))) :=
      rfl
    have key : iterate_witt_step f a w y (k + 2) - iterate_witt_step f a w y (k + 1) =
        -w * (polynomial_increment f a (iterate_witt_step f a w y (k + 1)) -
          polynomial_increment f a (iterate_witt_step f a w y k)) := by
      linear_combination h2 - h1
    rw [key, pow_succ]
    exact Ideal.mul_mem_left _ _ hQ

private theorem witt_step_error_mem_sup (hy : y ∈ I) (m : ℕ) :
    f.eval (a + iterate_witt_step f a w y (m + 1)) - f.eval a + y ∈
      I ^ (m + 1) ⊔ Ideal.span {f.derivative.eval a * w - 1} := by
  have hQ := polynomial_difference_mem_ideal_mul f a (iterate_witt_step_mem f a w y hy m)
    (witt_step_sub_mem_pow f a w y hy m)
    (sub_mem (iterate_witt_step_mem f a w y hy (m + 1)) (iterate_witt_step_mem f a w y hy m))
  have key : ∀ e e' : R, e' = -(w * (y + polynomial_increment f a e)) →
      f.eval (a + e') - f.eval a + y = (polynomial_increment f a e' - polynomial_increment f a e) +
        (f.derivative.eval a * w - 1) * -(y + polynomial_increment f a e) := by
    intro e e' lie_bracket_eq_zero_of_ne
    unfold polynomial_increment at lie_bracket_eq_zero_of_ne ⊢
    linear_combination f.derivative.eval a * lie_bracket_eq_zero_of_ne
  rw [key (iterate_witt_step f a w y m) (iterate_witt_step f a w y (m + 1)) rfl]
  refine add_mem (Ideal.mem_sup_left ((Ideal.mul_le_left : I ^ (m + 1) * I ≤ I ^ (m + 1)) hQ))
    (Ideal.mem_sup_right ?_)
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self (f.derivative.eval a * w - 1))

end Taylor

section Weight

open scoped Pointwise

variable {ι κ : Type} [Fintype κ]

private def weighted_exponent_set (c : ℕ) (a b : ℤ) : Set (ι ⊕ Option κ →₀ ℕ) :=
  {m | (m (.inr none) : ℤ) + a ≤ 2 * ∑ i, (m (.inr (some i)) : ℤ) ∧
    (m.degree : ℤ) + b ≤ 2 * c * ∑ i, (m (.inr (some i)) : ℤ)}

private theorem weighted_exponent_set_add (c : ℕ) (a b a' b' : ℤ) :
    weighted_exponent_set (ι := ι) (κ := κ) c a b + weighted_exponent_set (ι := ι) (κ := κ) c a' b' ⊆
      weighted_exponent_set c (a + a') (b + b') := by
  rintro _ ⟨m, hm, m', hm', rfl⟩
  simp only [weighted_exponent_set, Set.mem_ofPred_eq, Finsupp.coe_add, Pi.add_apply, map_add, Nat.cast_add,
    Finset.sum_add_distrib] at hm hm' ⊢
  constructor <;> linarith [hm.1, hm.2, hm'.1, hm'.2]

private theorem weighted_exponent_set_antitone {c : ℕ} {a b a' b' : ℤ} (ha : a' ≤ a) (hb : b' ≤ b) :
    weighted_exponent_set (ι := ι) (κ := κ) c a b ⊆ weighted_exponent_set (ι := ι) (κ := κ) c a' b' :=
  fun _ hm => ⟨by linarith [hm.1], by linarith [hm.2]⟩

variable {c : ℕ}

private theorem restrict_support_weighted_mono {a b a' b' : ℤ} (ha : a' ≤ a) (hb : b' ≤ b)
    {P : MvPolynomial (ι ⊕ Option κ) ℤ} (hP : P ∈ restrictSupport ℤ (weighted_exponent_set c a b)) :
    P ∈ restrictSupport ℤ (weighted_exponent_set c a' b') :=
  restrictSupport_mono ℤ (weighted_exponent_set_antitone ha hb) hP

private theorem restrict_support_mul {a b a' b' : ℤ} {P Q : MvPolynomial (ι ⊕ Option κ) ℤ}
    (hP : P ∈ restrictSupport ℤ (weighted_exponent_set c a b))
    (hQ : Q ∈ restrictSupport ℤ (weighted_exponent_set c a' b')) :
    P * Q ∈ restrictSupport ℤ (weighted_exponent_set c (a + a') (b + b')) := by
  refine restrictSupport_mono ℤ (weighted_exponent_set_add c a b a' b') ?_
  rw [restrictSupport_add]
  exact Submodule.mul_mem_mul hP hQ

private theorem monomial_mem_restrict_support_1 {a b : ℤ} {m : ι ⊕ Option κ →₀ ℕ} (hm : m ∈ weighted_exponent_set c a b) :
    monomial m (1 : ℤ) ∈ restrictSupport ℤ (weighted_exponent_set c a b) :=
  (monomial_mem_restrictSupport ℤ).2 (Or.inl hm)

private theorem one_mem_weighted_support : (1 : MvPolynomial (ι ⊕ Option κ) ℤ) ∈
    restrictSupport ℤ (weighted_exponent_set c 0 0) :=
  monomial_mem_restrict_support_1 (by simp [weighted_exponent_set])

private theorem pow_mem_weighted_support {a b : ℤ} {P : MvPolynomial (ι ⊕ Option κ) ℤ}
    (hP : P ∈ restrictSupport ℤ (weighted_exponent_set c a b)) (n : ℕ) :
    P ^ n ∈ restrictSupport ℤ (weighted_exponent_set c (n * a) (n * b)) := by
  induction n with
  | zero => simpa using one_mem_weighted_support
  | succ n ih =>
    rw [pow_succ]
    convert restrict_support_mul ih hP using 3 <;> push_cast <;> ring

private theorem prod_mem_weighted_support {β : Type} {d : ℕ} (s : Finset β)
    (f : β → MvPolynomial (ι ⊕ Option κ) ℤ)
    (hf : ∀ i ∈ s, f i ∈ restrictSupport ℤ (weighted_exponent_set c 0 (-d))) :
    ∏ i ∈ s, f i ∈ restrictSupport ℤ (weighted_exponent_set c 0 (-(s.card * d : ℕ))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_weighted_support
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    convert restrict_support_mul (hf i (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)) using 3 <;> push_cast
    ring

private theorem right_some_var_mem_weighted_support (i : κ) : (X (.inr (some i)) : MvPolynomial (ι ⊕ Option κ) ℤ) ∈
    restrictSupport ℤ (weighted_exponent_set c 2 (2 * c - 1)) := by
  classical
  refine monomial_mem_restrict_support_1 ?_
  simp [weighted_exponent_set, Finsupp.single_apply]

private theorem right_none_var_mem_weighted_support : (X (.inr none) : MvPolynomial (ι ⊕ Option κ) ℤ) ∈
    restrictSupport ℤ (weighted_exponent_set c (-1) (-1)) := by
  classical
  refine monomial_mem_restrict_support_1 ?_
  simp [weighted_exponent_set]

private theorem left_var_mem_weighted_support (l : ι) : (X (.inl l) : MvPolynomial (ι ⊕ Option κ) ℤ) ∈
    restrictSupport ℤ (weighted_exponent_set c 0 (-1)) := by
  classical
  refine monomial_mem_restrict_support_1 ?_
  simp [weighted_exponent_set]

private theorem rename_mem_weighted_support {α : Type} (f : α → ι) (P : MvPolynomial α ℤ) :
    rename (fun x => (Sum.inl (f x) : ι ⊕ Option κ)) P ∈
      restrictSupport ℤ (weighted_exponent_set c 0 (-(P.totalDegree : ℤ))) := by
  classical
  rw [mem_restrictSupport_iff]
  intro m hm
  have wed_100 : m (.inr none) = 0 := by
    by_contra h
    have := vars_rename _ P ((mem_vars_iff_mem_support _).2 ⟨m, hm, Finsupp.mem_support_iff.2 h⟩)
    simp at this
  have hd : m.degree ≤ P.totalDegree :=
    (le_totalDegree hm).trans (totalDegree_rename_le _ P)
  have hs : 0 ≤ ∑ i, (m (.inr (some i)) : ℤ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hc : 0 ≤ (c : ℤ) * ∑ i, (m (.inr (some i)) : ℤ) := mul_nonneg (Nat.cast_nonneg _) hs
  refine ⟨by simp [wed_100]; linarith, ?_⟩
  have : (m.degree : ℤ) ≤ P.totalDegree := by exact_mod_cast hd
  linarith

end Weight

section CommonModulusApproximation_1

variable {ι : Type}

private theorem eval_option_equiv_symm {T : Finset ι} (q : Polynomial (MvPolynomial T ℤ)) (x : ι) :
    eval_nested_polynomial (fun t : T => (X t.1 : MvPolynomial ι ℤ)) (X x) q =
      aeval (fun o : Option T => o.elim (X x) fun t => X t.1) ((optionEquivLeft ℤ T).symm q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [eval_nested_polynomial, map_add, Polynomial.eval₂_add] at *; rw [hp, hq]
  | monomial n r =>
    simp [eval_nested_polynomial, optionEquivLeft_symm_apply, ← Polynomial.C_mul_X_pow_eq_monomial, bind₁_rename,
      Function.comp_def]
    rfl

private theorem nested_polynomial_eval_bound {T : Finset ι} {b : ℕ} {q : Polynomial (MvPolynomial T ℤ)}
    (hq : height_polynomial_bound b q) (x : ι) :
    Bounded_1 (4 * b + 2) (eval_nested_polynomial (fun t : T => (X t.1 : MvPolynomial ι ℤ)) (X x) q) := by
  obtain ⟨-, -, hX, -⟩ := bombieri_lang_height_conjecture_holds_1 ι ι 1 1 0 0
  have h0 : Bounded_1 (2 * b + 1) ((optionEquivLeft ℤ T).symm q) :=
    (bombieri_lang_height_conjecture_holds_1 T ι b b 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      ((optionEquivLeft ℤ T).symm q) (by rwa [AlgEquiv.apply_symm_apply])
  have h1 := (bombieri_lang_height_conjecture_holds_1 (Option T) ι (2 * b + 1) 1 ((optionEquivLeft ℤ T).symm q) 0
    ).2.2.2.2.2.2.2.2.2.2.2.1 h0
    (fun o : Option T => o.elim (X x) fun t => X t.1) (fun o => by cases o <;> exact hX _)
  rw [eval_option_equiv_symm]
  convert h1 using 1
  ring

private theorem height_polynomial_bound_derivative {σ : Type} {g : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : height_polynomial_bound g q) : height_polynomial_bound (2 * g) (Polynomial.derivative q) := by
  obtain ⟨-, house_zero_2, -, hC, -, -, hmul, -⟩ := bombieri_lang_height_conjecture_holds_1 σ σ g g (q.coeff 0) (q.coeff 0)
  refine ⟨(Polynomial.natDegree_derivative_le q).trans (by have := hq.1; omega), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases hk : k + 1 ≤ g
  · have hC' : Bounded_1 g ((k : MvPolynomial σ ℤ) + 1) := by
      have := hC ((k + 1 : ℕ) : ℤ) (by
        rw [Int.natAbs_natCast]
        exact hk.trans (Nat.lt_two_pow_self).le)
      simpa using this
    have := (bombieri_lang_height_conjecture_holds_1 σ σ g g (q.coeff (k + 1)) ((k : MvPolynomial σ ℤ) + 1)).2.2.2.2.2.2.1
      (hq.2 _) hC'
    rwa [two_mul]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hq.1; omega), zero_mul]
    exact (bombieri_lang_height_conjecture_holds_1 σ σ (2 * g) 0 0 0).2.1

end CommonModulusApproximation_1

namespace PolynomialEliminationData

variable {ι : Type} [Fintype ι] [DecidableEq ι] (𝒟 : PolynomialEliminationData ι)

private def indexed_polynomial_extension_1 (l : {l // l ∉ 𝒟.T}) :
    Polynomial (MvPolynomial (ι ⊕ Option {l // l ∉ 𝒟.T}) ℤ) :=
  (𝒟.ν l).map (rename fun t : 𝒟.T => (Sum.inl t.1 : ι ⊕ Option {l // l ∉ 𝒟.T})).toRingHom

omit [Fintype ι] [DecidableEq ι] in
private theorem map_eval_nested_polynomial_3 (φ : MvPolynomial ι ℤ →ₐ[ℤ] MvPolynomial (ι ⊕ Option {l // l ∉ 𝒟.T}) ℤ)
    (hφ : ∀ t : 𝒟.T, φ (X t.1) = X (.inl t.1)) (q : Polynomial (MvPolynomial 𝒟.T ℤ))
    (x : MvPolynomial ι ℤ) :
    φ (eval_nested_polynomial (fun t : 𝒟.T => X t.1) x q) =
      (q.map (rename fun t : 𝒟.T =>
        (Sum.inl t.1 : ι ⊕ Option {l // l ∉ 𝒟.T})).toRingHom).eval (φ x) := by
  have h : φ.comp (aeval fun t : 𝒟.T => (X t.1 : MvPolynomial ι ℤ)) =
      rename fun t : 𝒟.T => (Sum.inl t.1 : ι ⊕ Option {l // l ∉ 𝒟.T}) := by
    rw [comp_aeval]
    ext t
    simp [hφ]
  rw [eval_nested_polynomial, Polynomial.eval_map, ← h]
  exact Polynomial.hom_eval₂ q _ φ.toRingHom x

omit [Fintype ι] [DecidableEq ι] in
private theorem rename_relation_eq_eval (l : {l // l ∉ 𝒟.T}) :
    rename Sum.inl (𝒟.rel l) = (𝒟.indexed_polynomial_extension_1 l).eval (X (.inl l.1)) := by
  rw [rel, map_eval_nested_polynomial_3 𝒟 (rename Sum.inl) (fun t => rename_X _ _), rename_X, indexed_polynomial_extension_1]

private def polynomial_list_entry (l : {l // l ∉ 𝒟.T}) : MvPolynomial (ι ⊕ Option {l // l ∉ 𝒟.T}) ℤ :=
  ∏ l' ∈ Finset.univ.erase l, (𝒟.indexed_polynomial_extension_1 l').derivative.eval (X (.inl l'.1))

private theorem derivative_mul_factor_eq_rename (l : {l // l ∉ 𝒟.T}) :
    (𝒟.indexed_polynomial_extension_1 l).derivative.eval (X (.inl l.1)) * 𝒟.polynomial_list_entry l = rename Sum.inl 𝒟.exists_section_derivative_matrix := by
  rw [polynomial_list_entry, Finset.mul_prod_erase _
    (fun l' => (𝒟.indexed_polynomial_extension_1 l').derivative.eval (X (.inl l'.1))) (Finset.mem_univ l), exists_section_derivative_matrix,
    map_prod]
  refine Finset.prod_congr rfl fun l' _ => ?_
  rw [map_eval_nested_polynomial_3 𝒟 (rename Sum.inl) (fun t => rename_X _ _), rename_X, indexed_polynomial_extension_1,
    Polynomial.derivative_map]

private def complement_index_polynomial (N : ℕ) (l : {l // l ∉ 𝒟.T}) :
    MvPolynomial (ι ⊕ Option {l // l ∉ 𝒟.T}) ℤ :=
  iterate_witt_step (𝒟.indexed_polynomial_extension_1 l) (X (.inl l.1)) (X (.inr none) * 𝒟.polynomial_list_entry l)
    (X (.inr (some l))) N

private def extended_variable_polynomial (N : ℕ) (i : ι) : MvPolynomial (ι ⊕ Option {l // l ∉ 𝒟.T}) ℤ :=
  if h : i ∈ 𝒟.T then 0 else 𝒟.complement_index_polynomial N ⟨i, h⟩

private theorem aeval_tower_apply (N : ℕ) (l : {l // l ∉ 𝒟.T}) :
    aeval (fun i => X (.inl i) + 𝒟.extended_variable_polynomial N i) (𝒟.rel l) =
      (𝒟.indexed_polynomial_extension_1 l).eval (X (.inl l.1) + 𝒟.complement_index_polynomial N l) := by
  have hc : 𝒟.extended_variable_polynomial N l.1 = 𝒟.complement_index_polynomial N l := by simp [extended_variable_polynomial, l.2]
  rw [rel, map_eval_nested_polynomial_3 𝒟 (aeval _) (fun t => by simp [extended_variable_polynomial, t.2]), aeval_X, hc,
    indexed_polynomial_extension_1]

end PolynomialEliminationData

namespace PolynomialEliminationData

variable {ι : Type} [Fintype ι] [DecidableEq ι] (𝒟 : PolynomialEliminationData ι)

private theorem taylor_coeff_mem_weighted_support (c : ℕ) {g : ℕ} (l : {l // l ∉ 𝒟.T})
    (hν : height_polynomial_bound g (𝒟.ν l)) (n : ℕ) :
    (Polynomial.taylor (X (.inl l.1)) (𝒟.indexed_polynomial_extension_1 l)).coeff n ∈
      restrictSupport ℤ (weighted_exponent_set c 0 (-(2 * g + 1 : ℕ))) := by
  rw [Polynomial.taylor_coeff, Polynomial.eval_eq_sum, Polynomial.sum_def]
  refine Submodule.sum_mem _ fun e he => ?_
  have lie_bracket_eq_zero_of_ne : e ≤ g := (Polynomial.le_natDegree_of_mem_supp e he).trans
    ((Polynomial.natDegree_hasseDeriv_le _ n).trans
      ((Nat.sub_le _ _).trans ((Polynomial.natDegree_map_le ..).trans hν.1)))
  have hc : ((𝒟.ν l).coeff (e + n)).totalDegree ≤ g := (hν.2 (e + n)).1
  rw [Polynomial.hasseDeriv_coeff, indexed_polynomial_extension_1, Polynomial.coeff_map, ← nsmul_eq_mul]
  have h1 := restrict_support_weighted_mono (c := c) (b' := -(g : ℤ)) le_rfl (by omega)
    (rename_mem_weighted_support (κ := {l // l ∉ 𝒟.T}) (c := c) Subtype.val ((𝒟.ν l).coeff (e + n)))
  have h2 := pow_mem_weighted_support (left_var_mem_weighted_support (κ := {l // l ∉ 𝒟.T}) (c := c) l.1) e
  exact restrict_support_weighted_mono (by simp) (by push_cast; omega) (restrict_support_mul (nsmul_mem h1 _) h2)

private theorem indexed_polynomial_mem_weighted_support (c : ℕ) {g : ℕ} (hg : 𝒟.Sized_1 g)
    (l : {l // l ∉ 𝒟.T}) : X (.inr none) * 𝒟.polynomial_list_entry l ∈
      restrictSupport ℤ (weighted_exponent_set c (-1) (-1 - (g * (2 * g + 1) : ℕ))) := by
  have hcard : (Finset.univ.erase l).card ≤ g :=
    (Finset.card_erase_le.trans (Finset.card_univ.trans_le (Fintype.card_subtype_le _))).trans
      hg.card_le
  have hp := prod_mem_weighted_support (c := c) (d := 2 * g + 1) (Finset.univ.erase l)
      (fun l' => (𝒟.indexed_polynomial_extension_1 l').derivative.eval (X (.inl l'.1))) fun l' _ => by
    rw [← Polynomial.taylor_coeff_one]
    exact 𝒟.taylor_coeff_mem_weighted_support c l' (hg.bounded l') 1
  have hle : ((Finset.univ.erase l).card * (2 * g + 1) : ℕ) ≤ g * (2 * g + 1) :=
    Nat.mul_le_mul_right _ hcard
  refine restrict_support_weighted_mono (by simp) ?_ (restrict_support_mul right_none_var_mem_weighted_support hp)
  have : (((Finset.univ.erase l).card * (2 * g + 1) : ℕ) : ℤ) ≤ (g * (2 * g + 1) : ℕ) := by
    exact_mod_cast hle
  linarith

private theorem system_coeff_mem_weighted_support {g : ℕ} (hg : 𝒟.Sized_1 g) (l : {l // l ∉ 𝒟.T})
    (k : ℕ) : 𝒟.complement_index_polynomial k l ∈ restrictSupport ℤ
      (weighted_exponent_set (2 * g + 2 + g * (2 * g + 1)) 1 (2 * g + 2 + g * (2 * g + 1) : ℕ)) := by
  set c := 2 * g + 2 + g * (2 * g + 1) with hc
  induction k with
  | zero => exact zero_mem _
  | succ k ih =>
    have hy := restrict_support_weighted_mono (c := c) (b' := 2 * c - (2 * g + 1 : ℕ)) le_rfl (by push_cast; omega)
      (right_some_var_mem_weighted_support (ι := ι) (c := c) l)
    have htail : polynomial_increment (𝒟.indexed_polynomial_extension_1 l) (X (.inl l.1)) (𝒟.complement_index_polynomial k l) ∈
        restrictSupport ℤ (weighted_exponent_set c 2 (2 * c - (2 * g + 1 : ℕ))) := by
      rw [taylor_remainder_eq_sum]
      refine Submodule.sum_mem _ fun n _ => ?_
      have hp := restrict_support_weighted_mono (a' := 2) (b' := 2 * c) (by push_cast; omega)
        (by push_cast; nlinarith) (pow_mem_weighted_support ih (n + 2))
      exact restrict_support_weighted_mono (by simp) (by push_cast; omega)
        (restrict_support_mul (𝒟.taylor_coeff_mem_weighted_support c l (hg.bounded l) (n + 2)) hp)
    refine neg_mem (restrict_support_weighted_mono (by simp) ?_
      (restrict_support_mul (𝒟.indexed_polynomial_mem_weighted_support c hg l) (add_mem hy htail)))
    push_cast
    linarith

private theorem integral_system_bound_of_size {g : ℕ} (hg : 𝒟.Sized_1 g) {c : ℕ}
    (hc : 2 * (2 * g + 2 + g * (2 * g + 1)) ≤ c) : integral_polynomial_system_bound 𝒟.rel 𝒟.exists_section_derivative_matrix c := by
  intro N
  refine ⟨𝒟.extended_variable_polynomial N, fun l m hm => ?_, fun i => ?_⟩
  · unfold extended_variable_polynomial at hm
    split_ifs at hm with h
    · simp at hm
    obtain ⟨h1, h2⟩ := ((mem_restrictSupport_iff ℤ).1 (𝒟.system_coeff_mem_weighted_support hg ⟨l, h⟩ N)) hm
    have hx : ∑ l', m (.inl l') ≤ m.degree := by
      rw [Finsupp.degree_eq_sum, Fintype.sum_sum_type]
      exact Nat.le_add_right _ _
    rw [← Nat.cast_sum] at h1 h2
    set j := ∑ i, m (.inr (some i))
    refine ⟨by omega, by omega, ?_⟩
    have hcj : 2 * (2 * g + 2 + g * (2 * g + 1)) * j ≤ c * j := Nat.mul_le_mul_right _ hc
    have h3 : (m.degree : ℤ) ≤ (2 * (2 * g + 2 + g * (2 * g + 1)) * j : ℕ) := by
      push_cast at h2 ⊢
      nlinarith
    have h4 : m.degree ≤ 2 * (2 * g + 2 + g * (2 * g + 1)) * j := by exact_mod_cast h3
    omega
  · rw [aeval_tower_apply, rename_relation_eq_eval]
    rcases N with _ | m
    · simp
    have h := witt_step_error_mem_sup (𝒟.indexed_polynomial_extension_1 i) (X (.inl i.1)) (X (.inr none) * 𝒟.polynomial_list_entry i)
      (X (.inr (some i))) (I := Ideal.span (Set.range fun i => X (.inr (some i))))
      (Ideal.subset_span ⟨i, rfl⟩) m
    rw [mul_left_comm, 𝒟.derivative_mul_factor_eq_rename i] at h
    rw [sub_sub_eq_add_sub, add_sub_right_comm]
    exact h

private theorem relation_bounded {g : ℕ} (hg : 𝒟.Sized_1 g) (l : {l // l ∉ 𝒟.T}) :
    Bounded_1 (4 * g + 2) (𝒟.rel l) :=
  nested_polynomial_eval_bound (hg.bounded l) l.1

private theorem derivative_matrix_polynomial_bounded {g : ℕ} (hg : 𝒟.Sized_1 g) : Bounded_1 (g * (8 * g + 2)) 𝒟.exists_section_derivative_matrix := by
  have h := ((bombieri_lang_height_conjecture_holds_1 ι {l // l ∉ 𝒟.T} (4 * (2 * g) + 2) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1
    Finset.univ _ fun l _ => nested_polynomial_eval_bound (height_polynomial_bound_derivative (hg.bounded l)) l.1).2
  refine (bombieri_lang_height_conjecture_holds_1 ι ι _ _ 𝒟.exists_section_derivative_matrix 0).1 ?_ h
  rw [Finset.card_univ]
  exact Nat.mul_le_mul ((Fintype.card_subtype_le _).trans hg.card_le) (by omega)

private theorem leading_polynomial_bounded {g : ℕ} (hg : 𝒟.Sized_1 g) : Bounded_1 (g * g) 𝒟.lead := by
  have h := ((bombieri_lang_height_conjecture_holds_1 ι {l // l ∉ 𝒟.T} g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ _
    fun l _ => (bombieri_lang_height_conjecture_holds_1 𝒟.T ι g 0 (𝒟.ν l).leadingCoeff 0).2.2.2.2.2.2.2.2.2.1
      ((hg.bounded l).2 _) Subtype.val).2
  refine (bombieri_lang_height_conjecture_holds_1 ι ι _ _ 𝒟.lead 0).1 ?_ h
  rw [Finset.card_univ]
  exact Nat.mul_le_mul_right _ ((Fintype.card_subtype_le _).trans hg.card_le)

end PolynomialEliminationData

private theorem le_lift_of_le_iterate {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    8 * g * g + 8 * g + 4 ≤ G' g := by
  obtain ⟨⟨-, hG⟩, hG'⟩ := hL
  have local_valuation_transfer_of_variable_family : ∀ b, b ≤ G b := fun b =>
    (Nat.le_succ_of_le (Nat.le_succ b)).trans ((Nat.le_self_pow (by omega) _).trans (hG b))
  have h_loc_21002 : G g ≤ G' g := by
    refine le_trans ?_ (hG' g)
    rw [show 99 = 98 + 1 from rfl, Function.iterate_add_apply]
    exact Function.id_le_iterate_of_id_le local_valuation_transfer_of_variable_family 98 (G g)
  refine le_trans ?_ ((hG g).trans h_loc_21002)
  rcases g with _ | g
  · norm_num
  have h3 : (g + 1 + 2) ^ 3 ≤ (g + 1 + 2) ^ (g + 1 + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : 8 * (g + 1) * (g + 1) + 8 * (g + 1) + 4 ≤ (g + 1 + 2) ^ 3 := by
    ring_nf
    nlinarith [sq_nonneg g]
  exact h4.trans h3

theorem polynomial_system_size_bound : polynomial_coefficient_bound_14 := by
  intro G G' hL ι _ _ 𝒟 g hg
  have hB := le_lift_of_le_iterate hL g
  refine ⟨𝒟.integral_system_bound_of_size hg (by nlinarith), fun l => ?_, ?_, ?_⟩
  · exact (bombieri_lang_height_conjecture_holds_1 ι ι _ _ (𝒟.rel l) 0).1 (by nlinarith) (𝒟.relation_bounded hg l)
  · exact (bombieri_lang_height_conjecture_holds_1 ι ι _ _ 𝒟.exists_section_derivative_matrix 0).1 (by nlinarith) (𝒟.derivative_matrix_polynomial_bounded hg)
  · exact (bombieri_lang_height_conjecture_holds_1 ι ι _ _ 𝒟.lead 0).1 (by nlinarith) (𝒟.leading_polynomial_bounded hg)

end w_arith.scalar_extension_condition_1.EffectiveForm_1
