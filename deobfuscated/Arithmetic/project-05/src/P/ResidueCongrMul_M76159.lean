module

public import P.FgAdjoinAndIsTranscendenceBasis_M67032

@[expose] public section

noncomputable section

namespace w_arith.V.SchemeSetting_1

open MvPolynomial

namespace Sea_100

private lemma val_cons_1 {R : Type} [CommRing R] (x : ℕ → R) (m : Bool × List ℕ) (p : Sea_100) :
    val x (m :: p) = (if m.1 then -1 else 1) * (m.2.map x).prod + val x p := by
  simp [val]

private lemma val_184 {R : Type} [CommRing R] (x : ℕ → R) (p q : Sea_100) :
    val x (p ++ q) = val x p + val x q := by
  simp [val]

private lemma val_flip_signs {R : Type} [CommRing R] (x : ℕ → R) (q : Sea_100) :
    val x (q.map fun m => (!m.1, m.2)) = -val x q := by
  induction q with
  | nil => simp [val]
  | cons m q ih =>
    rw [List.map_cons, val_cons_1, val_cons_1, ih]
    cases m.1 <;> simp <;> ring

private lemma val_sub_1 {R : Type} [CommRing R] (x : ℕ → R) (p q : Sea_100) :
    val x (p.fg_adjoin_and_is_transcendence_basis q) = val x p - val x q := by
  rw [fg_adjoin_and_is_transcendence_basis, val_184, val_flip_signs, sub_eq_add_neg]

private lemma val_signed_monomial_mul {R : Type} [CommRing R] (x : ℕ → R) (m : Bool × List ℕ)
    (q : Sea_100) :
    val x (q.map fun m' => (xor m.1 m'.1, m.2 ++ m'.2)) =
      (if m.1 then -1 else 1) * (m.2.map x).prod * val x q := by
  induction q with
  | nil => simp [val]
  | cons m' q ih =>
    rw [List.map_cons, val_cons_1, val_cons_1, ih, List.map_append, List.prod_append]
    cases m.1 <;> cases m'.1 <;> simp <;> ring

private lemma residue_congr_mul {R : Type} [CommRing R] (x : ℕ → R) (p q : Sea_100) :
    val x (p.mul q) = val x p * val x q := by
  induction p with
  | nil => simp [mul, val]
  | cons m p ih =>
    have h : mul (m :: p) q = (q.map fun m' => (xor m.1 m'.1, m.2 ++ m'.2)) ++ mul p q := by
      simp [mul]
    rw [h, val_184, val_signed_monomial_mul, ih, val_cons_1]
    ring

private lemma val_174 {R : Type} [CommRing R] (x : ℕ → R) (p : Sea_100) :
    val x p = aeval x (val (X : ℕ → MvPolynomial ℕ ℤ) p) := by
  induction p with
  | nil => simp [val]
  | cons m p ih =>
    rw [val_cons_1, val_cons_1, ih, map_add, map_mul, map_list_prod, List.map_map]
    congr 2
    · cases m.1 <;> simp
    · simp [Function.comp_def]

private lemma pderiv_prod_variables_eq_count_mul (l : ℕ) (t : List ℕ) :
    pderiv l (t.map (X : ℕ → MvPolynomial ℕ ℤ)).prod =
      (t.count l : MvPolynomial ℕ ℤ) * ((t.erase l).map X).prod := by
  induction t with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.prod_cons, Derivation.leibniz, ih, smul_eq_mul, smul_eq_mul]
    by_cases h : a = l
    · subst h
      rw [List.count_cons_self, List.erase_cons_head, pderiv_X_self]
      by_cases hm : a ∈ t
      · have he : X a * ((t.erase a).map (X : ℕ → MvPolynomial ℕ ℤ)).prod =
            (t.map (X : ℕ → MvPolynomial ℕ ℤ)).prod := by
          rw [((List.perm_cons_erase hm).map X).prod_eq, List.map_cons, List.prod_cons]
        push_cast
        linear_combination (t.count a : MvPolynomial ℕ ℤ) * he
      · rw [List.count_eq_zero.2 hm]
        simp
    · rw [List.count_cons_of_ne h, List.erase_cons_tail (by simpa using h), pderiv_X_of_ne h,
        List.map_cons, List.prod_cons]
      ring


private lemma derivation_val_eq_aeval_pderiv (l : ℕ) (p : Sea_100) :
    val (X : ℕ → MvPolynomial ℕ ℤ) (p.derivation_complexity_bound l) = pderiv l (val X p) := by
  induction p with
  | nil => simp [derivation_complexity_bound, val]
  | cons m p ih =>
    have h : derivation_complexity_bound l (m :: p) = List.replicate (m.2.count l) (m.1, m.2.erase l) ++ derivation_complexity_bound l p := by
      simp [derivation_complexity_bound]
    rw [h, val_184, ih, val_cons_1, map_add]
    congr 1
    simp only [val, List.map_replicate, List.sum_replicate, nsmul_eq_mul]
    cases m.1 <;> simp [pderiv_prod_variables_eq_count_mul]

private lemma prod_variables_eq_monomial (l : List ℕ) :
    (l.map (X : ℕ → MvPolynomial ℕ ℤ)).prod =
      monomial (Multiset.toFinsupp (l : Multiset ℕ)) 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ih, ← Multiset.cons_coe, ← Multiset.singleton_add,
      Multiset.toFinsupp_add, Multiset.toFinsupp_singleton, X, monomial_mul_monomial, one_mul]

private lemma signed_count_finsupp_coeff (s : ℕ →₀ ℕ) (p : Sea_100) :
    (val (X : ℕ → MvPolynomial ℕ ℤ) p).coeff s =
      (p.countP fun m => !m.1 && decide (Multiset.toFinsupp (m.2 : Multiset ℕ) = s) : ℤ) -
        (p.countP fun m => m.1 && decide (Multiset.toFinsupp (m.2 : Multiset ℕ) = s) : ℤ) := by
  induction p with
  | nil => simp [val]
  | cons m p ih =>
    rw [val_cons_1, prod_variables_eq_monomial, List.countP_cons, List.countP_cons]
    by_cases hs : Multiset.toFinsupp (m.2 : Multiset ℕ) = s
    · cases m.1 <;> simp [hs, ih] <;> ring
    · cases m.1 <;> simp [hs, ih]

private lemma is_perm_eq_decide_finsupp_eq (a b : List ℕ) :
    a.isPerm b =
      decide (Multiset.toFinsupp (a : Multiset ℕ) = Multiset.toFinsupp (b : Multiset ℕ)) := by
  rw [Bool.eq_iff_iff, List.isPerm_iff, decide_eq_true_iff, EmbeddingLike.apply_eq_iff_eq,
    Multiset.coe_eq_coe]

private lemma search_accepts_iff_val_eq_zero (p : Sea_100) :
    p.search_accepts = true ↔ val (X : ℕ → MvPolynomial ℕ ℤ) p = 0 := by
  simp only [search_accepts, List.all_eq_true, beq_iff_eq, is_perm_eq_decide_finsupp_eq]
  constructor
  · intro H
    refine MvPolynomial.ext _ _ fun s => ?_
    suffices h : (p.countP fun m => !m.1 && decide (Multiset.toFinsupp (m.2 : Multiset ℕ) = s)) =
        p.countP fun m => m.1 && decide (Multiset.toFinsupp (m.2 : Multiset ℕ) = s) by
      rw [signed_count_finsupp_coeff, h, sub_self]
      simp
    by_cases hs : ∃ m ∈ p, Multiset.toFinsupp (m.2 : Multiset ℕ) = s
    · obtain ⟨m, hm, rfl⟩ := hs
      exact (H m hm).symm
    · push Not at hs
      rw [List.countP_eq_zero.2, List.countP_eq_zero.2]
      · intro a ha
        simp [hs a ha]
      · intro a ha
        simp [hs a ha]
  · intro H m _
    have h := signed_count_finsupp_coeff (Multiset.toFinsupp (m.2 : Multiset ℕ)) p
    rw [H] at h
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h
    omega

private lemma sea_101 {α : Type} (g : α → Sea_100) (l : List α) :
    val (X : ℕ → MvPolynomial ℕ ℤ) (l.flatMap g) = (l.map fun a => val X (g a)).sum := by
  induction l with
  | nil => simp [val]
  | cons a l ih => rw [List.flatMap_cons, val_184, ih, List.map_cons, List.sum_cons]

private lemma exists_finset_encoder_decoder (f : MvPolynomial ℕ ℤ) :
    ∃ r : Sea_100, val X r = f ∧ r.length = ∑ m ∈ f.support, (f.coeff m).natAbs ∧
      ∀ m ∈ r, (m.2 : Multiset ℕ).toFinsupp ∈ f.support := by
  refine ⟨f.support.toList.flatMap fun s =>
    List.replicate (f.coeff s).natAbs (decide (f.coeff s < 0), (Finsupp.toMultiset s).toList),
    ?_, ?_, ?_⟩
  · rw [sea_101, Finset.sum_map_toList]
    conv_rhs => rw [← support_sum_monomial_coeff f]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [val, List.map_replicate, List.sum_replicate, nsmul_eq_mul, prod_variables_eq_monomial,
      Multiset.coe_toList]
    have hc : ((f.coeff s).natAbs : ℤ) * (if f.coeff s < 0 then -1 else 1) = f.coeff s := by
      split_ifs <;> omega
    conv_rhs => rw [← hc, ← mul_one (_ * _), ← C_mul_monomial]
    by_cases h : f.coeff s < 0 <;> simp [h]
  · simp [List.length_flatMap, Finset.sum_map_toList]
  · intro m hm
    simp only [List.mem_flatMap, Finset.mem_toList, List.mem_replicate] at hm
    obtain ⟨s, hs, _, rfl⟩ := hm
    simpa using hs

end Sea_100

theorem bombieri_lang_height_bound_5 : bombieri_lang_height_bound_2 := by
  intro p q
  exact ⟨Sea_100.val_184 X p q, Sea_100.val_sub_1 X p q, Sea_100.residue_congr_mul X p q,
    fun l => Sea_100.derivation_val_eq_aeval_pderiv l p, Sea_100.search_accepts_iff_val_eq_zero p, fun R _ x => Sea_100.val_174 x p,
    Sea_100.exists_finset_encoder_decoder⟩

end w_arith.V.SchemeSetting_1
