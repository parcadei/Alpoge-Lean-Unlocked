import P.OrderedRootData_M33554
noncomputable section
namespace w_arith.EffectiveForm_1
namespace PolynomialSection
open V.SchemeSetting_1 SearchHeights_1 Encodable

theorem prepend_zero_1 {R : Type} (a : R) (x : ℕ → R) : bound_of_adjoint_spectral_condition a x 0 = a := rfl
theorem prepend_succ_index {R : Type} (a : R) (x : ℕ → R) (k : ℕ) : bound_of_adjoint_spectral_condition a x (k + 1) = x k := rfl

theorem val_cons_1 {R : Type} [CommRing R] (y : ℕ → R) (m : Bool × List ℕ) (p : Sea_100) :
    Sea_100.val y (m :: p) = (if m.1 then -1 else 1) * (m.2.map y).prod + Sea_100.val y p := by
  simp only [Sea_100.val, List.map_cons, List.sum_cons]

theorem val_map_ring_hom {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (y : ℕ → R) (p : Sea_100) :
    f (Sea_100.val y p) = Sea_100.val (f ∘ y) p := by
  induction p with
  | nil => simp [Sea_100.val]
  | cons m p ih =>
    rw [val_cons_1, val_cons_1, map_add, ih, map_mul, map_list_prod, List.map_map]
    congr 2
    split_ifs <;> simp

theorem nat_degree_search_val_le (p : Sea_100) (y : ℕ → Polynomial ℂ) (hy : ∀ i, (y i).natDegree ≤ 1) (B : ℕ)
    (hB : ∀ m ∈ p, m.2.length ≤ B) : (Sea_100.val y p).natDegree ≤ B := by
  induction p with
  | nil => simp [Sea_100.val]
  | cons m p ih =>
    rw [val_cons_1]
    refine (Polynomial.natDegree_add_le _ _).trans
      (max_le ?_ (ih fun m' hm' => hB m' (List.mem_cons_of_mem _ hm')))
    refine Polynomial.natDegree_mul_le.trans ?_
    have h1 : ((if m.1 then -1 else 1 : Polynomial ℂ)).natDegree = 0 := by split_ifs <;> simp
    rw [h1, zero_add]
    refine (Polynomial.natDegree_list_prod_le _).trans ?_
    have := List.sum_le_length_nsmul ((m.2.map y).map Polynomial.natDegree) 1 (by
      simp only [List.mem_map]
      rintro _ ⟨_, ⟨i, _, rfl⟩, rfl⟩
      exact hy i)
    simp only [List.length_map, smul_eq_mul, mul_one] at this
    exact this.trans (hB m List.mem_cons_self)

theorem finite_zero_set_card_le (S : SearchEncodingBounds) (p : Sea_100) (x : ℕ → ℂ) (h : ∃ t, p.val (bound_of_adjoint_spectral_condition t x) ≠ 0) :
    {t | p.val (bound_of_adjoint_spectral_condition t x) = 0}.Finite ∧ {t | p.val (bound_of_adjoint_spectral_condition t x) = 0}.ncard ≤ encode p := by
  let P : Polynomial ℂ := Sea_100.val (bound_of_adjoint_spectral_condition Polynomial.X fun k => Polynomial.C (x k)) p
  have heval : ∀ t, P.eval t = Sea_100.val (bound_of_adjoint_spectral_condition t x) p := by
    intro t
    have := val_map_ring_hom (Polynomial.evalRingHom t) (bound_of_adjoint_spectral_condition Polynomial.X fun k => Polynomial.C (x k)) p
    rw [Polynomial.coe_evalRingHom] at this
    rw [this]
    congr 1
    funext i
    cases i <;> simp [prepend_zero_1, prepend_succ_index]
  have hP : P ≠ 0 := by
    rintro hP
    obtain ⟨t, ht⟩ := h
    exact ht (by rw [← heval, hP, Polynomial.eval_zero])
  have exists_weighted_homogeneous_monic_relation : P.natDegree ≤ encode p := nat_degree_search_val_le p _ (fun i => by
      cases i
      · exact Polynomial.natDegree_X_le
      · simp [prepend_succ_index]) _ fun m hm => ((S.code p).2 m hm).1
  have hsub : {t | Sea_100.val (bound_of_adjoint_spectral_condition t x) p = 0} ⊆ ↑P.roots.toFinset := fun t ht => by
    simp only [Set.mem_ofPred_eq] at ht
    simp [Polynomial.mem_roots hP, heval, ht]
  refine ⟨(Finset.finite_toSet _).subset hsub, (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_⟩
  rw [Set.ncard_coe_finset]
  exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans exists_weighted_homogeneous_monic_relation)

theorem siegel_scale_estimate_congr (S : SearchEncodingBounds) {E : List Sea_100} {x x' : ℕ → ℂ} (h : ∀ i < encode E, x i = x' i) :
    siegel_scale_estimate E x ↔ siegel_scale_estimate E x' :=
  ⟨S.mab_100 E x x' h, S.mab_100 E x' x fun i hi => (h i hi).symm⟩

theorem bounded_locus_condition.mono' {V : Type} {b b' : ℕ} {R : (V → ℂ) → Prop} (h : bounded_locus_condition b R) (hb : b ≤ b') : bounded_locus_condition b' R :=
  let ⟨E, v, hE, hR⟩ := h; ⟨E, v, hE.trans hb, hR⟩

theorem bounded_locus_condition.congr' {V : Type} {b : ℕ} {R S : (V → ℂ) → Prop} (h : bounded_locus_condition b R) (e : ∀ y, S y ↔ R y) :
    bounded_locus_condition b S :=
  let ⟨E, v, hE, hR⟩ := h; ⟨E, v, hE, fun y => (e y).trans (hR y)⟩

def polynomial_search : Sea_100 := [(false, [0]), (true, [1])]

theorem eval_coordinate_difference {R : Type} [CommRing R] (f : ℕ → R) : Sea_100.val f polynomial_search = f 0 - f 1 := by
  simp [Sea_100.val, polynomial_search]
  ring

theorem bounded_locus_coordinate_eq_1 (S : SearchEncodingBounds) {G : ℕ → ℕ} (scale_dominates_family : FormulaComplexityBounds G) {U : Type} (i j : U) :
    bounded_locus_condition (G (2 * encode polynomial_search)) fun z : U → ℂ => z i = z j := by
  let elliptic_quotient_parameter : ℕ → Option U := fun n => if n = 0 then some i else if n = 1 then some j else none
  refine bounded_locus_condition.congr' (scale_dominates_family.zero U (Sea_100.val (fun n => (elliptic_quotient_parameter n).elim 0 (MvPolynomial.X : U → MvPolynomial U ℤ)) polynomial_search)
    (2 * encode polynomial_search) (S.primrec_homogeneous_vanishing_bound U polynomial_search elliptic_quotient_parameter)) fun z => ?_
  rw [eval_coordinate_difference]
  simp [elliptic_quotient_parameter, sub_eq_zero]

end PolynomialSection
end w_arith.EffectiveForm_1
