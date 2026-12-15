import P.ValEqAeval_M60637

namespace w_arith.SearchHeights_1

namespace polynomial_lifting_of_computable_rules

open MvPolynomial V.SchemeSetting_1

theorem search_val_eq_aeval {σ : Type} (y : ℕ → MvPolynomial σ ℤ) (p : Sea_100) :
    p.val y = aeval y (p.val (X : ℕ → MvPolynomial ℕ ℤ)) := by
  simp [Sea_100.val, map_list_sum, map_list_prod, List.map_map, Function.comp_def, apply_ite]

theorem get_default_mem_of_lt_length {β : Type} {l : List β} {i : ℕ} (d : β) (h : i < l.length) : l.getD i d ∈ l := by
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

theorem exists_finite_nonvanishing_cover (hC : bombieri_lang_height_bound_2) (intermediate_field_matrix_2 : ComputablePredicateClosure) (h_loc_24591 : REPredClosure) {α : Type} [Primcodable α]
    {E : α → List Sea_100} (hE : Computable E) :
    REPred fun a => ∀ z : ℕ → ℂ, ∃ c ∈ E a, c.val z ≠ 0 := by
  have hP : ComputablePred fun b : α × (ℕ × List Sea_100) =>
      ∑ i ∈ Finset.range (E b.1).length, (b.2.2.getD i []).val (X : ℕ → MvPolynomial ℕ ℤ) *
        ((E b.1).getD i []).val (X : ℕ → MvPolynomial ℕ ℤ) = ((b.2.1 + 1 : ℕ) : MvPolynomial ℕ ℤ) := by
    refine (intermediate_field_matrix_2.isZero (intermediate_field_matrix_2.sub (intermediate_field_matrix_2.sum (Computable.list_length.comp (hE.comp .fst))
      (intermediate_field_matrix_2.mul
        (p := fun q : (α × (ℕ × List Sea_100)) × ℕ => (q.1.2.2.getD q.2 []).val (X : ℕ → MvPolynomial ℕ ℤ))
        (q := fun q : (α × (ℕ × List Sea_100)) × ℕ => ((E q.1.1).getD q.2 []).val (X : ℕ → MvPolynomial ℕ ℤ))
        ⟨fun q => q.1.2.2.getD q.2 [], (Primrec.list_getD []).to_comp.comp
          (Computable.snd.comp (Computable.snd.comp .fst)) .snd, fun _ => rfl⟩
        ⟨fun q => (E q.1.1).getD q.2 [], (Primrec.list_getD []).to_comp.comp
          (hE.comp (Computable.fst.comp .fst)) .snd, fun _ => rfl⟩))
      (intermediate_field_matrix_2.sum (n := fun b : α × (ℕ × List Sea_100) => b.2.1 + 1)
        (Computable.succ.comp (Computable.fst.comp .snd))
        (intermediate_field_matrix_2.int (f := fun _ : (α × (ℕ × List Sea_100)) × ℕ => (1 : ℤ)) (Computable.const 1))))).of_eq
      fun b => ?_
    simp [sub_eq_zero]
  refine (h_loc_24591.ex hP.to_re).of_eq fun a => ?_
  constructor
  · rintro ⟨⟨e, G⟩, hb⟩ z
    by_contra hz
    simp only [not_exists, not_and, ne_eq, not_not] at hz
    have h0 := congrArg (aeval z) hb
    simp only [map_sum, map_mul, map_natCast] at h0
    have hs : ∑ i ∈ Finset.range (E a).length, aeval z ((G.getD i []).val (X : ℕ → MvPolynomial ℕ ℤ)) *
        aeval z (((E a).getD i []).val (X : ℕ → MvPolynomial ℕ ℤ)) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [← val_174 z ((E a).getD i []), hz _ (get_default_mem_of_lt_length _ (Finset.mem_range.1 hi)), mul_zero]
    rw [hs] at h0
    exact Nat.cast_add_one_ne_zero e (by push_cast at h0; exact h0.symm)
  · intro hz
    have hF : ∀ z : ℕ → ℂ, ∃ i : Fin (E a).length,
        aeval z (((E a)[i]).val (X : ℕ → MvPolynomial ℕ ℤ)) ≠ 0 := by
      intro z
      obtain ⟨c, hc, eva_108⟩ := hz z
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      exact ⟨⟨i, hi⟩, by rwa [← val_174]⟩
    obtain ⟨d, hd, g, hg⟩ := exists_positive_integer_of_no_common_zero _ hF
    choose r hr using fun i => (hC [] []).2.2.2.2.2.2 (g i)
    refine ⟨(d - 1, List.ofFn r), ?_⟩
    dsimp only
    rw [Nat.sub_add_cancel hd, Finset.sum_range, ← hg]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn, (hr i).1,
      List.getD_eq_getElem _ _ i.isLt]
    rfl

theorem nonzero_specialization_of_independent_coordinates (T : List ℕ) (D : Sea_100) (x : ℕ → ℂ) (hg : DifferentialCoordinateSystem T x)
    (hD : D.val (exists_independent_subfamily_span_eq (List.range T.length) (X : ℕ → MvPolynomial ℕ ℤ)) ≠ 0) : D.val (exists_independent_subfamily_span_eq T x) ≠ 0 := by
  let g : ℕ → MvPolynomial (Fin T.length) ℤ := fun l => if h : l < T.length then X ⟨l, h⟩ else 0
  let Q := aeval g (D.val (X : ℕ → MvPolynomial ℕ ℤ))
  have hQ : rename Fin.val Q = D.val (exists_independent_subfamily_span_eq (List.range T.length) (X : ℕ → MvPolynomial ℕ ℤ)) := by
    rw [search_val_eq_aeval (exists_independent_subfamily_span_eq (List.range T.length) X)]
    change ((rename Fin.val).comp (aeval g)) _ = _
    rw [comp_aeval]
    congr 2
    funext l
    rw [list_coordinate_eq_if]
    simp only [g, List.length_range, List.getElem_range]
    split_ifs <;> simp
  have com_102 : D.val (exists_independent_subfamily_span_eq T x) = aeval (fun l : Fin T.length => x (T.get l)) Q := by
    rw [val_174 (exists_independent_subfamily_span_eq T x)]
    simp only [Q]
    rw [aeval_eq_bind₁ g, aeval_bind₁]
    congr 2
    funext l
    rw [list_coordinate_eq_if]
    simp only [g]
    split_ifs <;> simp
  intro h0
  have h_ne_zero_368 : Q ≠ 0 := by
    rintro h
    apply hD
    rw [← hQ, h, map_zero]
  have : map (algebraMap ℤ ℚ) Q = 0 :=
    (algebraicIndependent_iff.1 hg) _ (by rw [aeval_map_algebraMap, ← com_102, h0])
  exact h_ne_zero_368 (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [this, map_zero]))

end polynomial_lifting_of_computable_rules

open MvPolynomial V.SchemeSetting_1 polynomial_lifting_of_computable_rules in
theorem polynomial_expansion_formula : polynomial_lifting_of_computable_rules := by
  intro hC intermediate_field_matrix_2 h_loc_24591 hDL h_arg_8436 relative_integrality_2 α _ R hR
  obtain ⟨E, hE, hRE⟩ := hR
  refine ⟨(exists_finite_nonvanishing_cover hC intermediate_field_matrix_2 h_loc_24591 hE).of_eq fun a => ?_, fun T hT => ?_⟩
  · rw [no_common_zero_iff_not_siegel_estimate]
    exact forall_congr' fun x => not_congr (hRE a x).symm
  · have h1 : uniform_padic_predicate fun (b : α × Sea_100) x => R b.1 x :=
      hDL.comp (f := Prod.fst) (v := fun p => p.2) ⟨E, hE, hRE⟩ .fst .snd
    have h2 : uniform_padic_predicate fun (b : α × Sea_100) (x : ℕ → ℂ) => ¬ aeval x (aeval
        (fun l => exists_independent_subfamily_span_eq (T b.1) (X : ℕ → MvPolynomial ℕ ℤ) l) (b.2.val (X : ℕ → MvPolynomial ℕ ℤ))) = 0 :=
      (hDL.zero (computable_polynomial_predicate_1 intermediate_field_matrix_2 hT)).2
    obtain ⟨E', hle_121, h_arg_3490⟩ := hDL.and h1 h2
    have hB : ComputablePred fun b : α × Sea_100 =>
        ¬ aeval (fun l => exists_independent_subfamily_span_eq (List.range (T b.1).length) (X : ℕ → MvPolynomial ℕ ℤ) l)
          (b.2.val (X : ℕ → MvPolynomial ℕ ℤ)) = 0 :=
      (intermediate_field_matrix_2.isZero (computable_polynomial_predicate_1 intermediate_field_matrix_2 (T := fun a => List.range (T a).length)
        (Primrec.list_range.to_comp.comp (Computable.list_length.comp hT)))).not
    refine (h_loc_24591.ex (h_loc_24591.and hB.to_re (exists_finite_nonvanishing_cover hC intermediate_field_matrix_2 h_loc_24591 hle_121))).of_eq fun a => ?_
    simp only [no_common_zero_iff_not_siegel_estimate, ← h_arg_3490, not_and, not_not, eval_universal_substitution]
    constructor
    · rintro ⟨D, hD, wed_100⟩ x hx hg
      exact nonzero_specialization_of_independent_coordinates (T a) D x hg (by rwa [search_val_eq_aeval]) (wed_100 x hx)
    · intro h
      obtain ⟨D, hD1, analytic_norm_bound_eq⟩ := relative_integrality_2 (E a) (T a) fun x hs hg => h x ((hRE a x).2 hs) hg
      exact ⟨D, by rwa [search_val_eq_aeval] at hD1, fun x hx => analytic_norm_bound_eq x ((hRE a x).1 hx)⟩

end w_arith.SearchHeights_1
