module

public import P.FgAdjoinAndIsTranscendenceBasis_M67032

@[expose] public section

namespace w_arith.V.SchemeSetting_1

open Primrec

variable {α β γ σ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable σ]

private lemma primrec_list_all {f : α → List β} {g : α → β → Bool} (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec fun a => (f a).all (g a) :=
  (list_foldr (h := fun a p => g a p.1 && p.2) hf (const true)
    (Primrec.and.comp (hg.comp fst (fst.comp snd)) (snd.comp snd)).to₂).of_eq fun a => by
      induction f a <;> simp [*]

private lemma primrec_list_any {f : α → List β} {g : α → β → Bool} (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec fun a => (f a).any (g a) :=
  (list_foldr (h := fun a p => g a p.1 || p.2) hf (const false)
    (Primrec.or.comp (hg.comp fst (fst.comp snd)) (snd.comp snd)).to₂).of_eq fun a => by
      induction f a <;> simp [*]

private lemma primrec_list_count_pred {f : α → List β} {g : α → β → Bool} (hf : Primrec f)
    (hg : Primrec₂ g) : Primrec fun a => (f a).countP (g a) :=
  (list_foldr (h := fun a p => bif g a p.1 then p.2 + 1 else p.2) hf (const 0)
    (Primrec.cond (hg.comp fst (fst.comp snd)) (succ.comp (snd.comp snd))
      (snd.comp snd)).to₂).of_eq fun a => by
      induction f a with
      | nil => simp
      | cons b l ih => cases h : g a b <;> simp [h, ← ih]

private lemma primrec_filter {f : α → List β} {g : α → β → Bool} (hf : Primrec f)
    (hg : Primrec₂ g) : Primrec fun a => (f a).filter (g a) :=
  (list_foldr (h := fun a p => bif g a p.1 then p.1 :: p.2 else p.2) hf (const [])
    (Primrec.cond (hg.comp fst (fst.comp snd)) (list_cons.comp (fst.comp snd) (snd.comp snd))
      (snd.comp snd)).to₂).of_eq fun a => by
      induction f a with
      | nil => simp
      | cons b l ih => cases h : g a b <;> simp [h, ← ih]

private lemma primrec_beq [BEq β] [LawfulBEq β] : Primrec₂ fun a b : β => a == b := by
  classical
  exact (Primrec.eq.decide (α := β)).of_eq fun a b => by
    cases h : (a == b) <;> simp_all

private lemma primrec_list_count [BEq β] [LawfulBEq β] :
    Primrec₂ fun (l : List β) b => l.count b :=
  by
  have h : Primrec fun p : List β × β => p.1.countP fun x => x == p.2 :=
    primrec_list_count_pred fst ((primrec_beq (β := β)).comp₂ Primrec₂.right (snd.comp₂ Primrec₂.left))
  exact Primrec₂.mk (h.of_eq fun p => List.count_eq_countP.symm)

private lemma primrec_list_contains [BEq β] [LawfulBEq β] :
    Primrec₂ fun (l : List β) b => l.contains b :=
  by
  have h : Primrec fun p : List β × β => p.1.any fun x => p.2 == x :=
    primrec_list_any fst ((primrec_beq (β := β)).comp₂ (snd.comp₂ Primrec₂.left) Primrec₂.right)
  refine Primrec₂.mk (h.of_eq fun ⟨l, b⟩ => ?_)
  induction l with
  | nil => simp
  | cons x l ih => cases h : b == x <;> simp_all

private lemma primrec_erase [BEq β] [LawfulBEq β] :
    Primrec₂ fun (l : List β) b => l.erase b := by
  have h : Primrec fun p : List β × β => p.1.foldr
      (fun x q => (x :: q.1, bif x == p.2 then q.1 else x :: q.2)) (([] : List β), ([] : List β)) :=
    list_foldr fst (const ([], []))
      (pair (list_cons.comp (fst.comp snd) (fst.comp (snd.comp snd)))
        (Primrec.cond (primrec_beq.comp (fst.comp snd) (snd.comp fst)) (fst.comp (snd.comp snd))
          (list_cons.comp (fst.comp snd) (snd.comp (snd.comp snd))))).to₂
  refine Primrec₂.mk ((snd.comp h).of_eq fun p => ?_)
  obtain ⟨l, b⟩ := p
  suffices l.foldr (fun x q => (x :: q.1, bif x == b then q.1 else x :: q.2)) ([], []) =
      (l, l.erase b) by simp only [this]
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.foldr_cons, ih, List.erase_cons]
    cases h : x == b <;> simp

private lemma primrec_list_replicate : Primrec₂ fun (n : ℕ) (b : β) => List.replicate n b :=
  Primrec₂.mk <| (list_map (list_range.comp fst) (snd.comp₂ Primrec₂.left)).of_eq fun p => by
    simp [List.map_const']

private lemma primrec_list_zip_1 [Inhabited β] [Inhabited γ] :
    Primrec₂ fun (l : List β) (m : List γ) => l.zip m := by
  have h : Primrec fun p : List β × List γ => (List.range (min p.1.length p.2.length)).map
      fun i => (p.1.getI i, p.2.getI i) :=
    list_map (list_range.comp (nat_min.comp (list_length.comp fst) (list_length.comp snd)))
      (pair (list_getI.comp (fst.comp fst) snd) (list_getI.comp (snd.comp fst) snd)).to₂
  refine Primrec₂.mk (h.of_eq fun p => ?_)
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp [List.getI_eq_getElem _ (lt_of_lt_of_le h1 (min_le_left _ _)),
      List.getI_eq_getElem _ (lt_of_lt_of_le h1 (min_le_right _ _))]

private lemma primrec_zip_idx [Inhabited β] : Primrec fun l : List β => l.zipIdx :=
  (primrec_list_zip_1.comp Primrec.id (list_range.comp list_length)).of_eq fun l => by
    simp [List.zipIdx_eq_zip_range', List.range_eq_range']

private lemma primrec_zip_with [Inhabited β] [Inhabited γ] {f : α → List β} {g : α → List γ}
    {h : α → β → γ → σ} (hf : Primrec f) (hg : Primrec g)
    (hh : Primrec₂ fun a (p : β × γ) => h a p.1 p.2) :
    Primrec fun a => List.zipWith (h a) (f a) (g a) :=
  (list_map (primrec_list_zip_1.comp hf hg) hh).of_eq fun a => by
    generalize f a = l
    generalize g a = m
    induction l generalizing m with
    | nil => simp
    | cons x l ih => cases m <;> simp [ih]

private lemma primrec_sections : Primrec fun L : List (List β) => L.sections :=
  (list_foldr (h := fun _ p => p.2.flatMap fun s => p.1.map fun b => b :: s) Primrec.id
    (const [[]]) (list_flatMap (snd.comp snd) (list_map (fst.comp (snd.comp fst))
      (list_cons.comp₂ Primrec₂.right (snd.comp₂ Primrec₂.left))).to₂).to₂).of_eq fun L => by
    induction L with
    | nil => rfl
    | cons l L ih => simp only [id] at ih ⊢; simp_all [List.sections]

private lemma primrec_list_is_perm : Primrec₂ fun l m : List ℕ => l.isPerm m := by
  have h : Primrec₂ fun l m : List ℕ => (l ++ m).all fun x => l.count x == m.count x :=
    primrec_list_all (list_append.comp fst snd) (primrec_beq.comp₂
      (primrec_list_count.comp₂ (fst.comp₂ Primrec₂.left) Primrec₂.right)
      (primrec_list_count.comp₂ (snd.comp₂ Primrec₂.left) Primrec₂.right))
  refine h.of_eq fun l m => ?_
  rw [Bool.eq_iff_iff, List.isPerm_iff, List.perm_iff_count]
  simp only [List.all_eq_true, beq_iff_eq]
  constructor
  · intro H a
    by_cases ha : a ∈ l ++ m
    · exact H a ha
    · simp only [List.mem_append, not_or] at ha
      rw [List.count_eq_zero_of_not_mem ha.1, List.count_eq_zero_of_not_mem ha.2]
  · exact fun H a _ => H a


private lemma primrec_xor_append :
    Primrec₂ fun m m' : Bool × List ℕ => (xor m.1 m'.1, m.2 ++ m'.2) :=
  Primrec₂.mk <| pair ((dom_bool₂ xor).comp (fst.comp fst) (fst.comp snd))
    (list_append.comp (snd.comp fst) (snd.comp snd))

private lemma primrec_transcendence_basis_search : Primrec₂ Sea_100.fg_adjoin_and_is_transcendence_basis := by
  have h : Primrec fun p : Sea_100 × Sea_100 => p.1 ++ p.2.map fun m => (!m.1, m.2) :=
    list_append.comp fst (list_map snd (pair (Primrec.not.comp (fst.comp snd))
      (snd.comp snd)).to₂)
  exact Primrec₂.mk (h.of_eq fun _ => rfl)

private lemma primrec_mul_1 : Primrec₂ Sea_100.mul := by
  have h : Primrec fun p : Sea_100 × Sea_100 =>
      p.1.flatMap fun m => p.2.map fun m' => (xor m.1 m'.1, m.2 ++ m'.2) :=
    list_flatMap fst (list_map (snd.comp fst) (primrec_xor_append.comp (snd.comp fst) snd).to₂).to₂
  exact Primrec₂.mk (h.of_eq fun _ => rfl)

private lemma primrec_derivation_complexity : Primrec₂ Sea_100.derivation_complexity_bound := by
  have h : Primrec fun x : ℕ × Sea_100 =>
      x.2.flatMap fun m => List.replicate (m.2.count x.1) (m.1, m.2.erase x.1) :=
    list_flatMap snd (primrec_list_replicate.comp (primrec_list_count.comp (snd.comp snd) (fst.comp fst))
      (pair (fst.comp snd) (primrec_erase.comp (snd.comp snd) (fst.comp fst)))).to₂
  exact Primrec₂.mk (h.of_eq fun _ => rfl)

private lemma primrec_integer_dot_product : Primrec₂ Sea_100.dot_singleton_coordinate := by
  have h : Primrec fun x : List Sea_100 × List Sea_100 => (List.zipWith Sea_100.mul x.1 x.2).flatten :=
    list_flatten.comp (primrec_zip_with (h := fun _ => Sea_100.mul) fst snd
      (primrec_mul_1.comp (fst.comp snd) (snd.comp snd)).to₂)
  exact Primrec₂.mk (h.of_eq fun _ => rfl)

private lemma primrec_search_accepts : Primrec Sea_100.search_accepts := by
  have h : Primrec fun p : Sea_100 => p.all fun m =>
      p.countP (fun m' => m'.1 && m'.2.isPerm m.2) == p.countP fun m' => !m'.1 && m'.2.isPerm m.2 :=
    primrec_list_all .id (primrec_beq.comp
      (primrec_list_count_pred fst (Primrec.and.comp (fst.comp snd)
        (primrec_list_is_perm.comp (snd.comp snd) (snd.comp (snd.comp fst)))).to₂)
      (primrec_list_count_pred fst (Primrec.and.comp (Primrec.not.comp (fst.comp snd))
        (primrec_list_is_perm.comp (snd.comp snd) (snd.comp (snd.comp fst)))).to₂)).to₂
  exact h.of_eq fun _ => rfl

private lemma primrec_search_test : Primrec fun x : ℕ × List ℕ × Sea_100 => x.2.2.search_test x.1 x.2.1 := by
  have h : Primrec fun x : ℕ × List ℕ × Sea_100 =>
      x.2.2.all fun m => m.2.all fun i => decide (i < x.1) || x.2.1.contains i :=
    primrec_list_all (snd.comp snd) (primrec_list_all (snd.comp snd) (Primrec.or.comp
      (nat_lt.decide.comp snd (fst.comp (fst.comp fst)))
      (primrec_list_contains.comp (fst.comp (snd.comp (fst.comp fst))) snd)).to₂).to₂
  exact h.of_eq fun _ => rfl

private lemma primrec_polynomial_search : Primrec₂ Sea_100.search_accepts_1 := by
  have h : Primrec fun x : ℕ × Sea_100 => x.2.search_test x.1 [] && !x.2.search_accepts :=
    Primrec.and.comp (primrec_search_test.comp (pair fst (pair (const []) snd)))
      (Primrec.not.comp (primrec_search_accepts.comp snd))
  exact Primrec₂.mk (h.of_eq fun _ => rfl)

private lemma primrec_search_combine : Primrec₂ Sea_100.monic_of_monic_specializations := by
  have h : Primrec fun x : ℕ × List Sea_100 => (false, List.replicate x.2.length x.1) ::
      x.2.zipIdx.flatMap fun c => c.1.map fun m =>
        (m.1, m.2.filter (fun i => decide (i < x.1)) ++ List.replicate c.2 x.1) :=
    list_cons.comp (pair (const false) (primrec_list_replicate.comp (list_length.comp snd) fst))
      (list_flatMap (primrec_zip_idx.comp snd) (list_map (fst.comp snd) (pair (fst.comp snd)
        (list_append.comp
          (primrec_filter (snd.comp snd)
            (nat_lt.decide.comp snd (fst.comp (fst.comp (fst.comp fst)))).to₂)
          (primrec_list_replicate.comp (snd.comp (snd.comp fst)) (fst.comp (fst.comp fst))))).to₂).to₂)
  exact Primrec₂.mk (h.of_eq fun _ => rfl)

private instance height_space_primcodable : Primcodable height_space := inferInstance

private instance height_data_primcodable : Primcodable height_data := inferInstance

private lemma primrec_bihomogeneous_relations : Primrec height_space.exists_finite_bihomogeneous_relations :=
  (list_append.comp fst (fst.comp snd)).of_eq fun _ => rfl

private lemma primrec_height_chart : Primrec fun x : height_space × ℕ × ℕ => x.1.affine_chart_of_stalk_condition x.2.1 x.2.2 := by
  have complex_coordinate_components : Primrec fun x : height_space × ℕ × ℕ => x.1.2.1 := fst.comp (snd.comp fst)
  have valuation_bound_polynomial_eval : Primrec fun x : height_space × ℕ × ℕ => x.1.2.2.1 := fst.comp (snd.comp (snd.comp fst))
  have pj : Primrec fun x : height_space × ℕ × ℕ => x.1.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp (snd.comp fst)))
  have pt : Primrec fun x : height_space × ℕ × ℕ => x.1.2.2.2.2 :=
    snd.comp (snd.comp (snd.comp (snd.comp fst)))
  have function_subring_on : Primrec fun x : height_space × ℕ × ℕ => x.1.exists_finite_bihomogeneous_relations := primrec_bihomogeneous_relations.comp fst
  have pa : Primrec fun x : height_space × ℕ × ℕ => x.2.1 := fst.comp snd
  have residue_comparison_coordinate_transform : Primrec fun x : height_space × ℕ × ℕ => x.2.2 := snd.comp snd
  have c1 : Primrec fun x : height_space × ℕ × ℕ => x.1.1.length + x.2.1 == x.2.2 :=
    primrec_beq.comp (nat_add.comp (list_length.comp (fst.comp fst)) pa) residue_comparison_coordinate_transform
  have c2 : Primrec fun x : height_space × ℕ × ℕ => x.1.2.2.1.length == x.1.2.1.length :=
    primrec_beq.comp (list_length.comp valuation_bound_polynomial_eval) (list_length.comp complex_coordinate_components)
  have curve_point_vanishing_of_fiber_hypotheses : Primrec fun x : height_space × ℕ × ℕ => x.1.2.2.2.1.length == x.1.2.1.length :=
    primrec_beq.comp (list_length.comp pj) (list_length.comp complex_coordinate_components)
  have integer_ring_criterion_of_saturation : Primrec fun x : height_space × ℕ × ℕ => x.1.2.2.2.2.length == x.2.2 + 1 :=
    primrec_beq.comp (list_length.comp pt) (succ.comp residue_comparison_coordinate_transform)
  have curve_point_bound_of_auxiliary_bounds : Primrec fun x : height_space × ℕ × ℕ =>
      x.1.exists_finite_bihomogeneous_relations.all fun i => decide (x.2.2 < i) && x.1.exists_finite_bihomogeneous_relations.count i == 1 :=
    primrec_list_all function_subring_on (Primrec.and.comp (nat_lt.decide.comp (residue_comparison_coordinate_transform.comp fst) snd)
      (primrec_beq.comp (primrec_list_count.comp (function_subring_on.comp fst) snd) (const 1))).to₂
  have valuation_extension_of_approximation : Primrec fun x : height_space × ℕ × ℕ => x.1.2.2.1.all (Sea_100.search_test x.2.1 x.1.exists_finite_bihomogeneous_relations) :=
    primrec_list_all valuation_bound_polynomial_eval (primrec_search_test.comp (pair (pa.comp fst) (pair (function_subring_on.comp fst) snd))).to₂
  have polynomial_reduction_of_finite_count : Primrec fun x : height_space × ℕ × ℕ =>
      x.1.2.2.2.1.all fun c => c.all (Sea_100.search_test x.2.1 x.1.exists_finite_bihomogeneous_relations) :=
    primrec_list_all pj (primrec_list_all snd (primrec_search_test.comp
      (pair (pa.comp (fst.comp fst)) (pair (function_subring_on.comp (fst.comp fst)) snd))).to₂).to₂
  have polynomial_criterion_of_valuation_bounds : Primrec fun x : height_space × ℕ × ℕ => x.1.2.2.2.2.all fun t =>
      x.1.exists_finite_bihomogeneous_relations.contains t.1 && x.1.exists_finite_bihomogeneous_relations.contains t.2.1 && x.1.exists_finite_bihomogeneous_relations.contains t.2.2 :=
    primrec_list_all pt (Primrec.and.comp (Primrec.and.comp
      (primrec_list_contains.comp (function_subring_on.comp fst) (fst.comp snd))
      (primrec_list_contains.comp (function_subring_on.comp fst) (fst.comp (snd.comp snd))))
      (primrec_list_contains.comp (function_subring_on.comp fst) (snd.comp (snd.comp snd)))).to₂
  exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp c1 c2) curve_point_vanishing_of_fiber_hypotheses) integer_ring_criterion_of_saturation) curve_point_bound_of_auxiliary_bounds) valuation_extension_of_approximation) polynomial_reduction_of_finite_count) polynomial_criterion_of_valuation_bounds).of_eq
    fun _ => rfl

private lemma primrec_height_space_search : Primrec height_space.height_search_procedures := by
  have complex_coordinate_components : Primrec fun C : height_space => C.2.1 := fst.comp snd
  have valuation_bound_polynomial_eval : Primrec fun C : height_space => C.2.2.1 := fst.comp (snd.comp snd)
  have pj : Primrec fun C : height_space => C.2.2.2.1 := fst.comp (snd.comp (snd.comp snd))
  have pt : Primrec fun C : height_space => C.2.2.2.2 := snd.comp (snd.comp (snd.comp snd))
  have hA : Primrec fun C : height_space =>
      C.exists_finite_bihomogeneous_relations.map fun i => ([(false, [i, i + 1]), (true, [])] : Sea_100) :=
    list_map primrec_bihomogeneous_relations (list_cons.comp (pair (const false)
      (list_cons.comp snd (list_cons.comp (succ.comp snd) (const []))))
      (const [(true, [])])).to₂
  have hD : Primrec fun C : height_space =>
      C.2.2.1.zipIdx.flatMap fun r => C.2.2.2.1.zipIdx.map fun c =>
        (Sea_100.dot_singleton_coordinate (C.2.1.map fun l => r.1.derivation_complexity_bound l) c.1).fg_adjoin_and_is_transcendence_basis
          (if r.2 = c.2 then [(false, [])] else []) :=
    list_flatMap (primrec_zip_idx.comp valuation_bound_polynomial_eval) (list_map (primrec_zip_idx.comp (pj.comp fst))
      (primrec_transcendence_basis_search.comp
        (primrec_integer_dot_product.comp (list_map (complex_coordinate_components.comp (fst.comp fst))
          (primrec_derivation_complexity.comp snd (fst.comp (snd.comp (fst.comp fst)))).to₂) (fst.comp snd))
        (Primrec.ite (Primrec.eq.comp (snd.comp (snd.comp fst)) (snd.comp snd))
          (const [(false, [])]) (const []))).to₂).to₂
  have hE : Primrec fun C : height_space => C.2.2.2.2.zipIdx.map fun t =>
      ([(false, [t.1.2.1, t.2]), (true, [t.1.1]), (false, [t.1.2.2])] : Sea_100) :=
    list_map (primrec_zip_idx.comp pt) (list_cons.comp
      (pair (const false) (list_cons.comp (fst.comp (snd.comp (fst.comp snd)))
        (list_cons.comp (snd.comp snd) (const []))))
      (list_cons.comp (pair (const true) (list_cons.comp (fst.comp (fst.comp snd)) (const [])))
        (list_cons.comp (pair (const false)
          (list_cons.comp (snd.comp (snd.comp (fst.comp snd))) (const []))) (const [])))).to₂
  exact (list_append.comp (list_append.comp (list_append.comp hA valuation_bound_polynomial_eval) hD) hE).of_eq fun _ => rfl

private lemma primrec_height_equations : Primrec fun x : height_data × ℕ => x.1.equations x.2 := by
  have h : Primrec fun x : height_data × ℕ => x.1.1 :: x.1.2.1.zipIdx.map fun d =>
      (d.1.1.mul [(false, [x.2 + 1 + d.2])]).fg_adjoin_and_is_transcendence_basis d.1.2 :=
    list_cons.comp (fst.comp fst) (list_map (primrec_zip_idx.comp (fst.comp (snd.comp fst)))
      (primrec_transcendence_basis_search.comp (primrec_mul_1.comp (fst.comp (fst.comp snd))
        (list_cons.comp (pair (const false) (list_cons.comp
          (nat_add.comp (succ.comp (snd.comp fst)) (snd.comp snd)) (const []))) (const [])))
        (snd.comp (fst.comp snd))).to₂)
  exact h.of_eq fun _ => rfl

private lemma primrec_height_data_list : Primrec height_data.residue_subset_pairs := by
  have h : Primrec fun P : height_data => (P.2.2.1.map fun C => C.exists_finite_bihomogeneous_relations.map (· + 1)).sections :=
    primrec_sections.comp (list_map (fst.comp (snd.comp snd))
      (list_map (primrec_bihomogeneous_relations.comp snd) (succ.comp snd).to₂).to₂)
  exact h.of_eq fun _ => rfl

private lemma primrec_height_data_search : Primrec height_data.height_search_procedures := by
  have h : Primrec fun P : height_data => P.2.2.1.flatMap height_space.height_search_procedures ++
      P.2.2.2.1.map fun c => c.1.fg_adjoin_and_is_transcendence_basis c.2 :=
    list_append.comp (list_flatMap (fst.comp (snd.comp snd)) (primrec_height_space_search.comp snd).to₂)
      (list_map (fst.comp (snd.comp (snd.comp snd)))
        (primrec_transcendence_basis_search.comp (fst.comp snd) (snd.comp snd)).to₂)
  exact h.of_eq fun _ => rfl

private lemma primrec_height_check : Primrec fun x : height_data × ℕ × ℕ => x.1.check x.2.1 x.2.2 := by
  have pa : Primrec fun x : height_data × ℕ × ℕ => x.2.1 := fst.comp snd
  have residue_comparison_coordinate_transform : Primrec fun x : height_data × ℕ × ℕ => x.2.2 := snd.comp snd
  have pE : Primrec fun x : height_data × ℕ × ℕ => x.1.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp (snd.comp fst)))
  have h_loc_3339 : Primrec fun x : height_data × ℕ × ℕ => x.1.2.2.2.2 :=
    snd.comp (snd.comp (snd.comp (snd.comp fst)))
  have period_field_value : Primrec fun x : height_data × ℕ × ℕ => x.1.residue_subset_pairs := primrec_height_data_list.comp fst
  have local_property_of_uniform_presentations : Primrec fun x : height_data × ℕ × ℕ => x.1.height_search_procedures := primrec_height_data_search.comp fst
  have d1 : Primrec fun x : height_data × ℕ × ℕ => x.1.1.search_test (x.2.2 + 1) [] :=
    primrec_search_test.comp (pair (succ.comp residue_comparison_coordinate_transform) (pair (const []) (fst.comp fst)))
  have d2 : Primrec fun x : height_data × ℕ × ℕ =>
      x.1.2.1.all fun d => d.1.search_accepts_1 x.2.2 && d.2.search_test (x.2.2 + 1) [] :=
    primrec_list_all (fst.comp (snd.comp fst)) (Primrec.and.comp
      (primrec_polynomial_search.comp (residue_comparison_coordinate_transform.comp fst) (fst.comp snd))
      (primrec_search_test.comp (pair (succ.comp (residue_comparison_coordinate_transform.comp fst)) (pair (const []) (snd.comp snd))))).to₂
  have d3 : Primrec fun x : height_data × ℕ × ℕ => x.1.2.2.1.all (·.affine_chart_of_stalk_condition x.2.1 x.2.2) :=
    primrec_list_all (fst.comp (snd.comp (snd.comp fst)))
      (primrec_height_chart.comp (pair snd (pair (pa.comp fst) (residue_comparison_coordinate_transform.comp fst)))).to₂
  have analytic_complexity_bound : Primrec fun x : height_data × ℕ × ℕ => x.1.2.2.2.1.length == x.1.residue_subset_pairs.length :=
    primrec_beq.comp (list_length.comp pE) (list_length.comp period_field_value)
  have valuation_bound_of_zero_free_polydisc : Primrec fun x : height_data × ℕ × ℕ => (x.1.2.2.2.1.zip x.1.residue_subset_pairs).all fun c =>
      c.1.1.search_accepts_1 x.2.1 && c.1.2.search_test x.2.1 c.2 && c.1.2.all fun m => m.2.any (x.2.1 ≤ ·) :=
    primrec_list_all (primrec_list_zip_1.comp pE period_field_value) (Primrec.and.comp (Primrec.and.comp
      (primrec_polynomial_search.comp (pa.comp fst) (fst.comp (fst.comp snd)))
      (primrec_search_test.comp (pair (pa.comp fst) (pair (snd.comp snd) (snd.comp (fst.comp snd))))))
      (primrec_list_all (snd.comp (fst.comp snd)) (primrec_list_any (snd.comp snd)
        (nat_le.decide.comp (pa.comp (fst.comp (fst.comp fst))) snd).to₂).to₂)).to₂
  have derivation_six_eq_zero : Primrec fun x : height_data × ℕ × ℕ => x.1.2.2.2.2.length == x.1.height_search_procedures.length :=
    primrec_beq.comp (list_length.comp h_loc_3339) (list_length.comp local_property_of_uniform_presentations)
  have h_loc_23559 : Primrec fun x : height_data × ℕ × ℕ => (x.1.2.2.2.2.zip x.1.height_search_procedures).all fun q =>
      q.1.1.search_accepts_1 x.2.2 &&
        ((q.1.1.mul q.2).fg_adjoin_and_is_transcendence_basis (Sea_100.dot_singleton_coordinate q.1.2 (x.1.equations x.2.2))).search_accepts :=
    primrec_list_all (primrec_list_zip_1.comp h_loc_3339 local_property_of_uniform_presentations) (Primrec.and.comp
      (primrec_polynomial_search.comp (residue_comparison_coordinate_transform.comp fst) (fst.comp (fst.comp snd)))
      (primrec_search_accepts.comp (primrec_transcendence_basis_search.comp (primrec_mul_1.comp (fst.comp (fst.comp snd))
        (snd.comp snd)) (primrec_integer_dot_product.comp (snd.comp (fst.comp snd))
          (primrec_height_equations.comp (pair (fst.comp fst) (residue_comparison_coordinate_transform.comp fst))))))).to₂
  exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp (Primrec.and.comp d1 d2) d3) analytic_complexity_bound) valuation_bound_of_zero_free_polydisc) derivation_six_eq_zero) h_loc_23559).of_eq fun _ => rfl

private lemma primrec_list_operation : Primrec₂ check_height_data := by
  have p1 : Primrec fun x : (ℕ × ℕ × List Sea_100) × List height_data => x.1.1 := fst.comp fst
  have residue_comparison_coordinate_transform : Primrec fun x : (ℕ × ℕ × List Sea_100) × List height_data => x.1.1 + x.1.2.1 :=
    nat_add.comp p1 (fst.comp (snd.comp fst))
  have h : Primrec fun x : (ℕ × ℕ × List Sea_100) × List height_data =>
      ((Sea_100.monic_of_monic_specializations (x.1.1 + x.1.2.1) x.1.2.2).fg_adjoin_and_is_transcendence_basis
        (x.2.foldr (fun P q => P.1.mul q) [(false, [])])).search_accepts &&
        x.2.all (·.check x.1.1 (x.1.1 + x.1.2.1)) :=
    Primrec.and.comp (primrec_search_accepts.comp (primrec_transcendence_basis_search.comp
      (primrec_search_combine.comp residue_comparison_coordinate_transform (snd.comp (snd.comp fst)))
      (list_foldr snd (const [(false, [])])
        (primrec_mul_1.comp (fst.comp (fst.comp snd)) (snd.comp snd)).to₂)))
      (primrec_list_all snd (primrec_height_check.comp (pair snd (pair (p1.comp fst) (residue_comparison_coordinate_transform.comp fst)))).to₂)
  exact Primrec₂.mk (h.of_eq fun _ => rfl)

theorem height_search_primrec : primrec_height_index_test := by
  have h := option_casesOn (Primrec.decode (α := ℕ × ℕ × List Sea_100) |>.comp fst) (const true)
    (option_casesOn (Primrec.decode₂ (α := List height_data) |>.comp (snd.comp fst)) (const false)
      (primrec_list_operation.comp (snd.comp fst) snd).to₂).to₂
  refine Primrec₂.mk (h.of_eq fun x => ?_)
  unfold height_index_test
  dsimp only
  cases (Encodable.decode x.1 : Option (ℕ × ℕ × List Sea_100)) <;>
    cases Encodable.decode₂ (List height_data) x.2 <;> rfl

end w_arith.V.SchemeSetting_1
