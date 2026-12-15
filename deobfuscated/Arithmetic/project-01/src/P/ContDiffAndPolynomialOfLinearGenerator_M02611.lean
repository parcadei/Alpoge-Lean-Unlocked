import P.ExistsFractionOfAdjoinEq_M61258

set_option linter.unusedSectionVars false

namespace ind_102

open ind_102.K MvPolynomial

variable [Primcodable Alg_100] [val_166.ComputableAlgebraicArithmetic] {R : Type} [CommRing R] [Algebra R Alg_100] [ComputableRingEnumeration R]
  {I : Type 1} {Ω : I → Type} [∀ i, Field (Ω i)] {e : ∀ i, R →+* Ω i} {A B ι κ : Type}
  [Primcodable A] [Primcodable B]

variable {σ : Type} [Fintype σ] {S : A → Finset (MvPolynomial σ R)}
  {t : σ → A → ∀ i, (ι → Ω i) → Ω i}

section
omit [Primcodable Alg_100] [val_166.ComputableAlgebraicArithmetic]

variable (σ) in
noncomputable def multidegree_of_list (l : List ℕ) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun k => l.count (Fintype.equivFin σ k).1

theorem exponent_of_list_apply (l : List ℕ) (k : σ) : multidegree_of_list σ l k = l.count (Fintype.equivFin σ k).1 := rfl

end

omit [val_166.ComputableAlgebraicArithmetic] [Algebra R Alg_100] [ComputableRingEnumeration R] [Primcodable Alg_100] in
theorem bounded_monomial_representation_eq_var (k : σ) : exists_bounded_monomial_representation R σ (Fintype.equivFin σ k) = X k := by simp [exists_bounded_monomial_representation]

omit [val_166.ComputableAlgebraicArithmetic] [Algebra R Alg_100] [ComputableRingEnumeration R] [Primcodable Alg_100] in
theorem prod_variables_eq_monomial_2 (l : List ℕ) : (l.map (exists_bounded_monomial_representation R σ)).prod = monomial (multidegree_of_list σ l) 1 := by
  induction l with
  | nil => rw [show multidegree_of_list σ [] = 0 from Finsupp.ext fun _ => rfl]; rfl
  | cons n l ih =>
    rw [List.map_cons, List.prod_cons, ih]
    by_cases h : n < Fintype.card σ
    · obtain ⟨k, rfl⟩ : ∃ k, (Fintype.equivFin σ k).1 = n :=
        ⟨(Fintype.equivFin σ).symm ⟨n, h⟩, by simp⟩
      rw [bounded_monomial_representation_eq_var, X, monomial_mul_monomial, one_mul]
      congr 2
      ext j
      classical
      simp [exponent_of_list_apply, List.count_cons, Finsupp.single_apply, Fin.val_inj, add_comm]
    · rw [exists_bounded_monomial_representation, dif_neg h, one_mul]
      congr 2
      ext j
      rw [exponent_of_list_apply, exponent_of_list_apply, List.count_cons_of_ne]
      rintro rfl
      exact h (Fin.isLt _)

omit [val_166.ComputableAlgebraicArithmetic] in
theorem polynomial_projection_sum (m : projections_preserve_neg_eigenspace) :
    cont_diff_and_polynomial_of_linear_generators R σ m = (m.map fun t => monomial (multidegree_of_list σ t.1) (bounded_polynomial_projection t.2 : R)).sum := by
  simp only [cont_diff_and_polynomial_of_linear_generators, prod_variables_eq_monomial_2, C_mul_monomial, mul_one]

omit [Primcodable Alg_100] [val_166.ComputableAlgebraicArithmetic] in
theorem computable_list_count {l : A → List ℕ} (hl : Computable l) (n : ℕ) :
    Computable fun a => (l a).count n :=
  (val_166.tuple_height (val_166.computable_filter hl (h := fun _ b => decide (b = n))
    (val_166.computable_pred_eq Computable.snd (Computable.const n)).decide)).of_eq fun a => by
    rw [List.count_eq_countP, List.countP_eq_length_filter]
    congr 2

omit [Primcodable Alg_100] [val_166.ComputableAlgebraicArithmetic] in
theorem computable_finset_sum {f : σ → A → ℕ} (h : ∀ k, Computable (f k)) : Computable fun a => ∑ k, f k a := by
  classical
  induction (Finset.univ : Finset σ) using Finset.induction_on with
  | empty => exact Computable.const 0
  | insert k s hk ih => exact (val_166.add (h k) ih).of_eq fun a => by rw [Finset.sum_insert hk]

attribute [local irreducible] IsTerm DerivationPlaceConditions

section
variable {R' : Type} [CommRing R'] [Algebra R' Alg_100] [ComputableRingEnumeration R'] {f : ∀ i, R' →+* Ω i}

theorem is_term_polynomial_generators (hf : IsTerm e fun (n : ℕ) i (_ : ι → Ω i) => f i (bounded_polynomial_projection n)) {m : A → projections_preserve_neg_eigenspace}
    (hm : Computable m) (ht : ∀ k, IsTerm e (t k)) :
    IsTerm e fun a i x => eval₂ (f i) (fun k => t k a i x) (cont_diff_and_polynomial_of_linear_generators R' σ (m a)) :=
  (IsTerm.is_term_list_sum (F := fun y : A × List ℕ × ℕ => fun i x => f i (bounded_polynomial_projection y.2.2) *
      ∏ k, t k y.1 i x ^ y.2.1.count (Fintype.equivFin σ k).1)
    ((hf.comp (val_166.snd .snd)).mul (.is_term_prod fun k => ((ht k).comp .fst).pow
      (computable_list_count (val_166.exists_level_three_translate .snd) _))) hm).ideal_morphism_transport fun a i x => by
    rw [polynomial_projection_sum, ← coe_eval₂Hom, map_list_sum, List.map_map]
    refine congrArg _ (List.map_congr_left fun s _ => ?_)
    simp [eval₂_monomial, Finsupp.prod_fintype, exponent_of_list_apply]

theorem polynomial_zero_place_conditions (hf : IsTerm e fun (n : ℕ) i (_ : ι → Ω i) => f i (bounded_polynomial_projection n))
    {S : A → Finset (MvPolynomial σ R')} (h : LieSupportProjector S) (ht : ∀ k, IsTerm e (t k)) :
    DerivationPlaceConditions e fun a i x => ∀ m ∈ S a, eval₂ (f i) (fun k => t k a i x) m = 0 := by
  obtain ⟨L, hL, k⟩ := h
  have h0 := is_term_polynomial_generators (t := fun k (y : A × projections_preserve_neg_eigenspace) => t k y.1) (m := fun y => y.2) hf .snd
    fun k => (ht k).comp (g := fun y : A × projections_preserve_neg_eigenspace => y.1) .fst
  have h1 := (h0.eq IsTerm.exists_bounded_local_ideal_expansion).uniform_padic_forall_list hL
  exact h1.congr fun a i x => by simp [k, mem_of_degree_and_coeff_bounds]

theorem dependent_polynomial_term_condition {J : Type} [Fintype J] {d : J → Type} [∀ j, Fintype (d j)]
    (hf : IsTerm e fun (n : ℕ) i (_ : ι ⊕ J → Ω i) => f i (bounded_polynomial_projection n))
    {S : A → Finset (MvPolynomial (Σ j, d j) R')} {t : A → ∀ i, (ι → Ω i) → ∀ j, d j → Ω i}
    (h : LieSupportProjector S) (ht : ∀ j k, IsTerm e fun a i x => t a i x j k) :
    DerivationPlaceConditions e fun a i x => satisfies_polynomial_system (f i) (S a) (t a i x) := by
  have h0 := polynomial_zero_place_conditions hf h fun y : Σ j, d j =>
    (IsTerm.exists_complex_lattice_realization (Sum.inr y.1)).mul ((ht y.1 y.2).exists_integral_reindexing Sum.inl)
  exact DerivationPlaceConditions.all (P := fun a i x (c : J → Ω i) =>
    ∀ m ∈ S a, eval₂ (f i) (fun y => c y.1 * t a i x y.1 y.2) m = 0) h0

end

theorem constant_projection_is_term : IsTerm e fun (n : ℕ) i (_ : ι → Ω i) => e i (bounded_polynomial_projection n) := .algebraic_relation_of_cofinite_specializations ComputableRingEnumeration.comp

theorem is_term_bounded_projection {e : ∀ i, Alg_100 →+* Ω i} :
    IsTerm e fun (n : ℕ) i (_ : ι → Ω i) => ((e i).comp (algebraMap R Alg_100)) (bounded_polynomial_projection n) :=
  IsTerm.algebraic_relation_of_cofinite_specializations (c := fun n => algebraMap R Alg_100 (bounded_polynomial_projection n)) ComputableRingEnumeration.comp

theorem is_term_list_get_default {σ : Type} {t : σ → A → ∀ i, (ι → Ω i) → Ω i} (ht : ∀ k, IsTerm e (t k)) (l : List σ)
    {n : A → ℕ} (hn : Computable n) :
    IsTerm e fun a i x => (l.map fun k => t k a i x).getD (n a) 0 := by
  induction l generalizing n with
  | nil => exact IsTerm.exists_bounded_local_ideal_expansion.ideal_morphism_transport fun _ _ _ => by simp
  | cons k l ih =>
    refine (IsTerm.computable_ite (val_166.computable_pred_eq hn (.const 0)) (ht k) (ih (val_166.fg_adjoin_and_is_transcendence_basis hn (.const 1)))).ideal_morphism_transport fun a i x => ?_
    cases n a <;> simp

theorem polynomial_encoding_surjective_1 : Function.Surjective (cont_diff_and_polynomial_of_linear_generators R σ) := fun p => by
  induction p using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨n, rfl⟩ := ComputableRingEnumeration.surj a
    exact ⟨[([], n)], by simp [cont_diff_and_polynomial_of_linear_generators]⟩
  | add p q h k =>
    obtain ⟨m, rfl⟩ := h
    obtain ⟨m', rfl⟩ := k
    exact ⟨m ++ m', by simp [cont_diff_and_polynomial_of_linear_generators]⟩
  | mul_X p k h =>
    obtain ⟨m, rfl⟩ := h
    refine ⟨m.map fun t => ((Fintype.equivFin σ k).1 :: t.1, t.2), ?_⟩
    rw [cont_diff_and_polynomial_of_linear_generators, cont_diff_and_polynomial_of_linear_generators, ← List.sum_map_mul_right, List.map_map]
    refine congrArg _ (List.map_congr_left fun s _ => ?_)
    simp only [Function.comp_apply, List.map_cons, List.prod_cons, bounded_monomial_representation_eq_var]
    ring

theorem polynomial_encoding_surjective : Function.Surjective (mem_of_degree_and_coeff_bounds R σ) := fun S => by
  obtain ⟨L, hL⟩ := (polynomial_encoding_surjective_1 (R := R) (σ := σ)).list_map S.toList
  exact ⟨L, by ext; simp [mem_of_degree_and_coeff_bounds, hL]⟩

theorem total_degree_le_sum_lengths (m : projections_preserve_neg_eigenspace) : (cont_diff_and_polynomial_of_linear_generators R σ m).totalDegree ≤ (m.map fun t => t.1.length).sum := by
  have := (algebraMap R Alg_100).domain_nontrivial
  have h : ∀ l : List ℕ, (l.map (exists_bounded_monomial_representation R σ)).prod.totalDegree ≤ l.length := fun l => by
    induction l with
    | nil => simp
    | cons n l ih =>
      rw [List.map_cons, List.prod_cons, List.length_cons, add_comm]
      refine (totalDegree_mul _ _).trans (add_le_add ?_ ih)
      unfold exists_bounded_monomial_representation
      split_ifs <;> simp
  induction m with
  | nil => simp [cont_diff_and_polynomial_of_linear_generators]
  | cons s m ih =>
    rw [cont_diff_and_polynomial_of_linear_generators, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    refine (totalDegree_add _ _).trans (max_le (le_add_right ((totalDegree_mul _ _).trans ?_))
      (le_add_left ih))
    rw [totalDegree_C, zero_add]
    exact h _

theorem LieSupportProjector.analytic_at_matrix_of : LieSupportProjector (mem_of_degree_and_coeff_bounds R σ) := ⟨_, Computable.id, fun _ => rfl⟩

theorem LieSupportProjector.const (S : Finset (MvPolynomial σ R)) : LieSupportProjector fun _ : A => S :=
  let ⟨L, h⟩ := polynomial_encoding_surjective S
  ⟨_, Computable.const L, fun _ => h.symm⟩

theorem LieSupportProjector.comp (h : LieSupportProjector S) {g : B → A} (hg : Computable g) : LieSupportProjector fun b => S (g b) :=
  let ⟨_, hL, k⟩ := h
  ⟨_, hL.comp hg, fun _ => k _⟩

theorem IsTerm.cont_diff_and_polynomial_of_linear_generators {m : A → projections_preserve_neg_eigenspace} (hm : Computable m) (ht : ∀ k, IsTerm e (t k)) :
    IsTerm e fun a i x => eval₂ (e i) (fun k => t k a i x) (ind_102.cont_diff_and_polynomial_of_linear_generators R σ (m a)) :=
  is_term_polynomial_generators constant_projection_is_term hm ht

theorem IsTerm.bounded_of_pderiv_relations {m : A → projections_preserve_neg_eigenspace} (hm : Computable m) (ht : ∀ k, IsTerm e (t k)) (j : σ) :
    IsTerm e fun a i x => eval₂ (e i) (fun k => t k a i x) (MvPolynomial.pderiv j (ind_102.cont_diff_and_polynomial_of_linear_generators R σ (m a))) := by
  classical
  refine (IsTerm.is_term_list_sum (F := fun y : A × List ℕ × ℕ => fun i x => e i (bounded_polynomial_projection y.2.2) *
      (y.2.1.count (Fintype.equivFin σ j).1 : ℕ) *
      ∏ k, t k y.1 i x ^ (y.2.1.count (Fintype.equivFin σ k).1 - Finsupp.single j 1 k))
    (((constant_projection_is_term.comp (val_166.snd .snd)).mul (.linear_differential_operator_identity (computable_list_count (val_166.exists_level_three_translate .snd) _))).mul
      (.is_term_prod fun k => ((ht k).comp .fst).pow
      (val_166.fg_adjoin_and_is_transcendence_basis (computable_list_count (val_166.exists_level_three_translate .snd) _) (.const _)))) hm).ideal_morphism_transport fun a i x => ?_
  rw [polynomial_projection_sum, map_list_sum, ← coe_eval₂Hom, map_list_sum, List.map_map, List.map_map]
  refine congrArg _ (List.map_congr_left fun s _ => ?_)
  simp [pderiv_monomial, eval₂_monomial, Finsupp.prod_fintype, exponent_of_list_apply]

theorem IsTerm.map_pow_and_aeval_of_map_mul_right {σ : Type} (p : MvPolynomial σ R) {t : σ → A → ∀ i, (ι → Ω i) → Ω i}
    (ht : ∀ k, IsTerm e (t k)) : IsTerm e fun a i x => eval₂ (e i) (fun k => t k a i x) p := by
  induction p using MvPolynomial.induction_on with
  | C c => exact (IsTerm.algebraic_relation_of_cofinite_specializations (c := fun _ => c) (.const _)).ideal_morphism_transport fun _ _ _ => by simp
  | add p q h k => exact (h.add k).ideal_morphism_transport fun _ _ _ => by simp
  | mul_X p n h => exact (h.mul (ht n)).ideal_morphism_transport fun _ _ _ => by simp

theorem IsTerm.is_term_of_polynomial {e : ∀ i, Alg_100 →+* Ω i} {m : A → projections_preserve_neg_eigenspace} (hm : Computable m) (ht : ∀ k, IsTerm e (t k)) :
    IsTerm e fun a i x => eval₂ ((e i).comp (algebraMap R Alg_100)) (fun k => t k a i x) (ind_102.cont_diff_and_polynomial_of_linear_generators R σ (m a)) :=
  is_term_polynomial_generators is_term_bounded_projection hm ht

theorem DerivationPlaceConditions.eq_zero_of_infinite_zeros_fwd_diff (h : LieSupportProjector S) (ht : ∀ k, IsTerm e (t k)) :
    DerivationPlaceConditions e fun a i x => ∀ m ∈ S a, eval₂ (e i) (fun k => t k a i x) m = 0 :=
  polynomial_zero_place_conditions constant_projection_is_term h ht

section
variable {J : Type} [Fintype J] {d : J → Type} [∀ j, Fintype (d j)]
  {S : A → Finset (MvPolynomial (Σ j, d j) R)} {t : A → ∀ i, (ι → Ω i) → ∀ j, d j → Ω i}

theorem DerivationPlaceConditions.prime_ideal_matrix_lift (h : LieSupportProjector S) (ht : ∀ j k, IsTerm e fun a i x => t a i x j k) :
    DerivationPlaceConditions e fun a i x => satisfies_polynomial_system (e i) (S a) (t a i x) :=
  dependent_polynomial_term_condition constant_projection_is_term h ht

theorem DerivationPlaceConditions.satisfies_system_after_base_change {e : ∀ i, Alg_100 →+* Ω i} (h : LieSupportProjector S) (ht : ∀ j k, IsTerm e fun a i x => t a i x j k) :
    DerivationPlaceConditions e fun a i x => satisfies_polynomial_system ((e i).comp (algebraMap R Alg_100)) (S a) (t a i x) :=
  dependent_polynomial_term_condition is_term_bounded_projection h ht

end

theorem computable_weighted_homogeneity {M : Type} [Fintype M] (w : σ → M → ℕ) : ComputablePred fun x : projections_preserve_neg_eigenspace × List ℕ =>
    IsWeightedHomogeneous w (cont_diff_and_polynomial_of_linear_generators R σ x.1) fun j => x.2.getD (Fintype.equivFin M j) 0 := by
  have h1 : Computable fun y : (projections_preserve_neg_eigenspace × List ℕ) × List ℕ × ℕ => (y.1.1.map fun s =>
      if ∀ k, s.1.count (Fintype.equivFin σ k).1 = y.2.1.count (Fintype.equivFin σ k).1 then
        algebraMap R Alg_100 (bounded_polynomial_projection s.2) else 0).sum :=
    val_166.quot_of_size_sum (val_166.map (val_166.exists_level_three_translate .fst) (val_166.computable_ite (val_166.computable_pred_forall_finite fun k => val_166.computable_pred_eq (computable_list_count (val_166.exists_level_three_translate .snd) _)
      (computable_list_count (val_166.exists_level_three_translate (val_166.snd .fst)) _)) (ComputableRingEnumeration.comp.comp (val_166.snd .snd)) (.const 0)))
  refine (val_166.computable_pred_forall_mem_list (r := fun (x : projections_preserve_neg_eigenspace × List ℕ) (y : List ℕ × ℕ) => ¬ (x.1.map fun s =>
      if ∀ k, s.1.count (Fintype.equivFin σ k).1 = y.1.count (Fintype.equivFin σ k).1 then
        algebraMap R Alg_100 (bounded_polynomial_projection s.2) else 0).sum = 0 →
      ∀ j, ∑ k, y.1.count (Fintype.equivFin σ k).1 * w k j = x.2.getD (Fintype.equivFin M j) 0)
    (val_166.computable_pred_imp (val_166.computable_pred_eq h1 (.const 0)).not (val_166.computable_pred_forall_finite fun j => val_166.computable_pred_eq
    (computable_finset_sum fun k => val_166.mul (computable_list_count (val_166.exists_level_three_translate .snd) (Fintype.equivFin σ k).1) (.const (w k j)))
    (val_166.computable_list_get_default (val_166.snd .fst) (.const (Fintype.equivFin M j).1) (.const 0)))) .fst).of_eq
    fun ⟨m, v⟩ => ?_
  classical
  have c : ∀ d, (cont_diff_and_polynomial_of_linear_generators R σ m).coeff d =
      (m.map fun s => if multidegree_of_list σ s.1 = d then (bounded_polynomial_projection s.2 : R) else 0).sum := fun d => by
    rw [polynomial_projection_sum, ← lcoeff_apply (R := R), map_list_sum, List.map_map]
    exact congrArg _ (List.map_congr_left fun s _ => coeff_monomial _ _ _)
  have c' : ∀ l : List ℕ, (m.map fun s =>
      if ∀ k, s.1.count (Fintype.equivFin σ k).1 = l.count (Fintype.equivFin σ k).1 then
        algebraMap R Alg_100 (bounded_polynomial_projection s.2) else 0).sum = 0 ↔ (cont_diff_and_polynomial_of_linear_generators R σ m).coeff (multidegree_of_list σ l) = 0 := fun l => by
    rw [← map_eq_zero_iff _ (ComputableRingEnumeration.inj (R := R)), c, map_list_sum, List.map_map]
    refine Eq.congr_left (congrArg _ (List.map_congr_left fun s _ => ?_))
    simp only [Function.comp_apply, Finsupp.ext_iff, exponent_of_list_apply]
    split_ifs <;> simp
  have wt : ∀ l : List ℕ, (∀ j, ∑ k, l.count (Fintype.equivFin σ k).1 * w k j =
      v.getD (Fintype.equivFin M j) 0) ↔
      Finsupp.weight w (multidegree_of_list σ l) = fun j => v.getD (Fintype.equivFin M j) 0 := fun l => by
    simp [_root_.funext_iff, Finsupp.weight_apply, Finsupp.sum_fintype, exponent_of_list_apply]
  simp only [c', wt]
  refine ⟨fun h d hd => ?_, fun h s _ k => h k⟩
  obtain ⟨s, hs, rfl⟩ : ∃ s ∈ m, multidegree_of_list σ s.1 = d := by
    by_contra k
    refine hd ((c d).trans (List.sum_eq_zero fun x hx => ?_))
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
    exact if_neg fun e => k ⟨s, hs, e⟩
  exact h s hs hd

end ind_102
