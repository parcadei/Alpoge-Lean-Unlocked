module
public import P.InvariantSiegelFamily_M34407

@[expose] public section

namespace w_arith.V.EffectiveForm_1.Pol_100
open MvPolynomial

private theorem effective_form_bound_mono {σ : Type} {e e' : ℕ} (hee : e ≤ e') {P : MvPolynomial σ ℤ} (hP : Bounded_1 e P) :
    Bounded_1 e' P :=
  ⟨hP.1.trans hee, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hee)⟩

private theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {e e' : ℕ} (hee : e ≤ e')
    (hx : Alg_102 e y x) : Alg_102 e' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, effective_form_bound_mono hee hb, hz⟩

private theorem prime_power_window_bounds_1 {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b ≤ G b := by
  have ten_101 : b + 2 < (b + 2) ^ (b + 2) := Nat.lt_pow_self (by omega)
  have hlo_168 := hG.2 b
  omega

private theorem double_add_one_le_prime_power_window {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : 2 * b + 1 ≤ G b := by
  have hsq : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hlo_168 := hG.2 b
  nlinarith

private theorem double_apply_le_lift {G G' : ℕ → ℕ} (h : Lift G G') (b : ℕ) : G (G b) ≤ G' b := by
  have hn : ∀ n, G^[2] b ≤ G^[n + 2] b := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [show n + 1 + 2 = (n + 2) + 1 by omega, Function.iterate_succ_apply' G (n + 2)]
      exact ih.trans (prime_power_window_bounds_1 h.1 _)
  exact (hn 97).trans (h.2 b)

private theorem coeff_coeff_sum_alg_equiv {α β : Type} (R : MvPolynomial (α ⊕ β) ℤ) (a : α →₀ ℕ) (b : β →₀ ℕ) :
    ((sumAlgEquiv ℤ α β R).coeff a).coeff b = R.coeff (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, b)) := by
  simp [sumAlgEquiv, AddMonoidAlgebra.curryAlgEquiv, AddMonoidAlgebra.curryRingEquiv,
    AddMonoidAlgebra.curryAddEquiv]

private theorem sum_exponents_sum_equiv {α β : Type} (a : α →₀ ℕ) (b : β →₀ ℕ) :
    ((Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, b)).sum fun _ e => e) =
      (a.sum fun _ e => e) + (b.sum fun _ e => e) := by
  simp [Finsupp.sumFinsuppAddEquivProdFinsupp, Finsupp.sum_sumElim]
  rfl

private theorem bounded_sum_equiv_coeff_2 {α β : Type} {e : ℕ} {R : MvPolynomial (α ⊕ β) ℤ} (hR : Bounded_1 e R)
    (a : α →₀ ℕ) : Bounded_1 e ((sumAlgEquiv ℤ α β R).coeff a) := by
  classical
  have hj : Function.Injective fun b : β →₀ ℕ => Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, b) := by
    intro b b' h
    have := congrArg (fun m => (Finsupp.sumFinsuppAddEquivProdFinsupp m).2) h
    simpa using this
  have hsupp : ∀ b ∈ ((sumAlgEquiv ℤ α β R).coeff a).support,
      Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, b) ∈ R.support := by
    intro b hb
    rw [mem_support_iff] at hb ⊢
    rwa [← coeff_coeff_sum_alg_equiv]
  refine ⟨Finset.sup_le fun b hb => ?_, ?_⟩
  · have h1 := (le_totalDegree (hsupp b hb)).trans hR.1
    rw [sum_exponents_sum_equiv] at h1
    omega
  · calc ∑ b ∈ ((sumAlgEquiv ℤ α β R).coeff a).support, (((sumAlgEquiv ℤ α β R).coeff a).coeff b).natAbs
          = ∑ m ∈ ((sumAlgEquiv ℤ α β R).coeff a).support.image
              (fun b => Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, b)), (R.coeff m).natAbs := by
          rw [Finset.sum_image hj.injOn]
          simp only [coeff_coeff_sum_alg_equiv]
      _ ≤ ∑ m ∈ R.support, (R.coeff m).natAbs := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Nat.zero_le _
          intro m hm
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hm
          exact hsupp b hb
      _ ≤ 2 ^ e := hR.2

private theorem bounded_rename_of_le {σ τ : Type} {e : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 e P) {f : σ → τ}
    (hf : Function.Injective f) : Bounded_1 e (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image (Finsupp.mapDomain_injective hf).injOn]
  simpa [coeff_rename_mapDomain f hf] using hP.2

private theorem exists_independent_subset_with_algebraic_element {ι K : Type} [Fintype ι] [Field K] [CharZero K] (z : ι → K)
    (hz : ¬ AlgebraicIndependent ℚ z) : ∃ (S : Finset ι) (i₀ : ι), i₀ ∉ S ∧ AlgebraicIndepOn ℚ z S ∧
      IsAlgebraic (Algebra.adjoin ℚ (z '' S)) (z i₀) := by
  classical
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun S : Finset ι => AlgebraicIndepOn ℚ z S) Finset.card
    ⟨∅, by simpa [AlgebraicIndepOn] using (algebraMap ℚ K).injective⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS hmax
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, i₀ ∉ S := by
    by_contra h
    push Not at h
    exact hz (hS.comp (fun i => ⟨i, h i⟩) fun i j hij => congrArg Subtype.val hij)
  refine ⟨S, i₀, hi₀, hS, ?_⟩
  by_contra trace_bound_of_entry_bounds
  have h_mem_1598 : AlgebraicIndepOn ℚ z (insert i₀ S : Finset ι) := by
    rw [Finset.coe_insert, AlgebraicIndepOn.insert_iff (by simpa using hi₀)]
    exact ⟨hS, trace_bound_of_entry_bounds⟩
  have := hmax _ h_mem_1598
  rw [Finset.card_insert_of_notMem hi₀] at this
  omega

theorem polynomial_jet_space_of_integrality_conditions : integral_span_lift := by
  intro G G' hL h_mem_1466 hC E g ι _ z hz h_linIndep_45
  classical
  obtain ⟨S, i₀, hi₀, hS, halg⟩ := exists_independent_subset_with_algebraic_element z h_linIndep_45
  set M := AlgebraicIndependent.matroid ℚ E.K
  set I : Set E.K := z '' S
  have h_loc_5625 : M.Indep I := AlgebraicIndependent.matroid_indep_iff.2 hS.image
  obtain ⟨J, blo_104, hIJ⟩ := h_loc_5625.subset_isBasis_of_subset (Set.subset_union_left (t := Set.range E.y))
  set Q : Set E.K := J \ I
  have h_ne_zero_775 : ∀ q ∈ Q, q ∈ Set.range E.y := fun q hq =>
    (blo_104.subset hq.1).resolve_left hq.2
  have : Fintype Q := ((Set.finite_range E.y).subset h_ne_zero_775).fintype
  have h_loc_1263 : M.Indep (Set.range E.y) :=
    AlgebraicIndependent.matroid_indep_iff.2 E.indep.to_subtype_range
  have h_loc_828 : (Set.range E.y).encard ≤ J.encard :=
    (h_loc_1263.encard_le_eRk_of_subset (Set.subset_union_right.trans blo_104.subset_closure)).trans
      ((M.eRk_closure_eq J).le.trans (M.eRk_le_encard J))
  have h_loc_3910 : (Set.range E.y).encard = Fintype.card E.τ := by
    rw [← Set.image_univ, E.indep.injective.injOn.encard_image, Set.encard_univ, ENat.card_eq_coe_fintype_card]
  have h_le_814 : I.encard ≤ S.card := by
    rw [← Set.encard_coe_eq_coe_finsetCard]
    exact Set.encard_image_le _ _
  have h_loc_11522 : Q.encard = Fintype.card Q := by
    rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_card]
  have h_le_3230 : J.encard ≤ I.encard + Q.encard := by
    calc J.encard ≤ (I ∪ Q).encard := Set.encard_le_encard fun x hx => by
          by_cases h : x ∈ I
          · exact Or.inl h
          · exact Or.inr ⟨hx, h⟩
      _ ≤ I.encard + Q.encard := Set.encard_union_le _ _
  have hcard : Fintype.card E.τ ≤ S.card + Fintype.card Q := by
    have h : (Fintype.card E.τ : ℕ∞) ≤ S.card + Fintype.card Q := by
      calc (Fintype.card E.τ : ℕ∞) = (Set.range E.y).encard := h_loc_3910.symm
        _ ≤ J.encard := h_loc_828
        _ ≤ I.encard + Q.encard := h_le_3230
        _ ≤ S.card + Fintype.card Q := by rw [h_loc_11522]; exact add_le_add h_le_814 le_rfl
    exact_mod_cast h
  have h_loc_23755 : Fintype.card Q ≤ Fintype.card E.τ := by
    have h : (Fintype.card Q : ℕ∞) ≤ Fintype.card E.τ := by
      rw [← h_loc_11522, ← h_loc_3910]
      exact Set.encard_le_encard h_ne_zero_775
    exact_mod_cast h
  have h_loc_11055 : AlgebraicIndepOn ℚ id J := AlgebraicIndependent.matroid_indep_iff.1 blo_104.indep
  have h_mem_1752 : AlgebraicIndependent ℚ (Sum.elim (fun q : Q => (q : E.K)) fun i : I => (i : E.K)) := by
    have hinj : Function.Injective
        (Sum.elim (fun q : Q => (⟨q, q.2.1⟩ : J)) fun i : I => (⟨i, hIJ i.2⟩ : J)) := by
      refine Function.Injective.sumElim ?_ ?_ ?_
      · intro a b h
        simp only [Subtype.mk.injEq] at h
        exact Subtype.ext h
      · intro a b h
        simp only [Subtype.mk.injEq] at h
        exact Subtype.ext h
      · intro q i h
        have h' : (q : E.K) = i := congrArg Subtype.val h
        exact q.2.2 (h' ▸ i.2)
    convert h_loc_11055.comp _ hinj using 1
    funext x
    cases x <;> rfl
  set R₀ := Algebra.adjoin ℚ (Set.range fun i : I => (i : E.K))
  set complex_transform_relation := Subalgebra.algebraicClosure R₀ E.K
  have h_loc_9388 : AlgebraicIndependent complex_transform_relation (fun q : Q => (q : E.K)) :=
    (AlgebraicIndependent.sumElim_iff.1 h_mem_1752).2.subalgebraAlgebraicClosure
  set v : Option S → E.K := fun o => o.elim (z i₀) fun s => z s
  set w : Q ⊕ Option S → E.K := Sum.elim (fun q => (q : E.K)) v
  have h_loc_24887 : ∀ t, Alg_102 (G g) E.y (E.y t) := (h_mem_1466 E g (z i₀) (z i₀) (hz.2.2 i₀) (hz.2.2 i₀)).2.2.2.2.1
  have h_le_7478 : g ≤ G g := prime_power_window_bounds_1 hL.1 g
  have hSc : S.card ≤ Fintype.card ι := Finset.card_le_univ S
  have h_le_5321 : Fintype.card E.τ < Fintype.card (Q ⊕ Option S) := by
    rw [Fintype.card_sum, Fintype.card_option, Fintype.card_coe]
    omega
  have h_le_4304 : Fintype.card (Q ⊕ Option S) ≤ G g := by
    rw [Fintype.card_sum, Fintype.card_option, Fintype.card_coe]
    have := double_add_one_le_prime_power_window hL.1 g
    have := hz.1
    have := hz.2.1
    omega
  have map_product_le_add_degree_1 : E.Inv_100 (G g) w := by
    refine ⟨hz.1.trans h_le_7478, h_le_4304, ?_⟩
    rintro (q | _ | s)
    · obtain ⟨t, ht⟩ := h_ne_zero_775 q q.2
      change Alg_102 (G g) E.y (q : E.K)
      rw [← ht]
      exact h_loc_24887 t
    · exact alg_111 h_le_7478 (hz.2.2 i₀)
    · exact alg_111 h_le_7478 (hz.2.2 s)
  obtain ⟨H, h_ne_zero_173, h_loc_24104, h_loc_9833⟩ := hC E (G g) (Q ⊕ Option S) w map_product_le_add_degree_1 h_le_5321
  have measure_consistency : sumAlgEquiv ℤ Q (Option S) H ≠ 0 :=
    (map_ne_zero_iff _ (sumAlgEquiv ℤ Q (Option S)).injective).2 h_ne_zero_173
  obtain ⟨a, ha⟩ := ne_zero_iff.1 measure_consistency
  have hcb : Bounded_1 (G (G g)) ((sumAlgEquiv ℤ Q (Option S) H).coeff a) := bounded_sum_equiv_coeff_2 h_loc_24104 a
  have h_mem_1201 : ∀ o, v o ∈ complex_transform_relation := by
    rintro (_ | s)
    · refine (Subalgebra.mem_algebraicClosure _ _).2 ?_
      change IsAlgebraic (Algebra.adjoin ℚ (Set.range fun i : I => (i : E.K))) (z i₀)
      rw [Subtype.range_coe]
      exact halg
    · exact (Subalgebra.mem_algebraicClosure _ _).2
        (isAlgebraic_algebraMap (⟨z s, Algebra.subset_adjoin ⟨⟨z s, Set.mem_image_of_mem z s.2⟩, rfl⟩⟩ : R₀))
  set φ : MvPolynomial (Option S) ℤ →ₐ[ℤ] complex_transform_relation := aeval fun o => ⟨v o, h_mem_1201 o⟩
  have hφ : ∀ p, (φ p : E.K) = aeval v p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C r => simp [φ]
    | add p q hp hq => simp [hp, hq]
    | mul_X p o hp => simp [hp, φ]
  have key : ∀ P : MvPolynomial (Q ⊕ Option S) ℤ,
      aeval (fun q : Q => (q : E.K)) (map (φ : MvPolynomial (Option S) ℤ →+* complex_transform_relation) (sumAlgEquiv ℤ Q (Option S) P)) =
        aeval w P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp =>
      rcases i with q | o
      · simp [hp, w]
      · simp [hp, w, φ]
  have is_unit_of_matrix_base_change : map (φ : MvPolynomial (Option S) ℤ →+* complex_transform_relation) (sumAlgEquiv ℤ Q (Option S) H) = 0 :=
    h_loc_9388.eq_zero_of_aeval_eq_zero _ (by rw [key]; exact h_loc_9833)
  have hvc : aeval v ((sumAlgEquiv ℤ Q (Option S) H).coeff a) = 0 := by
    have h := congrArg (fun P : MvPolynomial Q complex_transform_relation => P.coeff a) is_unit_of_matrix_base_change
    simp only [coeff_map] at h
    have h0 : φ ((sumAlgEquiv ℤ Q (Option S) H).coeff a) = 0 := by simpa using h
    rw [← hφ, h0, ZeroMemClass.coe_zero]
  set f : Option S → ι := fun o => o.elim i₀ Subtype.val
  have hf : Function.Injective f := by
    rintro (_ | ⟨s, hs⟩) (_ | ⟨s', hs'⟩) h
    · rfl
    · simp only [f, Option.elim_none, Option.elim_some] at h
      exact absurd (h ▸ hs') hi₀
    · simp only [f, Option.elim_none, Option.elim_some] at h
      exact absurd (h ▸ hs) hi₀
    · simp only [f, Option.elim_some] at h
      subst h
      rfl
  have hzf : z ∘ f = v := by
    funext o
    cases o <;> rfl
  refine ⟨rename f ((sumAlgEquiv ℤ Q (Option S) H).coeff a), ?_, ?_, ?_⟩
  · exact (map_ne_zero_iff _ (rename_injective f hf)).2 ha
  · exact effective_form_bound_mono (double_apply_le_lift hL g) (bounded_rename_of_le hcb hf)
  · rw [aeval_rename, hzf]
    exact hvc

end w_arith.V.EffectiveForm_1.Pol_100
