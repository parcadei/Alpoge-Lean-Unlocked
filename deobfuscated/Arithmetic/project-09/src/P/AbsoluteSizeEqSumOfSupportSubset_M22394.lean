import P.TendstoOfFlatValuationTransfer_M41219

noncomputable section

namespace w_arith.SearchHeights_1.variable_degree_bound

open MvPolynomial V.SchemeSetting_1 V.EffectiveForm_1

def mvp_100 {τ : Type} (P : MvPolynomial τ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem absolute_size_eq_sum_of_support_subset_1 {τ : Type} (P : MvPolynomial τ ℤ) {s : Finset (τ →₀ ℕ)} (h : P.support ⊆ s) :
    mvp_100 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]

theorem polynomial_absolute_size_add_le {τ : Type} (P Q : MvPolynomial τ ℤ) : mvp_100 (P + Q) ≤ mvp_100 P + mvp_100 Q := by
  classical
  have h1 := absolute_size_eq_sum_of_support_subset_1 P (Finset.subset_union_left (s₂ := Q.support))
  have h2 := absolute_size_eq_sum_of_support_subset_1 Q (Finset.subset_union_right (s₁ := P.support))
  rw [absolute_size_eq_sum_of_support_subset_1 (P + Q) support_add, h1, h2, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by
    rw [show (P + Q).coeff a = P.coeff a + Q.coeff a by simp]
    exact Int.natAbs_add_le _ _

theorem sum_nat_abs_coeff_neg {τ : Type} (P : MvPolynomial τ ℤ) : mvp_100 (-P) = mvp_100 P := by
  simp [mvp_100]

theorem sum_nat_abs_coeff_monomial_2 {τ : Type} (d : τ →₀ ℕ) : mvp_100 (monomial d (1 : ℤ)) = 1 := by
  classical
  simp [mvp_100, support_monomial]

theorem polynomial_absolute_size_rename {τ τ' : Type} {f : τ → τ'} (hf : Function.Injective f) (H : MvPolynomial τ ℤ) :
    mvp_100 (rename f H) = mvp_100 H := by
  classical
  unfold mvp_100
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  exact Finset.sum_congr rfl fun d _ => by rw [coeff_rename_mapDomain f hf]

theorem prod_eq_zero_or_monomial {τ : Type} (v : ℕ → MvPolynomial τ ℤ) (wed_100 : ∀ i, v i = 0 ∨ ∃ t, v i = X t)
    (L : List ℕ) : (L.map v).prod = 0 ∨
      ∃ d : τ →₀ ℕ, (L.map v).prod = monomial d 1 ∧ (d.sum fun _ e => e) = L.length := by
  induction L with
  | nil => exact Or.inr ⟨0, by simp, by simp⟩
  | cons i L ih =>
    rw [List.map_cons, List.prod_cons]
    rcases wed_100 i with h | ⟨t, ht⟩
    · exact Or.inl (by simp [h])
    rcases ih with h | ⟨d, hd, exists_weighted_homogeneous_monic_relation⟩
    · exact Or.inl (by simp [h])
    refine Or.inr ⟨Finsupp.single t 1 + d, by rw [ht, hd, X, monomial_mul_monomial, one_mul], ?_⟩
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), exists_weighted_homogeneous_monic_relation, Finsupp.sum_single_index rfl,
      List.length_cons]
    omega

theorem substituted_monomial_bounds {τ : Type} (v : ℕ → MvPolynomial τ ℤ) (wed_100 : ∀ i, v i = 0 ∨ ∃ t, v i = X t)
    (b : Bool) (L : List ℕ) :
    ((if b then -1 else 1) * (L.map v).prod).totalDegree ≤ L.length ∧
      mvp_100 ((if b then -1 else 1) * (L.map v).prod) ≤ 1 := by
  have h_loc_25190 : ∀ q : MvPolynomial τ ℤ, (if b then -1 else 1) * q = if b then -q else q := fun q => by
    cases b <;> simp
  rw [h_loc_25190]
  rcases prod_eq_zero_or_monomial v wed_100 L with h | ⟨d, hd, exists_weighted_homogeneous_monic_relation⟩
  · rw [h]; cases b <;> simp [mvp_100]
  · rw [hd]
    have h1 : (monomial d (1 : ℤ)).totalDegree ≤ L.length := by
      rw [totalDegree_monomial d one_ne_zero, exists_weighted_homogeneous_monic_relation]
    cases b
    · exact ⟨h1, (sum_nat_abs_coeff_monomial_2 d).le⟩
    · simp only [ite_true]
      rw [totalDegree_neg, sum_nat_abs_coeff_neg]
      exact ⟨h1, (sum_nat_abs_coeff_monomial_2 d).le⟩

theorem bounded_eval_variables {τ : Type} (c : Sea_100) (v : ℕ → MvPolynomial τ ℤ) (wed_100 : ∀ i, v i = 0 ∨ ∃ t, v i = X t) :
    Bounded_1 (SearchHeights_1.size c) (c.val v) := by
  have key : ∀ c : Sea_100, (c.val v).totalDegree ≤ SearchHeights_1.size c ∧ mvp_100 (c.val v) ≤ SearchHeights_1.size c := by
    intro c
    induction c with
    | nil => simp [Sea_100.val, SearchHeights_1.size, mvp_100]
    | cons m c ih =>
      have hv' : Sea_100.val v (m :: c) = (if m.1 then -1 else 1) * (m.2.map v).prod + Sea_100.val v c := by
        simp [Sea_100.val]
      have hs : SearchHeights_1.size (m :: c) = m.2.length + 1 + SearchHeights_1.size c := by
        simp [SearchHeights_1.size]
      obtain ⟨t1, t2⟩ := substituted_monomial_bounds v wed_100 m.1 m.2
      rw [hv', hs]
      refine ⟨(totalDegree_add _ _).trans (max_le (by omega) (by omega)), (polynomial_absolute_size_add_le _ _).trans (by omega)⟩
  exact ⟨(key c).1, (key c).2.trans (Nat.lt_two_pow_self).le⟩

theorem exists_computable_polynomial_enumeration (hC : bombieri_lang_height_bound_2) (hE : REPredClosure) : ∃ l : ℕ → List Sea_100, Computable l ∧
    ∀ s, ∀ n ≤ s, ∀ H : MvPolynomial (Fin n) ℤ, Bounded_1 s H → ∃ c ∈ l s, c.val X = rename Fin.val H := by
  obtain ⟨t1, mem_base_of_mem_dvr_localizations, h_loc_21032⟩ := hE.lists_of_length_1 (β := ℕ)
  obtain ⟨t2, height_pair_one, h_loc_14677⟩ := hE.lists_of_length_1 (β := Bool × List ℕ)
  refine ⟨fun s => (List.range (2 ^ s + 1)).flatMap fun k => t2 ([false, true].flatMap fun b =>
    ((List.range (s + 1)).flatMap fun k => t1 (List.range s, k)).map fun w => (b, w), k), by fun_prop, ?_⟩
  intro s n hn H hH
  obtain ⟨r, hr, hlen, hsupp⟩ := (hC [] []).2.2.2.2.2.2 (rename Fin.val H)
  refine ⟨r, ?_, hr⟩
  simp only [List.mem_flatMap, List.mem_range]
  refine ⟨r.length, ?_, (h_loc_14677 _ _ _).2 ⟨rfl, fun m hm => ?_⟩⟩
  · rw [hlen]
    have := polynomial_absolute_size_rename Fin.val_injective H
    unfold mvp_100 at this
    rw [this]
    exact Nat.lt_succ_of_le hH.2
  · obtain ⟨b, w⟩ := m
    have hm' := hsupp _ hm
    have h_loc_354 : w.length ≤ s := by
      have h1 := le_totalDegree hm'
      rw [show ((Multiset.toFinsupp (w : Multiset ℕ)).sum fun _ e => e) = w.length from
        Multiset.toFinsupp_sum_eq _] at h1
      exact h1.trans ((totalDegree_rename_le _ _).trans hH.1)
    have hw : ∀ i ∈ w, i < s := by
      classical
      intro i hi
      have hiv : i ∈ (rename Fin.val H).vars :=
        (mem_vars_iff_mem_support i).2 ⟨_, hm', by rw [Multiset.toFinsupp_support]; simpa using hi⟩
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (vars_rename Fin.val H hiv)
      exact j.isLt.trans_le hn
    simp only [List.mem_flatMap, List.mem_map, List.mem_cons, List.mem_range]
    exact ⟨b, by cases b <;> simp, w, ⟨w.length, Nat.lt_succ_of_le h_loc_354,
      (h_loc_21032 _ _ _).2 ⟨rfl, fun i hi => List.mem_range.2 (hw i hi)⟩⟩, rfl⟩

end w_arith.SearchHeights_1.variable_degree_bound
