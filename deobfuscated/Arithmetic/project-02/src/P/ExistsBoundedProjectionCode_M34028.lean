import P.OrderedRootData_M33554
noncomputable section
namespace w_arith.EffectiveForm_1
namespace MvPolynomialHomogeneous
open MvPolynomial V.SchemeSetting_1 SearchHeights_1 Encodable

theorem encode_list_cons_1 {β : Type} [Encodable β] (a : β) (l : List β) :
    encode (a :: l) = Nat.pair (encode a) (encode l) + 1 := encode_list_cons a l

theorem derivation_minor_term {β : Type} [Encodable β] (l : List β) :
    l.length ≤ encode l ∧ ∀ a ∈ l, encode a < encode l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [encode_list_cons_1]
    have h1 := Nat.right_le_pair (encode a) (encode l)
    refine ⟨by simp only [List.length_cons]; omega, fun b hb => ?_⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · have := Nat.left_le_pair (encode b) (encode l); omega
    · have := ih.2 b hb; omega

theorem exists_bounded_projection_code (c : Sea_100) : c.length ≤ encode c ∧ ∀ m ∈ c, m.2.length ≤ encode c ∧ ∀ i ∈ m.2, i < encode c := by
  refine ⟨(derivation_minor_term c).1, fun m hm => ?_⟩
  have h1 := (derivation_minor_term c).2 m hm
  have h2 : encode m.2 ≤ encode m := by
    obtain ⟨s, l⟩ := m
    rw [encode_prod_val]; exact Nat.right_le_pair _ _
  refine ⟨by have := (derivation_minor_term m.2).1; omega, fun i hi => ?_⟩
  have := (derivation_minor_term m.2).2 i hi
  rw [encode_nat] at this
  omega

def F (b n : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun _ s => (s + b + 1) * (s + b + 1) + 1) n

theorem growth_succ (b n : ℕ) : F b (n + 1) = (F b n + b + 1) * (F b n + b + 1) + 1 := rfl

theorem encoding_bound_mono (b : ℕ) : Monotone (F b) :=
  monotone_nat_of_le_succ fun n => by
    rw [growth_succ]
    have := Nat.le_mul_self (F b n + b + 1)
    omega

theorem computable_diagonal_encoding_bound : Computable fun b => F b b := by
  have S : Computable fun p : ℕ × ℕ × ℕ => p.2.2 + p.1 + 1 :=
    Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      Computable.fst) (Computable.const 1)
  have := Computable.nat_rec (f := fun b : ℕ => b) (g := fun _ => 0)
    (h := fun b (p : ℕ × ℕ) => (p.2 + b + 1) * (p.2 + b + 1) + 1) Computable.id (Computable.const 0)
    (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp S S) (Computable.const 1)).to₂
  exact this.of_eq fun _ => rfl

theorem encode_list_le {β : Type} [Encodable β] (b : ℕ) (l : List β) (h : ∀ a ∈ l, encode a ≤ b) :
    encode l ≤ F b l.length := by
  induction l with
  | nil => simp [F]
  | cons a l ih =>
    rw [encode_list_cons_1, List.length_cons, growth_succ]
    have h1 := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have h2 := h a List.mem_cons_self
    have h3 := Nat.pair_lt_max_add_one_sq (encode a) (encode l)
    have h4 : max (encode a) (encode l) + 1 ≤ F b l.length + b + 1 := by
      have : max (encode a) (encode l) ≤ F b l.length + b := max_le (by omega) (by omega)
      omega
    have h5 := Nat.mul_le_mul h4 h4
    rw [sq] at h3
    omega

theorem val_congr_of_eq_on_support {R : Type} [CommRing R] (c : Sea_100) (x x' : ℕ → R) (h : ∀ m ∈ c, ∀ i ∈ m.2, x i = x' i) :
    c.val x = c.val x' := by
  unfold Sea_100.val
  congr 1
  refine List.map_congr_left fun m hm => ?_
  rw [List.map_congr_left (h m hm)]

def exists_quartic_decomposition {V : Type} (p : MvPolynomial V ℤ) : ℕ := ∑ m ∈ p.support, (p.coeff m).natAbs

theorem coefficient_mass_eq_sum_nat_abs {V : Type} (r : MvPolynomial V ℤ) {s : Finset (V →₀ ℕ)} (hs : r.support ⊆ s) :
    exists_quartic_decomposition r = ∑ m ∈ s, (r.coeff m).natAbs :=
  Finset.sum_subset hs fun m _ hm => by simp [notMem_support_iff.1 hm]

theorem quartic_measure_add_le {V : Type} (p q : MvPolynomial V ℤ) : exists_quartic_decomposition (p + q) ≤ exists_quartic_decomposition p + exists_quartic_decomposition q := by
  classical
  rw [coefficient_mass_eq_sum_nat_abs _ support_add, coefficient_mass_eq_sum_nat_abs p Finset.subset_union_left, coefficient_mass_eq_sum_nat_abs q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  exact Int.natAbs_add_le (p.coeff m) (q.coeff m)

theorem monomial_height_le {V : Type} (d : V →₀ ℕ) (k : ℤ) : exists_quartic_decomposition (monomial d k) ≤ k.natAbs := by
  classical
  rw [coefficient_mass_eq_sum_nat_abs _ support_monomial_subset, Finset.sum_singleton, coeff_monomial]
  simp

theorem product_zero_or_monomial {V : Type} (L : List (MvPolynomial V ℤ)) (h : ∀ p ∈ L, p = 0 ∨ ∃ t, p = X t) :
    L.prod = 0 ∨ ∃ d, L.prod = monomial d 1 := by
  induction L with
  | nil => exact Or.inr ⟨0, by simp⟩
  | cons p L ih =>
    rw [List.prod_cons]
    rcases h p List.mem_cons_self with rfl | ⟨t, rfl⟩
    · simp
    · rcases ih fun q hq => h q (List.mem_cons_of_mem _ hq) with h0 | ⟨d, hd⟩
      · simp [h0]
      · exact Or.inr ⟨Finsupp.single t 1 + d, by rw [hd, X, monomial_mul_monomial, one_mul]⟩

theorem substituted_monomial_bounds {V : Type} (s : Bool) (L : List (MvPolynomial V ℤ)) (h : ∀ p ∈ L, p = 0 ∨ ∃ t, p = X t) :
    ((if s then -1 else 1) * L.prod).totalDegree ≤ L.length ∧ exists_quartic_decomposition ((if s then -1 else 1) * L.prod) ≤ 1 := by
  have hs : ((if s then -1 else 1) : MvPolynomial V ℤ).totalDegree = 0 := by
    cases s <;> simp
  refine ⟨(totalDegree_mul _ _).trans ?_, ?_⟩
  · rw [hs, zero_add]
    refine (totalDegree_list_prod L).trans ?_
    have := List.sum_le_length_nsmul (L.map totalDegree) 1 (by
      simp only [List.mem_map]
      rintro _ ⟨p, hp, rfl⟩
      rcases h p hp with rfl | ⟨t, rfl⟩
      · simp
      · simp [totalDegree_X])
    simpa using this
  · rcases product_zero_or_monomial L h with h0 | ⟨d, hd⟩
    · simp [h0, exists_quartic_decomposition]
    · rw [hd]
      cases s
      · simpa using monomial_height_le d 1
      · have : (-1 : MvPolynomial V ℤ) * monomial d 1 = monomial d (-1) := by
          rw [neg_one_mul, map_neg]
        simpa [this] using monomial_height_le d (-1)

theorem total_degree_and_length_bound {V : Type} (c : Sea_100) (y : ℕ → MvPolynomial V ℤ) (hy : ∀ i, y i = 0 ∨ ∃ t, y i = X t)
    (B : ℕ) (hB : ∀ m ∈ c, m.2.length ≤ B) : (c.val y).totalDegree ≤ B ∧ exists_quartic_decomposition (c.val y) ≤ c.length := by
  induction c with
  | nil => simp [Sea_100.val, exists_quartic_decomposition]
  | cons m c ih =>
    have ih := ih fun m' hm' => hB m' (List.mem_cons_of_mem _ hm')
    have com_102 : Sea_100.val y (m :: c) = (if m.1 then -1 else 1) * (m.2.map y).prod + Sea_100.val y c := by
      simp only [Sea_100.val, List.map_cons, List.sum_cons]
    rw [com_102]
    obtain ⟨t1, t2⟩ := substituted_monomial_bounds m.1 (m.2.map y) (by
      simp only [List.mem_map]
      rintro _ ⟨i, _, rfl⟩
      exact hy i)
    have hm := hB m List.mem_cons_self
    rw [List.length_map] at t1
    refine ⟨(totalDegree_add _ _).trans (max_le (t1.trans hm) ih.1), (quartic_measure_add_le _ _).trans ?_⟩
    simp only [List.length_cons]
    omega

end MvPolynomialHomogeneous

open MvPolynomial V.SchemeSetting_1 SearchHeights_1 Encodable MvPolynomialHomogeneous in
theorem number_field_polynomial_abs_bound : search_encoding_bounds_of_absolute_value_bound := fun _ => by
  refine ⟨fun E => ⟨(derivation_minor_term E).1, fun c hc => ((derivation_minor_term E).2 c hc).le⟩, exists_bounded_projection_code, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun b => F b b, SublatticeShiftAndTailConditions.bounded_sum_of_computable computable_diagonal_encoding_bound, fun β _ l b hl ha => ?_⟩
    exact (encode_list_le b l ha).trans (encoding_bound_mono b hl)
  · intro α β _ _ f hf
    let g : ℕ → ℕ := fun n => encode ((decode (α := α) n).map f)
    have hg : Computable g :=
      Computable.encode.comp (Computable.option_map Computable.decode (hf.comp Computable.snd).to₂)
    refine ⟨fun b => ∑ i ∈ Finset.range (b + 1), g i, SublatticeShiftAndTailConditions.bounded_sum_of_computable (computable_partial_sum_1 hg), fun a b h => ?_⟩
    have : encode (f a) < g (encode a) := by simp [g, encodek, encode_some]
    exact this.le.trans (Finset.single_le_sum (f := g) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le h)))
  · intro E x x' h hs
    obtain ⟨y, hy⟩ := hs
    refine ⟨y, fun c hc => ?_⟩
    rw [← hy c hc]
    refine val_congr_of_eq_on_support c _ _ fun m hm i hi => ?_
    have hi' : i < encode E := (((exists_bounded_projection_code c).2 m hm).2 i hi).trans ((derivation_minor_term E).2 c hc)
    unfold exists_iterate_close_to_constant
    split_ifs
    · exact (h _ (lt_of_le_of_lt (Nat.div_le_self i 2) hi')).symm
    · rfl
  · intro V c v
    obtain ⟨h1, h2⟩ := total_degree_and_length_bound c (fun i => (v i).elim 0 X) (fun i => by cases v i <;> simp) (encode c)
      fun m hm => ((exists_bounded_projection_code c).2 m hm).1
    have h3 := (exists_bounded_projection_code c).1
    change _ + exists_quartic_decomposition _ ≤ _
    omega

end w_arith.EffectiveForm_1
