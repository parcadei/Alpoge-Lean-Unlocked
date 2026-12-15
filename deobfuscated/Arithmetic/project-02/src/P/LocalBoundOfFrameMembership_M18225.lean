import P.EquivariantRadialContraction_M86133

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.IntegralZeroSetBounds

open IntermediateFieldIndependence_2 Filter

namespace IntFinsupp

theorem eventually_iff_of_eventually_iff {I : Type} {l : Filter I} [l.NeBot] {A : I → Prop} {B : Prop}
    (h : ∀ᶠ i in l, (A i ↔ B)) : (∀ᶠ i in l, A i) ↔ B := by
  refine ⟨fun hA => ?_, fun hB => h.mono fun i hi => hi.2 hB⟩
  obtain ⟨i, h1, h2⟩ := (hA.and h).exists
  exact h2.1 h1

theorem eventually_iff_of_ultrafilter {I : Type} (U : Ultrafilter I) {A : I → Prop} {B : Prop}
    (h : (∀ᶠ i in U, A i) ↔ B) : ∀ᶠ i in U, (A i ↔ B) := by
  by_cases hB : B
  · exact (h.2 hB).mono fun i hi => iff_of_true hi hB
  · have hn : ∀ᶠ i in U, ¬A i := Ultrafilter.eventually_not.2 (mt h.1 hB)
    exact hn.mono fun i hi => iff_of_false hi hB

theorem local_bound_of_frame_membership {k F : Type} [Field k] [Field F] [Algebra k F] (P : Place_1 k F) {n : ℤ} {a : F}
    (ha : a ∈ P.R) (hn : n ≤ 0) : P.finrank_le_sum_local_contributions n a := by
  refine Or.inr ?_
  unfold Place_1.valuation_pow_degree_le_of_total_degree_le
  simp only [ha, ↓reduceIte]
  exact hn.trans (Int.natCast_nonneg _)

theorem polynomial_identity_witness_iff {k K : Type} [Field k] [Field K] [Algebra k K] (X : Frame k K) {s : ℕ}
    (b : Fin s → k) : PolynomialIdentityWitness X b ↔ Function.Injective b ∧ 2 ≤ s ∧
      (∀ y : Place_1 k K, y.finrank_le_sum_local_contributions 0 X.x → X.K y ≠ 0 → y.val X.x ∈ Set.range b) ∧
      ∀ y : Place_1 k K, y.finrank_le_sum_local_contributions (-1) X.x :=
  ⟨fun h => ⟨h.inj, h.two, h.exists_integral_tuple_nonvanishing, h.inf⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

end IntFinsupp

open IntFinsupp in
theorem intermediate_field_differential_condition_5 : differential_extension_of_arithmetic_product := by
  intro hL hC I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ h_loc_23776 X₀ X sp hx commuting_matrix_polynomial_relation s b
  obtain ⟨hK, h_arg_5747, -⟩ := hC I U k₀ F₀ k F φ Φ h_loc_23776 X₀ X sp hx commuting_matrix_polynomial_relation
  have hinj : ∀ᶠ i in U, (Function.Injective (fun j => φ i (b j)) ↔ Function.Injective b) := by
    have h2 : ∀ᶠ i in U, ∀ p : Fin s × Fin s, (φ i (b p.1) = φ i (b p.2) ↔ b p.1 = b p.2) :=
      eventually_all.2 fun p => h_loc_23776.const.normalized_polynomial_eq_iff (b p.1) (b p.2)
    filter_upwards [h2] with i hi
    exact ⟨fun h j j' e => h ((hi (j, j')).2 e), fun h j j' e => h ((hi (j, j')).1 e)⟩
  have h_loc_2301 : (∀ᶠ i in U, ∀ y : Place_1 k (F i), y.finrank_le_sum_local_contributions 0 (X i).x → (X i).K y ≠ 0 →
      y.val (X i).x ∈ Set.range (fun j => φ i (b j))) ↔
      ∀ y : Place_1 k₀ F₀, y.finrank_le_sum_local_contributions 0 X₀.x → X₀.K y ≠ 0 → y.val X₀.x ∈ Set.range b := by
    constructor
    · intro h P hP hKP
      have h1 : ∀ᶠ i in (U : Filter I), P.val X₀.x ∈ Set.range b := by
        filter_upwards [h, hx, commuting_matrix_polynomial_relation.ge P 0 X₀.x, hK P, commuting_matrix_polynomial_relation.val P X₀.x,
          eventually_all.2 fun j => h_loc_23776.const.normalized_polynomial_eq_iff (P.val X₀.x) (b j)] with i hi hxi has_independent_restrictions h_loc_7226 wed_100 heq
        obtain ⟨j, hj⟩ := hi (sp i P) (by rw [hxi]; exact has_independent_restrictions.2 hP) (by rw [h_loc_7226]; exact hKP)
        rw [hxi, wed_100] at hj
        exact ⟨j, ((heq j).1 hj.symm).symm⟩
      exact h1.exists.elim fun _ h => h
    · intro h0
      filter_upwards [h_arg_5747, hx, (eventually_all_finset X₀.K.support).2 fun P _ => commuting_matrix_polynomial_relation.ge P 0 X₀.x,
        (eventually_all_finset X₀.K.support).2 fun P _ => commuting_matrix_polynomial_relation.val P X₀.x] with i h1 hxi h2 h3
      intro y hy h_loc_4297
      obtain ⟨P, hP, rfl⟩ := h1 y h_loc_4297
      have h_loc_14536 : P ∈ X₀.K.support := Finsupp.mem_support_iff.2 hP
      rw [hxi] at hy ⊢
      obtain ⟨j, hj⟩ := h0 P ((h2 P h_loc_14536).1 hy) hP
      exact ⟨j, by rw [h3 P h_loc_14536, ← hj]⟩
  have hinf : (∀ᶠ i in U, ∀ y : Place_1 k (F i), y.finrank_le_sum_local_contributions (-1) (X i).x) ↔ ∀ y : Place_1 k₀ F₀, y.finrank_le_sum_local_contributions (-1) X₀.x := by
    constructor
    · intro h P
      have h1 : ∀ᶠ i in (U : Filter I), P.finrank_le_sum_local_contributions (-1) X₀.x := by
        filter_upwards [h, hx, commuting_matrix_polynomial_relation.ge P (-1) X₀.x] with i hi hxi has_independent_restrictions
        exact has_independent_restrictions.1 (hxi ▸ hi (sp i P))
      exact h1.exists.elim fun _ h => h
    · intro h0
      have : ∀ i, Nonempty (Place_1 k (F i)) := fun i => @Infinite.nonempty _ (hL.algebraic_field_condition_1 k (F i))
      refine eventually_forall_of_forall_eventually_1 U (fun i (y : Place_1 k (F i)) => y.finrank_le_sum_local_contributions (-1) (X i).x) fun Q => ?_
      rcases commuting_matrix_polynomial_relation.all Q with hme_109 | ⟨P, hP⟩
      · filter_upwards [hme_109 X₀.x, hx] with i h1 h2
        rw [h2]
        exact local_bound_of_frame_membership (Q i) h1 (by norm_num)
      · filter_upwards [hP, hx, commuting_matrix_polynomial_relation.ge P (-1) X₀.x] with i h1 h2 h3
        rw [h1, h2]
        exact h3.2 (h0 P)
  refine ⟨eventually_iff_of_ultrafilter U ?_, fun h => eventually_all.2 fun j => ?_⟩
  · simp only [polynomial_identity_witness_iff, eventually_and, eventually_const]
    rw [eventually_iff_of_eventually_iff hinj, h_loc_2301, hinf]
  · rcases h j with ⟨n, hn⟩ | ⟨y, hy0, hlo_123, hyv⟩
    · filter_upwards [h_loc_23776.const.natCast n] with i hi
      exact Or.inl ⟨n, by rw [hn, hi]⟩
    · filter_upwards [hx, commuting_matrix_polynomial_relation.ge y 0 X₀.x, hK y, commuting_matrix_polynomial_relation.val y X₀.x] with i h1 h2 h3 h4
      exact Or.inr ⟨sp i y, by rw [h1]; exact h2.2 hy0, by rw [h3]; exact hlo_123, by rw [h1, h4, hyv]⟩

end w_arith.ValuedFieldExtensions_5.IntegralZeroSetBounds
