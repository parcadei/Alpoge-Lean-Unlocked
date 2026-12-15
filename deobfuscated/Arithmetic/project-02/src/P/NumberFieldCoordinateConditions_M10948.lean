import P.ExistsBoundedLocalIdealExpansion_M58765

noncomputable section

namespace w_arith.EffectiveForm_1.integrality_reduction

open V.SchemeSetting_1 SearchHeights_1 Encodable

variable {α : Type} [Primcodable α]

@[reducible] def Num_100 (E : α → List Sea_100) (a : α) (c : ValuationOperatorBounds) : Prop :=
  (∀ p ∈ c.1, ∀ z, ¬CoprimeTripleSequence E (a, p) z) ∧ (∀ o ∈ c.2, ∀ x, ¬(GeneratedFunctionAlgebra o x ∧ siegel_scale_estimate (E a) x)) ∧
    ∀ x, ¬((∀ p ∈ c.1, ¬GeneratedFunctionAlgebra (p.1, p.2.2.2.1) x) ∧ ∀ o ∈ c.2, ¬GeneratedFunctionAlgebra o x)

@[reducible] def addition_formula_derivatives : FinitaryPlaceInvolution ⊕ LatticeSpanningWitness → LatticeSpanningWitness := Sum.elim (fun p => (p.1, p.2.2.2.1)) id

@[reducible] def theta_value_entry_nonvanishing (E : α → List Sea_100) (a : α) : FinitaryPlaceInvolution ⊕ LatticeSpanningWitness → Prop :=
  Sum.elim (fun p => ∀ z, ¬CoprimeTripleSequence E (a, p) z) fun o => ∀ x, ¬(GeneratedFunctionAlgebra o x ∧ siegel_scale_estimate (E a) x)

theorem prime_power_window_re_pred (T : GrowthDualityHypotheses) {E : α → List Sea_100} (hE : Computable E) :
    REPred fun b : α × ValuationOperatorBounds => Num_100 E b.1 b.2 := by
  have hB := (T.empty _ _ (coprime_sequence_uniform_predicate T hE)).1
  have h_loc_24376 : uniform_padic_predicate fun (a : α) x => siegel_scale_estimate (E a) x := ⟨E, hE, fun a x => Iff.rfl⟩
  have h_mem_1786 : uniform_padic_predicate fun (q : α × LatticeSpanningWitness) x => GeneratedFunctionAlgebra q.2 x ∧ siegel_scale_estimate (E q.1) x :=
    T.computation_data.and (T.computation_data.comp (generated_algebra_sequence_relation T).1 Computable.snd Computable.snd)
      (T.computation_data.comp h_loc_24376 Computable.fst Computable.snd)
  have hO := (T.empty _ _ h_mem_1786).1
  have h_le_2447 : uniform_padic_predicate fun (q : (α × ValuationOperatorBounds) × FinitaryPlaceInvolution) x => ¬GeneratedFunctionAlgebra (q.2.1, q.2.2.2.2.1) x :=
    T.computation_data.comp (generated_algebra_sequence_relation T).2 ((computable_place_projection_1.comp Computable.snd).pair (computable_place_projection.comp Computable.snd))
      Computable.snd
  have hNO : uniform_padic_predicate fun (q : (α × ValuationOperatorBounds) × LatticeSpanningWitness) x => ¬GeneratedFunctionAlgebra q.2 x :=
    T.computation_data.comp (generated_algebra_sequence_relation T).2 Computable.snd Computable.snd
  have h_loc_3699 : uniform_padic_predicate fun (b : α × ValuationOperatorBounds) x =>
      (∀ p ∈ b.2.1, ¬GeneratedFunctionAlgebra (p.1, p.2.2.2.1) x) ∧ ∀ o ∈ b.2.2, ¬GeneratedFunctionAlgebra o x :=
    T.computation_data.and (T.computation_data.all h_le_2447 (Computable.fst.comp Computable.snd))
      (T.computation_data.all hNO (Computable.snd.comp Computable.snd))
  have hC := (T.empty _ _ h_loc_3699).1
  refine (T.enum.and
    (T.enum.all (P := fun bp : (α × ValuationOperatorBounds) × FinitaryPlaceInvolution => ∀ z, ¬CoprimeTripleSequence E (bp.1.1, bp.2) z)
      (T.enum.comp hB ((Computable.fst.comp Computable.fst).pair Computable.snd))
      (Computable.fst.comp Computable.snd))
    (T.enum.and
      (T.enum.all (P := fun chart_coordinate_criterion : (α × ValuationOperatorBounds) × LatticeSpanningWitness => ∀ x, ¬(GeneratedFunctionAlgebra chart_coordinate_criterion.2 x ∧ siegel_scale_estimate (E chart_coordinate_criterion.1.1) x))
        (T.enum.comp hO ((Computable.fst.comp Computable.fst).pair Computable.snd))
        (Computable.snd.comp Computable.snd)) hC)).of_eq fun b => Iff.rfl

omit [Primcodable α] in
theorem exists_prime_power_window_1 (T : GrowthDualityHypotheses) (hK : siegel_scale_compactness) (height_bound : polynomial_generator_condition) (h_arg_5704 : dedekind_ideal_inequality_condition) (E : α → List Sea_100)
    (a : α) : ∃ c, Num_100 E a c := by
  classical
  obtain ⟨G, -, hG⟩ := (generated_algebra_sequence_relation T).2
  have hcov : ∀ x, ∃ s, theta_value_entry_nonvanishing E a s ∧ GeneratedFunctionAlgebra (addition_formula_derivatives s) x := by
    intro x
    by_cases hx : siegel_scale_estimate (E a) x
    · obtain ⟨A, w', r, d, n, hA, hd, h_loc_2874⟩ := h_arg_5704 (E a) x hx
      refine ⟨Sum.inl (A, w', r, d, n), ?_, And.intro hA hd⟩
      rintro z ⟨⟨hA', hd'⟩, scaled_root_bound, c, hc, eva_108⟩
      apply eva_108
      have := h_loc_2874 (fun i => z (i + 1)) hA' hd' (z 0) scaled_root_bound c hc
      rwa [cons_head_tail_1] at this
    · obtain ⟨A, d, hA, hd, hout⟩ := height_bound (E a) x hx
      exact ⟨Sum.inr (A, d), fun x' h => hout x' h.1.1 h.1.2 h.2, And.intro hA hd⟩
  let E' : ℕ → List Sea_100 := fun i =>
    (decode (α := FinitaryPlaceInvolution ⊕ LatticeSpanningWitness) i).elim [] fun s => if theta_value_entry_nonvanishing E a s then G (addition_formula_derivatives s) else []
  have triv : ∀ x, siegel_scale_estimate [] x := fun x => ⟨x, by simp⟩
  have h_loc_20173 : ∀ s, theta_value_entry_nonvanishing E a s → E' (encode s) = G (addition_formula_derivatives s) := fun s hs => by
    show Option.elim (decode (α := FinitaryPlaceInvolution ⊕ LatticeSpanningWitness) (encode s)) [] _ = _
    rw [encodek]
    exact ite_eq_left hs
  have h_loc_5203 : ∀ i x, ¬siegel_scale_estimate (E' i) x →
      ∃ s, decode (α := FinitaryPlaceInvolution ⊕ LatticeSpanningWitness) i = some s ∧ theta_value_entry_nonvanishing E a s ∧ GeneratedFunctionAlgebra (addition_formula_derivatives s) x := by
    intro i x h
    cases hd : decode (α := FinitaryPlaceInvolution ⊕ LatticeSpanningWitness) i with
    | none =>
      have e : E' i = [] := by
        show Option.elim (decode (α := FinitaryPlaceInvolution ⊕ LatticeSpanningWitness) i) [] _ = _
        rw [hd]
        rfl
      exact (h (e ▸ triv x)).elim
    | some s =>
      by_cases hs : theta_value_entry_nonvanishing E a s
      · refine ⟨s, rfl, hs, ?_⟩
        have e : E' i = G (addition_formula_derivatives s) := by
          show Option.elim (decode (α := FinitaryPlaceInvolution ⊕ LatticeSpanningWitness) i) [] _ = _
          rw [hd]
          exact ite_eq_left hs
        by_contra hn
        exact h (e ▸ (hG _ x).1 hn)
      · have e : E' i = [] := by
          show Option.elim (decode (α := FinitaryPlaceInvolution ⊕ LatticeSpanningWitness) i) [] _ = _
          rw [hd]
          exact ite_eq_right hs
        exact (h (e ▸ triv x)).elim
  have hfin : ∃ N, ∀ x, ∃ i ≤ N, ¬siegel_scale_estimate (E' i) x := by
    by_contra h
    push Not at h
    obtain ⟨x, hx⟩ := hK E' h
    obtain ⟨s, hs, hxs⟩ := hcov x
    have := hx (encode s)
    rw [h_loc_20173 s hs] at this
    exact (hG _ x).2 this hxs
  obtain ⟨N, hN⟩ := hfin
  let L : List (FinitaryPlaceInvolution ⊕ LatticeSpanningWitness) :=
    ((List.range (N + 1)).filterMap fun i => decode (α := FinitaryPlaceInvolution ⊕ LatticeSpanningWitness) i).filter fun s => decide (theta_value_entry_nonvanishing E a s)
  have hL : ∀ s ∈ L, theta_value_entry_nonvanishing E a s := fun s hs => of_decide_eq_true (List.mem_filter.1 hs).2
  refine ⟨(L.filterMap Sum.getLeft?, L.filterMap Sum.getRight?), ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨s, hsL, hs⟩ := List.mem_filterMap.1 hp
    cases s with
    | inl p' => cases hs; exact hL _ hsL
    | inr o => cases hs
  · intro o ho
    obtain ⟨s, hsL, hs⟩ := List.mem_filterMap.1 ho
    cases s with
    | inl p => cases hs
    | inr o' => cases hs; exact hL _ hsL
  · rintro x ⟨h1, h2⟩
    obtain ⟨i, hi, h_loc_20222⟩ := hN x
    obtain ⟨s, hd, hs, combine_arithmetic_bounds⟩ := h_loc_5203 i x h_loc_20222
    have hsL : s ∈ L := List.mem_filter.2
      ⟨List.mem_filterMap.2 ⟨i, List.mem_range.2 (Nat.lt_succ_of_le hi), hd⟩, decide_eq_true hs⟩
    cases s with
    | inl p => exact h1 p (List.mem_filterMap.2 ⟨_, hsL, rfl⟩) combine_arithmetic_bounds
    | inr o => exact h2 o (List.mem_filterMap.2 ⟨_, hsL, rfl⟩) combine_arithmetic_bounds

end w_arith.EffectiveForm_1.integrality_reduction
