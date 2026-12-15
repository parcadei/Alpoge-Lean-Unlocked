import P.ModelLiftingPrinciples_M96061

noncomputable section

namespace w_arith.dyadic_derivation_condition

namespace ValuationRestriction_7

variable {k L : Type} [Field k] [Field L] [Algebra k L] {O : ValuationSubring L} {l : L → ℚ}

theorem differential_pair_span_mono {A B : Set L} (h : A ⊆ B) : differential_pair_span k O l A ≤ differential_pair_span k O l B :=
  Submodule.span_mono (Set.union_subset_union_left _ (Set.image_mono (Set.sdiff_subset_sdiff_left h)))

theorem exists_finset_differential_span {A : Set L} {x : Ω[L⁄k] × L} (hx : x ∈ differential_pair_span k O l A) :
    ∃ S : Finset L, (S : Set L) ⊆ A ∧ x ∈ differential_pair_span k O l S := by
  classical
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨z, ⟨hz, h_loc_8439⟩, rfl⟩ | ⟨c, hc, rfl⟩
    · exact ⟨{z}, by simpa using hz, Submodule.subset_span (Or.inl ⟨z, ⟨by simp, h_loc_8439⟩, rfl⟩)⟩
    · exact ⟨∅, by simp, Submodule.subset_span (Or.inr ⟨c, hc, rfl⟩)⟩
  | zero => exact ⟨∅, by simp, zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨S, hS, hxS⟩ := hx
    obtain ⟨S', hS', hyS⟩ := hy
    refine ⟨S ∪ S', by simpa using ⟨hS, hS'⟩, add_mem ?_ ?_⟩
    · exact differential_pair_span_mono (by simp) hxS
    · exact differential_pair_span_mono (by simp) hyS
  | smul a x _ hx =>
    obtain ⟨S, hS, hxS⟩ := hx
    exact ⟨S, hS, Submodule.smul_mem _ a hxS⟩

theorem exists_finite_differential_span {A : Set L} (T : Finset L) (f : L → Ω[L⁄k] × L)
    (h : ∀ z ∈ T, z ≠ 0 → f z ∈ differential_pair_span k O l A) :
    ∃ S : Finset L, (S : Set L) ⊆ A ∧ ∀ z ∈ T, z ≠ 0 → f z ∈ differential_pair_span k O l S := by
  classical
  have key : ∀ z ∈ T, ∃ S : Finset L, (S : Set L) ⊆ A ∧ (z ≠ 0 → f z ∈ differential_pair_span k O l S) := by
    intro z hz
    by_cases h_loc_8439 : z = 0
    · exact ⟨∅, by simp, fun h => (h h_loc_8439).elim⟩
    · obtain ⟨S, hS, hm⟩ := exists_finset_differential_span (h z hz h_loc_8439)
      exact ⟨S, hS, fun _ => hm⟩
  choose! S hS hm using key
  refine ⟨T.biUnion S, ?_, fun z hz h_loc_8439 => differential_pair_span_mono ?_ (hm z hz h_loc_8439)⟩
  · intro x hx
    obtain ⟨z, hz, hxz⟩ := Finset.mem_biUnion.1 hx
    exact hS z hz hxz
  · exact Finset.coe_subset.2 (Finset.subset_biUnion_of_mem S hz)

theorem tensor_map_of_pure_tensor_formula {E T : Set L} (h0 : (0 : L) ∈ E) {r : (Ω[L⁄k] × L) →ₗ[L] Ω[L⁄k] × L}
    (hr : WeightedOperatorDegreeBound k O l E T r) {x : Ω[L⁄k] × L} (hx : x ∈ differential_pair_span k O l T) :
    r x ∈ differential_pair_span k O l E := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨z, ⟨hz, h_loc_8439⟩, rfl⟩ | ⟨c, hc, rfl⟩
    · exact hr.2 z hz h_loc_8439
    · have := hr.1 0 h0 c
      rw [map_zero] at this
      rw [this]
      exact Submodule.subset_span (Or.inr ⟨c, hc, rfl⟩)
  | zero => simp
  | add x y _ _ hx hy => simpa using add_mem hx hy
  | smul a x _ hx =>
    rw [LinearMap.map_smul_of_tower]
    exact Submodule.smul_mem _ a hx

variable [CharZero k] [IsAlgClosed L]

theorem algebraic_over_adjoin_finset (h_loc_5310 : valuation_unit_polynomial_factorization) (h_loc_8922 : exists_weighted_operator_degree_bound) (E : IntermediateField k L)
    (hk : ∀ a : k, algebraMap k L a ∈ O) (hl : valuation_subring_functional_condition O l) (s : Finset L) :
    ∀ T : Finset L, (∀ z ∈ T, IsAlgebraic (IntermediateField.adjoin k ((E : Set L) ∪ s)) z) →
      ∃ r, WeightedOperatorDegreeBound k O l E T r := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro T hT
    refine ⟨LinearMap.id, fun _ _ _ => rfl, fun z hz h_loc_8439 => differential_pair_span_mono ?_ (h_loc_5310 k L O l _ z hk hl h_loc_8439 (hT z hz))⟩
    have hle : IntermediateField.adjoin k ((E : Set L) ∪ ↑(∅ : Finset L)) ≤ E :=
      IntermediateField.adjoin_le_iff.2 (by simp)
    exact fun x hx => hle hx
  | insert t s ht ih =>
    intro T hT
    set F' := IntermediateField.adjoin k ((E : Set L) ∪ s)
    let decode_assignment : IntermediateField k L := (algebraicClosure F' L).restrictScalars k
    have : IsAlgClosed decode_assignment := (algebraicClosure.isAlgClosure (F := F') (E := L)).isAlgClosed
    have h_mem_1956 : ∀ x ∈ F', x ∈ decode_assignment := fun x hx =>
      mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨x, hx⟩ : F'))
    have h_mem_1188 : ∀ y ∈ E, y ∈ decode_assignment := fun y hy => h_mem_1956 y (IntermediateField.subset_adjoin k _ (Or.inl hy))
    have h_mem_1650 : ∀ y ∈ s, y ∈ decode_assignment := fun y hy => h_mem_1956 y (IntermediateField.subset_adjoin k _ (Or.inr hy))
    obtain ⟨r1, h_arg_10998, hr1⟩ : ∃ r1 : (Ω[L⁄k] × L) →ₗ[L] Ω[L⁄k] × L,
        (∀ y ∈ decode_assignment, ∀ c, r1 (KaehlerDifferential.D k L y, c) = (KaehlerDifferential.D k L y, c)) ∧
          ∀ z ∈ T, z ≠ 0 → r1 (derivation_eval_quotient k z, (l z : L)) ∈ differential_pair_span k O l decode_assignment := by
      by_cases htF : IsAlgebraic F' t
      · have h_mem_686 : t ∈ decode_assignment := mem_algebraicClosure_iff.2 htF
        have hle : IntermediateField.adjoin k ((E : Set L) ∪ ↑(insert t s)) ≤ decode_assignment := by
          rw [IntermediateField.adjoin_le_iff]
          rintro x (hx | hx)
          · exact h_mem_1188 x hx
          · rw [Finset.coe_insert] at hx
            rcases hx with rfl | hx
            · exact h_mem_686
            · exact h_mem_1650 x hx
        refine ⟨LinearMap.id, fun _ _ _ => rfl, fun z hz h_loc_8439 => ?_⟩
        exact h_loc_5310 k L O l decode_assignment z hk hl h_loc_8439
          (IsAlgebraic.tower_top_of_subalgebra_le (R := k) (S := L) (B := decode_assignment.toSubalgebra) hle (hT z hz))
      · have trace_bound_of_entry_bounds : Transcendental decode_assignment t := Transcendental.algebraicClosure htF
        let G : IntermediateField k L := (IntermediateField.adjoin decode_assignment {t}).restrictScalars k
        have h_mem_214 : ∀ y ∈ decode_assignment, y ∈ G := fun y hy =>
          IntermediateField.algebraMap_mem (IntermediateField.adjoin decode_assignment {t}) (⟨y, hy⟩ : decode_assignment)
        have hle : IntermediateField.adjoin k ((E : Set L) ∪ ↑(insert t s)) ≤ G := by
          rw [IntermediateField.adjoin_le_iff]
          rintro x (hx | hx)
          · exact h_mem_214 x (h_mem_1188 x hx)
          · rw [Finset.coe_insert] at hx
            rcases hx with rfl | hx
            · exact IntermediateField.subset_adjoin decode_assignment {x} (Set.mem_singleton x)
            · exact h_mem_214 x (h_mem_1650 x hx)
        have hG : ∀ z ∈ T, z ≠ 0 → (derivation_eval_quotient k z, (l z : L)) ∈ differential_pair_span k O l G := fun z hz h_loc_8439 =>
          h_loc_5310 k L O l G z hk hl h_loc_8439
            (IsAlgebraic.tower_top_of_subalgebra_le (R := k) (S := L) (B := G.toSubalgebra) hle (hT z hz))
        obtain ⟨S, h_loc_22808, hS⟩ := exists_finite_differential_span T (fun z => (derivation_eval_quotient k z, (l z : L))) hG
        obtain ⟨r1, h_arg_10998, hr1⟩ := h_loc_8922 k L O l decode_assignment t S hk hl trace_bound_of_entry_bounds fun z hz => h_loc_22808 hz
        exact ⟨r1, h_arg_10998, fun z hz h_loc_8439 => tensor_map_of_pure_tensor_formula (zero_mem decode_assignment) ⟨h_arg_10998, hr1⟩ (hS z hz h_loc_8439)⟩
    obtain ⟨S, h_arg_3153, hS⟩ := exists_finite_differential_span T (fun z => r1 (derivation_eval_quotient k z, (l z : L))) hr1
    obtain ⟨r2, h_arg_8469, rea_104⟩ := ih S fun z hz => mem_algebraicClosure_iff.1 (h_arg_3153 hz)
    refine ⟨r2 ∘ₗ r1, fun y hy c => ?_, fun z hz h_loc_8439 => tensor_map_of_pure_tensor_formula (zero_mem E) ⟨h_arg_8469, rea_104⟩ (hS z hz h_loc_8439)⟩
    rw [LinearMap.comp_apply, h_arg_10998 y (h_mem_1188 y hy), h_arg_8469 y hy]

end ValuationRestriction_7

open ValuationRestriction_7 in
theorem core_hypothesis_holds_2 : core_hypothesis_2 := by
  intro h_loc_5310 h_loc_8922 k L _ _ _ _ _ O l E T hk hl
  exact algebraic_over_adjoin_finset h_loc_5310 h_loc_8922 E hk hl T T fun z hz =>
    isAlgebraic_algebraMap (⟨z, IntermediateField.subset_adjoin k _ (Or.inr hz)⟩ :
      IntermediateField.adjoin k ((E : Set L) ∪ T))

end w_arith.dyadic_derivation_condition
