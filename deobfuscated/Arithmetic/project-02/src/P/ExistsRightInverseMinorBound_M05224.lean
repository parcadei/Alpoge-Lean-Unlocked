import P.TendstoOfFlatValuationTransfer_M08963

noncomputable section

namespace w_arith.ValuativeSubspaces.dedekind_arithmetic_condition

open IntermediateFieldIndependence_2 IntermediateField Module Set
open scoped NNReal

variable {F E : Type} [Field F] [Field E] [Algebra F E]

theorem finite_system_trace_bound {σ β : Type} {x : σ → E} (hx : AlgebraicIndependent F x) (s : Set σ) (h : β → σ)
    (hi : Function.Injective h) (hs : ∀ b, h b ∉ s) : AlgebraicIndependent (adjoin F (x '' s)) (x ∘ h) :=
  algebraicIndependent_adjoin_iff.2 ((hx.adjoin_of_disjoint (t := sᶜ) disjoint_compl_right).comp
    (fun b => ⟨h b, hs b⟩) fun _ _ e => hi (congrArg Subtype.val e))

theorem mem_adjoin_adjoin_iff (S T : Set E) (z : E) : z ∈ adjoin (adjoin F S) T ↔ z ∈ adjoin F (S ∪ T) := by
  rw [← adjoin_adjoin_left]; rfl

theorem finrank_adjoin_polynomial_value (S T : Set E) : finrank (adjoin (adjoin F S) T) E = finrank (adjoin F (S ∪ T)) E := by
  rw [← adjoin_adjoin_left]; rfl

theorem finite_dimensional_adjoin_union_iff (S T : Set E) :
    FiniteDimensional (adjoin (adjoin F S) T) E ↔ FiniteDimensional (adjoin F (S ∪ T)) E := by
  rw [← adjoin_adjoin_left]; rfl

theorem is_algebraic_adjoin_adjoin_iff_1 (S T : Set E) (z : E) :
    IsAlgebraic (adjoin (adjoin F S) T) z ↔ IsAlgebraic (adjoin F (S ∪ T)) z := by
  rw [← adjoin_adjoin_left]; rfl

theorem is_algebraic_of_range_subset {F' : Type} [Field F'] [Algebra F' E] (h : range (algebraMap F E) ⊆ range (algebraMap F' E))
    {z : E} (hz : IsAlgebraic F z) : IsAlgebraic F' z := by
  have : ∀ c, algebraMap F E c ∈ algebraicClosure F' E := fun c => by
    obtain ⟨c', hc⟩ := h ⟨c, rfl⟩
    exact hc ▸ (algebraicClosure F' E).algebraMap_mem c'
  let _ : Algebra F (algebraicClosure F' E) := ((algebraMap F E).codRestrict _ this).toAlgebra
  have : IsScalarTower F (algebraicClosure F' E) E := .of_algebraMap_eq fun _ => rfl
  exact (hz.tower_top (algebraicClosure F' E)).restrictScalars F'

theorem algebraic_over_adjoin_1 {F' : Type} [Field F'] [Algebra F' E] (h : ∀ c, IsAlgebraic F' (algebraMap F E c))
    {z : E} (hz : IsAlgebraic F z) : IsAlgebraic F' z :=
  (is_algebraic_of_range_subset (F' := algebraicClosure F' E) (by
    rintro _ ⟨c, rfl⟩
    exact ⟨⟨_, mem_algebraicClosure_iff.2 (h c)⟩, rfl⟩) hz).restrictScalars F'

theorem is_algebraic_of_mem_adjoin {F' : Type} [Field F'] [Algebra F' E] (h : ∀ c, IsAlgebraic F' (algebraMap F E c))
    {S : Set E} (hS : ∀ z ∈ S, IsAlgebraic F' z) {z : E} (hz : z ∈ adjoin F S) : IsAlgebraic F' z := by
  rw [← mem_algebraicClosure_iff]
  refine (Subfield.closure_le (t := (algebraicClosure F' E).toSubfield)).2 ?_ hz
  rintro _ (⟨c, rfl⟩ | hc)
  · exact mem_algebraicClosure_iff.2 (h c)
  · exact mem_algebraicClosure_iff.2 (hS _ hc)

theorem is_algebraic_of_mem_intermediate_field {N : IntermediateField F E} {z : E} (hz : z ∈ N) : IsAlgebraic N z :=
  isAlgebraic_algebraMap (⟨z, hz⟩ : N)

theorem real_valuation_condition_2.valuation_condition_of_range_subset {F' : Type} [Field F'] [Algebra F' E] {v : Valuation E ℝ≥0} (wed_100 : real_valuation_condition_2 F' v)
    (h : range (algebraMap F E) ⊆ range (algebraMap F' E)) : real_valuation_condition_2 F v := fun c hc => by
  obtain ⟨c', e⟩ := h ⟨c, rfl⟩
  rw [← e]
  exact wed_100 c' fun h0 => hc (by rw [h0, map_zero, eq_comm, map_eq_zero] at e; exact e)

theorem Equ_100.flag_rank_pos {σ : Type} {x : σ → E} (h : Equ_100 F x) : 0 < finrank_adjoin_le_card_of_galois_labels F x :=
  have := h.fin
  finrank_pos

theorem Equ_100.exi_138 {m : ℕ} {x : Fin m → E} (h : Equ_100 F x) [DecidableEq E] : projective_measure_condition F (Finset.univ.image x) := by
  have := h.fin
  rw [projective_measure_condition, Finset.coe_image, Finset.coe_univ, image_univ]
  infer_instance

end w_arith.ValuativeSubspaces.dedekind_arithmetic_condition
