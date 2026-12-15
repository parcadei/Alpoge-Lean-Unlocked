module
public import P.NumberFieldValuationHypothesis_M79652
public import P.ExistsAnalyticInverseAdd_M62924

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.number_field_valuation_product_condition
open NumberField Module TopologicalSpace w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.SchemeSetting_1 w_arith.MonotoneChainCompleteness ProperIntegralVariety

theorem exists_local_reconstruction {k : Type} [Field k] [NumberField k] {V : ProperIntegralVariety k} {q s : ℕ} (𝒜 : V.PolynomialReconstructionConditions q s)
    {F : Type} [Field F] [NumberField F] [Algebra k F] (P : V.FieldValuedPoint F) (hP : ∃ i, P.pt ∈ (𝒜.U i).1) (w : Place_1 F) :
    ∃ i, 𝒜.local_reconstruction_condition P w i := by
  classical
  obtain ⟨i, hi, stable_subspace_of_commuting_span⟩ := Finset.exists_min_image (Finset.univ.filter fun i => P.pt ∈ (𝒜.U i).1)
    (fun i => Finset.univ.fold max 1 fun j => w.norm (P.value_1 (𝒜.t i j)))
    (by obtain ⟨i, h⟩ := hP; exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩)
  refine ⟨i, (Finset.mem_filter.1 hi).2, fun i' hi' B hB hb j => ?_⟩
  have h1 : w.norm (P.value_1 (𝒜.t i j)) ≤ Finset.univ.fold max 1 fun j => w.norm (P.value_1 (𝒜.t i j)) :=
    (Finset.le_fold_max _).2 (Or.inr ⟨j, Finset.mem_univ _, le_rfl⟩)
  have h2 := stable_subspace_of_commuting_span i' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi'⟩)
  have h3 : (Finset.univ.fold max 1 fun j => w.norm (P.value_1 (𝒜.t i' j))) ≤ B :=
    (Finset.fold_max_le _).2 ⟨hB, fun j _ => hb j⟩
  linarith

end w_arith.MonotoneChainCompleteness.number_field_valuation_product_condition
