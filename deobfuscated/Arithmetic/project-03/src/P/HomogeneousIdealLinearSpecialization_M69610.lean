module
public import P.NumberFieldValuationHypothesis_M79652
public import P.ExistsAnalyticInverseAdd_M62924

@[expose] public section

namespace w_arith.MonotoneChainCompleteness

open AlgebraicGeometry TopologicalSpace w_arith.V.SchemeSetting_1 ProperIntegralVariety

namespace local_number_field_condition

variable {k : Type} [Field k] {V : ProperIntegralVariety k}

private theorem closed_ne_top_iff_generic_point_not_mem (Z : Closeds V.X) : Z ≠ ⊤ ↔ genericPoint V.X ∉ Z := by
  constructor
  · intro int_109 hη
    refine int_109 (eq_top_iff.2 fun x _ => ?_)
    exact ((genericPoint_spec V.X).specializes (Set.mem_univ x)).mem_closed Z.isClosed hη
  · rintro hη rfl
    exact hη trivial

private theorem exists_generic_open_unit (f : V.K) :
    ∃ U : V.X.Opens, genericPoint V.X ∈ U ∧ (f ≠ 0 → ∀ y ∈ U, is_unit_at y f) := by
  obtain ⟨U₁, h₁, hU₁⟩ := exists_generic_open_formal_series_relation (formal_relation_generic_point (X := V.X) f)
  obtain ⟨U₂, h₂, hU₂⟩ := exists_generic_open_formal_series_relation (formal_relation_generic_point (X := V.X) f⁻¹)
  exact ⟨U₁ ⊓ U₂, ⟨h₁, h₂⟩, fun hf y hy => ⟨hf, hU₁ y hy.1, hU₂ y hy.2⟩⟩

private theorem valuation_comparison_of_transcendental (Φ : Set V.K) (hΦ : Φ.Finite) (h0 : 0 ∉ Φ) :
    ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ x ∉ Z, ∀ f ∈ Φ, is_unit_at x f := by
  choose U h_mem_656 hU using exists_generic_open_unit (V := V)
  refine ⟨⟨⋃ f ∈ Φ, ((U f : Set V.X))ᶜ,
    hΦ.isClosed_biUnion fun f _ => (U f).isOpen.isClosed_compl⟩, ?_, ?_⟩
  · refine (closed_ne_top_iff_generic_point_not_mem _).2 fun hη => ?_
    obtain ⟨f, _, hf⟩ := Set.mem_iUnion₂.mp hη
    exact hf (h_mem_656 f)
  · intro x hx f hf
    refine hU f (fun h => h0 (h ▸ hf)) x ?_
    by_contra hn
    exact hx (Set.mem_iUnion₂.mpr ⟨f, hf, hn⟩)

private theorem log_has_finite_support_of_finite_ne_one (D : V.CartierDivisor) : ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ D.log_has_finite_support_of_finite_ne_one ⊆ Z := by
  obtain ⟨U, h_mem_656, hU⟩ := D.locally (genericPoint V.X)
  obtain ⟨U', h_arg_6299, hU'⟩ := exists_generic_open_unit (D.eqn (genericPoint V.X))
  refine ⟨⟨((U ⊓ U' : V.X.Opens) : Set V.X)ᶜ, (U ⊓ U').isOpen.isClosed_compl⟩, ?_, ?_⟩
  · exact (closed_ne_top_iff_generic_point_not_mem _).2 fun hη => hη ⟨h_mem_656, h_arg_6299⟩
  · intro y hy hyU
    apply hy
    have h₁ := hU y hyU.1
    have h₂ := hU' (D.cartier_eqn_ne_zero _) y hyU.2
    have hy0 := D.cartier_eqn_ne_zero y
    have hlt_103 := D.cartier_eqn_ne_zero (genericPoint V.X)
    have heq : D.eqn y = D.eqn (genericPoint V.X) * (D.eqn (genericPoint V.X) / D.eqn y)⁻¹ := by
      field_simp
    rw [heq]
    exact h₂.mul h₁.exi_104

private theorem homogeneous_ideal_linear_specialization (ι : Type) [Finite ι] (Z : ι → Closeds V.X) (int_109 : ∀ i, Z i ≠ ⊤) :
    ∃ Z' : Closeds V.X, Z' ≠ ⊤ ∧ ∀ i, Z i ≤ Z' := by
  refine ⟨⟨⋃ i, (Z i : Set V.X), isClosed_iUnion_of_finite fun i => (Z i).isClosed⟩, ?_, ?_⟩
  · refine (closed_ne_top_iff_generic_point_not_mem _).2 fun hη => ?_
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hη
    exact (closed_ne_top_iff_generic_point_not_mem _).1 (int_109 i) hi
  · intro i x hx
    exact Set.mem_iUnion.mpr ⟨i, hx⟩

end local_number_field_condition

open local_number_field_condition in
theorem local_arithmetic_condition_holds : local_number_field_condition := fun _ _ _ =>
  ⟨valuation_comparison_of_transcendental, log_has_finite_support_of_finite_ne_one, homogeneous_ideal_linear_specialization⟩

end w_arith.MonotoneChainCompleteness
