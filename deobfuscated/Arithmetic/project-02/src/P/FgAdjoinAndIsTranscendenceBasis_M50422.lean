import P.ExistsExponentialCountingParameters_M41348

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Inter

open Module IntermediateFieldIndependence_2 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

namespace siegel_family_valued_extension_condition

variable {Ω K : Type} [Field Ω] [Field K] [Algebra Ω K] {x : K}

theorem trans (hx : TrivialPolynomialReduction Ω x) (C : Sub Ω x) : Transcendental Ω C.y :=
  (transcendental_algebraMap_iff (algebraMap C.F K).injective).1 (by rw [C.hy]; exact hx.trans)

theorem fin (k : NormalLevelSubgroup) (hx : TrivialPolynomialReduction Ω x) (C : Sub Ω x) : FiniteDimensional Ω⟮C.y⟯ C.F :=
  (k.has_100.divisor_degree_1 Ω C.F C.y fun c hc => trans hx C (hc ▸ isAlgebraic_algebraMap c)).1

theorem hom_congruence_of_trace_nondegenerate (k : NormalLevelSubgroup) (hx : TrivialPolynomialReduction Ω x) (T : Finset K) : ∃ N : IterateUpperBound Ω x, IsCurveFunctionField Ω N.1 ∧ ∀ a ∈ T, a ∈ N.1 := by
  obtain ⟨N, -, h, -⟩ := (k.valuation_matrix_of_block_normal_form hx).level IterateUpperBound.box_parametrization_bot T
  exact ⟨N, ((k.valuation_matrix_of_block_normal_form hx).exists_finsupp_finite_place_exponents N).1, h⟩

theorem exists_finite_bihomogeneous_relations (k : NormalLevelSubgroup) (hx : TrivialPolynomialReduction Ω x) (C : Sub Ω x) : ∃ T : Finset K, ∀ N : IterateUpperBound Ω x, (∀ a ∈ T, a ∈ N.1) →
    ∀ a, algebraMap C.F K a ∈ N.1 := by
  obtain ⟨T, hT⟩ := (fin k hx C).fg_top
  refine ⟨T.image (algebraMap C.F K), fun N h a => ?_⟩
  have ha : a ∈ Submodule.span Ω⟮C.y⟯ (T : Set C.F) := hT ▸ trivial
  induction ha using Submodule.span_induction with
  | mem a ha => exact h _ (Finset.mem_image_of_mem _ ha)
  | zero => simp
  | add a a' _ _ h1 h2 => exact map_add (algebraMap C.F K) a a' ▸ add_mem h1 h2
  | smul c a _ h1 =>
    have h2 : algebraMap C.F K c ∈ Ω⟮x⟯ := by
      have := IntermediateField.adjoin_map Ω {C.y} (IsScalarTower.toAlgHom Ω C.F K)
      rw [Set.image_singleton, IsScalarTower.coe_toAlgHom', C.hy] at this
      exact this.le ⟨c, c.2, rfl⟩
    rw [Algebra.smul_def, map_mul]
    exact mul_mem (N.1.algebraMap_mem ⟨_, h2⟩) h1

def fg_adjoin_and_is_transcendence_basis (N : IterateUpperBound Ω x) (h : IsCurveFunctionField Ω N.1) : Sub Ω x :=
  @Sub.mk Ω K _ _ _ x N.1 _ _ _ (.of_algebraMap_eq fun _ => rfl) h ⟨x, N.1.algebraMap_mem (AdjoinSimple.gen Ω x)⟩ rfl

def exists_adjoin_lift (N : IterateUpperBound Ω x) (h : IsCurveFunctionField Ω N.1) (C : Sub Ω x) (hC : ∀ a, algebraMap C.F K a ∈ N.1) :
    C.F →ₐ[Ω] (fg_adjoin_and_is_transcendence_basis N h).F :=
  { (algebraMap C.F K).codRestrict N.1 hC with
    commutes' := fun c => Subtype.ext (IsScalarTower.algebraMap_apply Ω C.F K c).symm }

end siegel_family_valued_extension_condition

theorem adjoin_valuation_transfer : valued_extension_of_normal_level_subgroup := by
  intro k Ω K _ _ _ x hx
  refine ⟨?_, fun C => ⟨siegel_family_valued_extension_condition.trans hx C, ?_⟩, fun C₁ C₂ T => ?_⟩
  · obtain ⟨N, h, -⟩ := siegel_family_valued_extension_condition.hom_congruence_of_trace_nondegenerate k hx ∅
    exact ⟨siegel_family_valued_extension_condition.fg_adjoin_and_is_transcendence_basis N h⟩
  · have := siegel_family_valued_extension_condition.fin k hx C
    exact finrank_pos
  obtain ⟨T₁, h₁⟩ := siegel_family_valued_extension_condition.exists_finite_bihomogeneous_relations k hx C₁
  obtain ⟨T₂, h₂⟩ := siegel_family_valued_extension_condition.exists_finite_bihomogeneous_relations k hx C₂
  obtain ⟨N, h, hN⟩ := siegel_family_valued_extension_condition.hom_congruence_of_trace_nondegenerate k hx (T ∪ (T₁ ∪ T₂))
  exact ⟨siegel_family_valued_extension_condition.fg_adjoin_and_is_transcendence_basis N h, siegel_family_valued_extension_condition.exists_adjoin_lift N h C₁ (h₁ N fun a ha => hN a (by simp [ha])),
    siegel_family_valued_extension_condition.exists_adjoin_lift N h C₂ (h₂ N fun a ha => hN a (by simp [ha])), fun a ha => ⟨⟨a, hN a (by simp [ha])⟩, rfl⟩,
    fun _ => rfl, fun _ => rfl⟩

end w_arith.ValuedFieldExtensions_5.Inter
