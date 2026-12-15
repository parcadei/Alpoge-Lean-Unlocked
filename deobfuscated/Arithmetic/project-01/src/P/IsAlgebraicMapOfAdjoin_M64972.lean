module
public import P.MatrixBoundsOfEntrywiseApprox_M48802

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.RelativeForm_1.NumberFieldExtensions_2
open w_arith.AbelianHeights_1.Neron_1 w_arith.AbelianHeights_1.Dual w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39 NumberField Polynomial IntermediateField
open scoped NNReal ENNReal
variable [Algebra base_field ℂ]

omit [Algebra base_field ℂ] in
theorem is_algebraic_map_of_adjoin_1 {L F : Type} [Field L] [Field F] [Algebra L F] [Algebra L ℂ] {ι : Type}
    (x : ι → F) (χ : F →ₐ[L] ℂ) (M : IntermediateField L ℂ) (hM : ∀ i, χ (x i) ∈ M) {y : F}
    (hy : IsAlgebraic (adjoin L (Set.range x)) y) : IsAlgebraic M (χ y) := by
  have hle : (adjoin L (Set.range x)).map χ ≤ M := by
    rw [adjoin_map, adjoin_le_iff]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact hM i
  let f : adjoin L (Set.range x) →+* M :=
    (χ.toRingHom.comp (algebraMap (adjoin L (Set.range x)) F)).codRestrict M
      fun e => hle ((map_mem_map _ χ).mpr e.2)
  exact hy.ringHom_of_comp_eq f χ f.injective (by ext e; rfl)

theorem algebraic_independence_and_dependence_map {K : Ground_1} {F : Type} [Field F] [Algebra K F] {g : ℕ} {x : Fin g → F} (hx : Dua_100 K x)
    (χ : F →+* ℂ) (hχ : χ.comp (algebraMap K F) = exists_valuation_adapted_coordinates K) :
    AlgebraicIndependent base_field (χ ∘ x) ∧ ∀ y, bounded_algebraic_relation_1 (χ ∘ x) (χ y) := by
  let h_loc_14482 : F →ₐ[K] ℂ := { χ with commutes' := fun k => RingHom.congr_fun hχ k }
  refine ⟨(hx.1.map' (f := h_loc_14482) χ.injective).extendScalars base_field, fun y => ?_⟩
  have := hx.2
  exact is_algebraic_map_of_adjoin_1 x h_loc_14482 ((adjoin base_field (Set.range (χ ∘ x))).restrictScalars K)
    (fun i => subset_adjoin base_field _ (Set.mem_range_self i)) (Algebra.IsAlgebraic.isAlgebraic y)

theorem bounded_relation_of_tangent_family {F : Type} [Field F] [Algebra base_field F] {g : ℕ} {T : Fin g → F} (hT : Dua_100 base_field T)
    (a : F →ₐ[base_field] ℂ) (y : F) : bounded_algebraic_relation_1 (a ∘ T) (a y) := by
  have := hT.2
  exact is_algebraic_map_of_adjoin_1 T a _ (fun i => subset_adjoin base_field _ (Set.mem_range_self i))
    (Algebra.IsAlgebraic.isAlgebraic y)

end w_arith.AbelianHeights_1.RelativeForm_1.NumberFieldExtensions_2
