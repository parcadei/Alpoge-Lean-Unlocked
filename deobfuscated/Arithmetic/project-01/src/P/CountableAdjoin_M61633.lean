module
public import P.MatrixBoundsOfEntrywiseApprox_M48802

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.RelativeForm_1.NumberFieldExtensions_2
open w_arith.AbelianHeights_1.Neron_1 w_arith.AbelianHeights_1.Dual w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39 NumberField Polynomial IntermediateField
open scoped NNReal ENNReal
variable [Algebra base_field ℂ]

def relative_algebraic_closure {J : Type} (t : J → ℂ) : IntermediateField base_field ℂ :=
  (algebraicClosure (adjoin base_field (Set.range t)) ℂ).restrictScalars base_field

theorem mem_algebraic_locus_iff {J : Type} {t : J → ℂ} {z : ℂ} : z ∈ relative_algebraic_closure t ↔ bounded_algebraic_relation_1 t z :=
  mem_algebraicClosure_iff

def generated_complex_subfield (B : IntermediateField base_field ℂ) {J : Type} (t : J → ℂ) : Subfield ℂ :=
  (algebraicClosure (adjoin B (Set.range t)) ℂ).toSubfield

theorem mem_algebraic_closure_iff_1 {B : IntermediateField base_field ℂ} {J : Type} {t : J → ℂ} {z : ℂ} :
    z ∈ generated_complex_subfield B t ↔ IsAlgebraic (adjoin B (Set.range t)) z :=
  mem_algebraicClosure_iff

theorem base_mem_algebraic_closure {B : IntermediateField base_field ℂ} {J : Type} (t : J → ℂ) {z : ℂ} (hz : z ∈ B) :
    z ∈ generated_complex_subfield B t :=
  mem_algebraic_closure_iff_1.mpr ((isAlgebraic_algebraMap (⟨z, hz⟩ : B)).tower_top (adjoin B (Set.range t)))

theorem mem_algebraic_locus_of_relation (B : IntermediateField base_field ℂ) {J : Type} {t : J → ℂ} {z : ℂ}
    (hz : bounded_algebraic_relation_1 t z) : z ∈ generated_complex_subfield B t := by
  rw [mem_algebraic_closure_iff_1]
  have hle : (adjoin base_field (Set.range t)).toSubfield ≤ (adjoin B (Set.range t)).toSubfield := fun x hx =>
    (adjoin_le_iff.mpr fun y hy => subset_adjoin B _ hy :
      adjoin base_field (Set.range t) ≤ (adjoin B (Set.range t)).restrictScalars base_field) hx
  let : Algebra (adjoin base_field (Set.range t)) (adjoin B (Set.range t)) :=
    (Subfield.inclusion hle).toAlgebra
  have : IsScalarTower (adjoin base_field (Set.range t)) (adjoin B (Set.range t)) ℂ :=
    .of_algebraMap_eq fun _ => rfl
  exact IsAlgebraic.tower_top (adjoin B (Set.range t)) (K := adjoin base_field (Set.range t)) hz

theorem countable_adjoin {J : Type} [Finite J] (t : J → ℂ) : Countable (adjoin base_field (Set.range t)) := by
  have hQ : Cardinal.mk base_field ≤ Cardinal.aleph0 :=
    (Algebra.IsAlgebraic.cardinalMk_le_max ℚ base_field).trans (by simp)
  have hs : Cardinal.mk (Set.range t) ≤ Cardinal.aleph0 :=
    Cardinal.mk_le_aleph0_iff.mpr (Set.finite_range t).countable.to_subtype
  exact Cardinal.mk_le_aleph0_iff.mp ((cardinalMk_adjoin_le base_field (Set.range t)).trans
    (max_le (max_le hQ hs) le_rfl))

theorem countable_algebraic_locus (B : IntermediateField base_field ℂ) [Countable B] {J : Type} [Finite J] (t : J → ℂ) :
    Countable (generated_complex_subfield B t) := by
  have hB : Cardinal.mk B ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  have hs : Cardinal.mk (Set.range t) ≤ Cardinal.aleph0 :=
    Cardinal.mk_le_aleph0_iff.mpr (Set.finite_range t).countable.to_subtype
  have hK : Cardinal.mk (adjoin B (Set.range t)) ≤ Cardinal.aleph0 :=
    (cardinalMk_adjoin_le B (Set.range t)).trans (max_le (max_le hB hs) le_rfl)
  have : Module.IsTorsionFree (adjoin B (Set.range t)) (algebraicClosure (adjoin B (Set.range t)) ℂ) :=
    DivisionSemiring.to_moduleIsTorsionFree
  have hL := Algebra.IsAlgebraic.cardinalMk_le_max (adjoin B (Set.range t))
    (algebraicClosure (adjoin B (Set.range t)) ℂ)
  exact Cardinal.mk_le_aleph0_iff.mp (hL.trans (max_le hK le_rfl))

theorem algebraic_independent_sum_elim_1 {I J : Type} {u : I → ℂ} {t : J → ℂ} (hu : AlgebraicIndependent base_field u)
    (B : IntermediateField base_field ℂ) (huB : ∀ i, u i ∈ B) (ht : AlgebraicIndependent B t) :
    AlgebraicIndependent base_field (Sum.elim u t) := by
  have hsub : Set.range u ⊆ Set.range (algebraMap B ℂ) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨u i, huB i⟩, rfl⟩
  have h := hu.sumElim_of_tower hsub ht
  convert h.comp Sum.swap Sum.swap_leftInverse.injective using 1
  ext (i | j) <;> rfl

end w_arith.AbelianHeights_1.RelativeForm_1.NumberFieldExtensions_2
