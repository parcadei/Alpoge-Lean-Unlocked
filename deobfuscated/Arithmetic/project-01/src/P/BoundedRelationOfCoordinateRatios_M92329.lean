module
public import P.MatrixBoundsOfEntrywiseApprox_M48802
public import Mathlib.SetTheory.Cardinal.Subfield
public import Mathlib.FieldTheory.AlgebraicClosure

@[expose] public section

noncomputable section
open w_arith.AbelianHeights_1.RelativeForm_1 w_arith.AbelianHeights_1.Dual NumberField IntermediateField Polynomial
open scoped NNReal
namespace w_arith.AbelianHeights_1.RelativeForm_1.IntermediateFieldCoordinates

private theorem is_algebraic_of_injective {R S : Type*} [CommRing R] [CommRing S] [Algebra R ℂ]
    [Algebra S ℂ] (f : R →+* S) (hf : Function.Injective f)
    (hc : (algebraMap S ℂ).comp f = algebraMap R ℂ) {y : ℂ}
    (hy : IsAlgebraic R y) : IsAlgebraic S y := by
  obtain ⟨p, hp, hpy⟩ := hy
  refine ⟨p.map f, (Polynomial.map_ne_zero_iff hf).mpr hp, ?_⟩
  rw [aeval_def, eval₂_map, hc]
  exact hpy

variable [Algebra base_field ℂ]

theorem bounded_relation_of_coordinate_ratios {J : Type} {t : J → ℂ} {y : ℂ} (h : y ∈ adjoin base_field (Set.range t)) :
    bounded_algebraic_relation_1 t y :=
  isAlgebraic_algebraMap (R := adjoin base_field (Set.range t)) (⟨y, h⟩ : adjoin base_field (Set.range t))

theorem bounded_relation_trans {I J : Type} {v : I → ℂ} {t : J → ℂ} {y : ℂ}
    (h : ∀ i, v i ∈ adjoin base_field (Set.range t)) (hy : bounded_algebraic_relation_1 v y) : bounded_algebraic_relation_1 t y := by
  have hle : adjoin base_field (Set.range v) ≤ adjoin base_field (Set.range t) :=
    adjoin_le_iff.mpr (Set.range_subset_iff.mpr h)
  exact is_algebraic_of_injective (IntermediateField.inclusion hle).toRingHom
    (IntermediateField.inclusion hle).toRingHom.injective (RingHom.ext fun _ => rfl) hy

theorem bounded_relation_closure {J : Type} {t : J → ℂ} {S : Set ℂ} (hS : ∀ y ∈ S, bounded_algebraic_relation_1 t y) :
    ∀ y ∈ Subfield.closure S, bounded_algebraic_relation_1 t y := by
  intro y hy
  have hle : Subfield.closure S ≤ (algebraicClosure (adjoin base_field (Set.range t)) ℂ).toSubfield :=
    Subfield.closure_le.mpr fun z hz => mem_algebraicClosure_iff.mpr (hS z hz)
  exact mem_algebraicClosure_iff.mp (hle hy)

theorem bounded_relation_of_monic_root {G : ℕ} {u : Fin G → ℂ} {Φ : (MvPolynomial (Fin G) base_field)[X]}
    (hΦ : Φ.Monic) {y : ℂ}
    (hy : Φ.eval₂ (MvPolynomial.aeval u).toRingHom y = 0) : bounded_algebraic_relation_1 u y := by
  set A := adjoin base_field (Set.range u)
  let φ : MvPolynomial (Fin G) base_field →+* A :=
    (MvPolynomial.aeval fun i => (⟨u i, subset_adjoin _ _ ⟨i, rfl⟩⟩ : A)).toRingHom
  have hc : (algebraMap A ℂ).comp φ = (MvPolynomial.aeval u).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [φ]
    · intro i
      simp [φ]
  refine ⟨Φ.map φ, (hΦ.map φ).ne_zero, ?_⟩
  rw [aeval_def, eval₂_map, hc]
  exact hy

private theorem adjoin_le_algebraic_closure {J : Type} {T : J → ℂ} {E : Subfield ℂ}
    (hT : ∀ j, T j ∈ E) :
    (adjoin base_field (Set.range T)).toSubfield ≤ (algebraicClosure E ℂ).toSubfield := by
  rw [adjoin_toSubfield, Subfield.closure_le]
  rintro z (⟨a, rfl⟩ | ⟨j, rfl⟩)
  · rw [SetLike.mem_coe, IntermediateField.mem_toSubfield, mem_algebraicClosure_iff]
    obtain ⟨p, hp, hpa⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a
    have hq : IsAlgebraic ℚ (algebraMap base_field ℂ a) := by
      refine ⟨p, hp, ?_⟩
      rw [aeval_def,
        ← RingHom.ext_rat ((algebraMap base_field ℂ).comp (algebraMap ℚ base_field)) (algebraMap ℚ ℂ),
        ← hom_eval₂, ← aeval_def, hpa, map_zero]
    exact is_algebraic_of_injective (algebraMap ℚ E) (algebraMap ℚ E).injective
      (RingHom.ext_rat _ _) hq
  · rw [SetLike.mem_coe, IntermediateField.mem_toSubfield, mem_algebraicClosure_iff]
    exact isAlgebraic_algebraMap (R := E) (⟨T j, hT j⟩ : E)

theorem algebraic_of_bounded_relation {J : Type} {T : J → ℂ} {E : Subfield ℂ} (hT : ∀ j, T j ∈ E) {y : ℂ}
    (hy : bounded_algebraic_relation_1 T y) : IsAlgebraic E y := by
  have hle := adjoin_le_algebraic_closure hT
  let f : adjoin base_field (Set.range T) →+* algebraicClosure E ℂ :=
    { toFun := fun x => ⟨x.1, hle x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hC : IsAlgebraic (algebraicClosure E ℂ) y :=
    is_algebraic_of_injective f f.injective (RingHom.ext fun _ => rfl) hy
  exact hC.restrictScalars E

end w_arith.AbelianHeights_1.RelativeForm_1.IntermediateFieldCoordinates
