module
public import P.MatrixBoundsOfEntrywiseApprox_M48802
public import Mathlib.SetTheory.Cardinal.Subfield
public import Mathlib.FieldTheory.AlgebraicClosure

@[expose] public section

noncomputable section
open w_arith.AbelianHeights_1.RelativeForm_1 w_arith.AbelianHeights_1.Dual NumberField IntermediateField Polynomial
open scoped NNReal
namespace w_arith.AbelianHeights_1.RelativeForm_1.IntermediateFieldCoordinates

variable [Algebra base_field ℂ]

theorem map_laurent_series_algebra_map (σ : ℂ ≃+* ℂ) (q : base_field) :
    ∃ q' : base_field, σ (algebraMap base_field ℂ q) = algebraMap base_field ℂ q' := by
  set f := algebraMap base_field ℂ
  have hq : IsIntegral ℚ q := (Algebra.IsAlgebraic.isAlgebraic q).isIntegral
  have hp0 : (minpoly ℚ q).map (algebraMap ℚ base_field) ≠ 0 :=
    Polynomial.map_ne_zero (minpoly.ne_zero hq)
  have scaled_root_bound : (((minpoly ℚ q).map (algebraMap ℚ base_field)).map f).IsRoot (σ (f q)) := by
    rw [Polynomial.IsRoot, Polynomial.map_map, Polynomial.eval_map]
    have h1 : f.comp (algebraMap ℚ base_field) = (σ : ℂ →+* ℂ).comp (f.comp (algebraMap ℚ base_field)) :=
      RingHom.ext_rat _ _
    have h2 := minpoly.aeval ℚ q
    rw [Polynomial.aeval_def] at h2
    rw [h1, show σ (f q) = (σ : ℂ →+* ℂ) (f q) from rfl, ← Polynomial.hom_eval₂,
      ← Polynomial.hom_eval₂, h2, map_zero, map_zero]
  obtain ⟨q', hq'⟩ := (IsAlgClosed.splits _).mem_range_of_isRoot hp0 scaled_root_bound
  exact ⟨q', hq'.symm⟩

theorem algebraic_relation_map {J : Type} (σ : ℂ ≃+* ℂ) {t : J → ℂ} {y : ℂ} (hy : bounded_algebraic_relation_1 t y) :
    bounded_algebraic_relation_1 (fun j => σ (t j)) (σ y) := by
  set K := IntermediateField.adjoin base_field (Set.range t)
  set K' := IntermediateField.adjoin base_field (Set.range fun j => σ (t j))
  have hmem : ∀ x : K, σ (x : ℂ) ∈ K' := by
    have hle : K.toSubfield ≤ K'.toSubfield.comap (σ : ℂ →+* ℂ) := by
      rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro s (⟨q, rfl⟩ | ⟨j, rfl⟩)
      · obtain ⟨q', hq'⟩ := map_laurent_series_algebra_map σ q
        change σ (algebraMap base_field ℂ q) ∈ K'
        rw [hq']
        exact K'.algebraMap_mem q'
      · exact IntermediateField.subset_adjoin base_field _ ⟨j, rfl⟩
    intro x
    exact hle x.2
  let φ : K →+* K' := RingHom.codRestrict ((σ : ℂ →+* ℂ).comp (algebraMap K ℂ)) K' hmem
  obtain ⟨p, hp, hpy⟩ := hy
  refine ⟨p.map φ, (Polynomial.map_ne_zero_iff φ.injective).mpr hp, ?_⟩
  have hcomp : (algebraMap K' ℂ).comp φ = (σ : ℂ →+* ℂ).comp (algebraMap K ℂ) := rfl
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, show σ y = (σ : ℂ →+* ℂ) y from rfl,
    ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hpy, map_zero]

end w_arith.AbelianHeights_1.RelativeForm_1.IntermediateFieldCoordinates
