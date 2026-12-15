module
public import P.LiftOfValuationAndNonresonance_M38405

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Dual
namespace archimedean_height_product_formula
open MeasureTheory
open scoped ENNReal

def finite_measure_hypothesis_2 : Prop := ∀ (J : Type) [Fintype J] (E : J → Type) [∀ j, Field (E j)] [∀ j, Algebra base_field (E j)]
  (F : Type) [Field F] [Algebra base_field F] (i : ∀ j, E j →ₐ[base_field] F) (R : ∀ j, Subalgebra base_field (E j)) (C : Type)
  [CommRing C] [Algebra base_field C], independent_embedding_ranges i → ∀ ρ : ∀ j, R j →ₐ[base_field] C,
    ∃ ρ' : Algebra.adjoin base_field (⋃ j, i j '' (R j : Set (E j))) →ₐ[base_field] C,
      ∀ j (r : R j) (h : i j r ∈ Algebra.adjoin base_field (⋃ j, i j '' (R j : Set (E j)))), ρ' ⟨i j r, h⟩ = ρ j r

def finite_average_condition_1 : Prop := ∀ (J : Type) [Fintype J] (g G : ℕ) (e : Fin G ≃ J × Fin g)
  (f : J → (Fin g → ℂ) → ℝ≥0∞), (∀ j, ∫⁻ w, f j w < ∞) →
    ∫⁻ z : Fin G → ℂ, ∏ j, f j (fun k => z (e.symm (j, k))) = ∏ j, ∫⁻ w, f j w

end archimedean_height_product_formula
end w_arith.AbelianHeights_1.Dual
