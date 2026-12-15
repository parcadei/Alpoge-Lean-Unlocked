import P.FieldValuedPoint_M74411
import Mathlib

section

noncomputable section
namespace w_arith.V.has_negligible_height
open NumberField Height Module AbcStatement_1 MvPolynomial

structure Fra_100 (P : Pair) : Type 1 where
  B : Type
  [fintype : Fintype B]
  u : B → Fin P.n → P.K
  ne_zero : ∀ β i, u β i ≠ 0
  section_derivative_matrix_ne_zero : ∀ β, P.der_117 (u β) ≠ 0

attribute [instance] Fra_100.fintype

def eval_weighted_homogeneous_scale (P : Pair) {F : Type} [Field F] [NumberField F] (z : FieldValuedPoint P.K F) : ℝ :=
  logHeight (fun i => z.val (P.x i)) / finrank ℚ F

def polynomial_congruence_mod_ideal {γ σ L : Type} [CommRing L] (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ))
    (h : MvPolynomial (γ ⊕ σ) ℤ)
    (c : γ → L) (v : σ → L) : Prop :=
  (∀ f ∈ I, aeval (Sum.elim c v) f = 0) ∧ aeval (Sum.elim c v) h ≠ 0

def ideal_elimination_condition {γ σ : Type} (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)) (h : MvPolynomial (γ ⊕ σ) ℤ)
    (s : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] (c : γ → L) (v : σ → L), polynomial_congruence_mod_ideal I h c v →
    ∀ T : Fin s → σ, ¬ AlgebraicIndependent (IntermediateField.adjoin ℚ (Set.range c)) (v ∘ T)

def Dominates_1 {γ σ K : Type} [CommRing K] (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)) (e : σ → K) : Prop :=
  ∀ f : MvPolynomial σ ℤ, rename Sum.inr f ∈ I ↔ aeval e f = 0

namespace Fra_100
variable {P : Pair} (𝒰 : Fra_100 P)

abbrev sta_100 : Type := Fin (P.M + 1) ⊕ (𝒰.B × Fin P.n) ⊕ 𝒰.B

def gen : 𝒰.sta_100 → P.K := Sum.elim P.x (Sum.elim (fun q => 𝒰.u q.1 q.2) fun β =>
    P.der_117 (𝒰.u β))

end Fra_100

end w_arith.V.has_negligible_height

end

end

section

noncomputable section
namespace w_arith.V.has_negligible_height
open NumberField Height Module AbcStatement_1

variable {F : Type} [Field F] [NumberField F]

theorem log_product_formula_finite_support (ψ : F) (hψ : ψ ≠ 0) (S : Finset (FinitePlace F))
    (hS : ∀ w : FinitePlace F, w ∉ S → w ψ = 1) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v ψ) + ∑ w ∈ S, Real.log (w ψ) = 0 := by
  have wed_100 : ∀ v : InfinitePlace F, 0 < v ψ := fun v => v.1.pos hψ
  have hw : ∀ w : FinitePlace F, 0 < w ψ := fun w => w.1.pos hψ
  have hfin : ∏ᶠ w : FinitePlace F, w ψ = ∏ w ∈ S, w ψ := by
    apply finprod_eq_prod_of_mulSupport_subset
    intro w hw'
    by_contra h
    exact hw' (hS w h)
  have height_bound_prod := NumberField.prod_abs_eq_one hψ
  rw [hfin] at height_bound_prod
  have h := congrArg Real.log height_bound_prod
  rw [Real.log_one, Real.log_mul (Finset.prod_pos fun v _ => pow_pos (wed_100 v) _).ne'
    (Finset.prod_pos fun w _ => hw w).ne', Real.log_prod, Real.log_prod] at h
  · simpa only [Real.log_pow] using h
  · intro w _
    exact (hw w).ne'
  · intro v _
    exact (pow_pos (wed_100 v) _).ne'

end w_arith.V.has_negligible_height

end

end
