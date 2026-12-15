module
public import P.ConeTangentCoordinates_M52403

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.cone_polynomial_condition_2

open MvPolynomial Matrix w_arith.V.EffectiveForm_1

def selected_minor {R Q : Type} [CommRing R] {g k : ℕ} (A : Fin g → Q → R) (col : Fin k → Q)
    (σ : Fin (g - k) ⊕ Fin k ≃ Fin g) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j => A (σ (.inr i)) (col j)

def complementary_minor_entry {R Q : Type} [CommRing R] {g k : ℕ} (A : Fin g → Q → R) (col : Fin k → Q)
    (σ : Fin (g - k) ⊕ Fin k ≃ Fin g) (i : Fin (g - k)) (j : Fin g) : R :=
  Sum.elim (fun i' => if i = i' then (selected_minor A col σ).det else 0)
    (fun s => -(((fun t => A (σ (.inl i)) (col t)) ᵥ* (selected_minor A col σ).adjugate) s)) (σ.symm j)

def polynomial_minor_condition : Prop :=
  ∀ (K Q E : Type) [Field K] (g k : ℕ) (A : Fin g → Q → K) (C : E → Fin g → K) (E₀ : Fin g → E) (P : K)
    (col : Fin k → Q), P ≠ 0 → (∀ i j, C (E₀ i) j = if i = j then P else 0) →
    independent_columns (fun e q => P⁻¹ * ∑ j, C e j * A j q) col →
    k ≤ g ∧ ∃ σ : Fin (g - k) ⊕ Fin k ≃ Fin g, (selected_minor A col σ).det ≠ 0 ∧
      (∀ i q, ∑ j, complementary_minor_entry A col σ i j * A j q = 0) ∧
      ∀ I : Fin k → E, (selected_minor A col σ).det ^ (g - k) *
          (Matrix.of fun a b => ∑ j, C (I a) j * A j (col b)).det =
        (selected_minor A col σ).det *
          (Matrix.of fun a b => Sum.elim (complementary_minor_entry A col σ) (fun i => C (I i)) a (σ b)).det

def polynomial_elimination_condition_18 : Prop :=
  ∀ (ι J K F : Type) [Fintype J] [Field K] [Field F] (w : ι → K) (x : ι → F) (a b : J → MvPolynomial ι ℤ),
    Specialises_1 w x → (∀ j, aeval w (b j) ≠ 0) → (∀ j, aeval x (b j) ≠ 0) →
      Specialises_1 (Sum.elim w fun j => aeval w (a j) / aeval w (b j))
        (Sum.elim x fun j => aeval x (a j) / aeval x (b j))

end w_arith.AbelianHeights_1.GradedOperatorExpansion.cone_polynomial_condition_2
