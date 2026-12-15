import P.SubgroupLocusFiniteCosetCover_M06268
import P.CoeffHeight_M88948

namespace AbelianSetting_1

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial Corollaries_1.LogCotangent_1

def AbelianVariety_1.AffineRatioCover.projective_law_condition {F : Ground_1} {A : AbelianVariety_1 F} {r n : ℕ} (c : A.AffineRatioCover (r + 1)) (X : Set A.X.left)
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F) : Prop :=
  ∀ (P Q : A.FieldValuedPoint (algebraMap F Algebraic_1)) x y, Set.range P.left ⊆ X → Set.range Q.left ⊆ X → c.affine_ratio_cover_point_coordinates P x →
    c.affine_ratio_cover_point_coordinates Q y → (∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0) ∧
      ∀ j l, aeval (Sum.elim x y) (law j l) ≠ 0 → c.affine_ratio_cover_point_coordinates (P * Q⁻¹) fun l => aeval (Sum.elim x y) (law j l)

def effective_faltings_bound_1 (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Ground_1) [NumberField F] (A : AbelianVariety_1 F) (r : ℕ) (c : A.AffineRatioCover (r + 1)) (X : Set A.X.left)
    (m n : ℕ) (σ : Fin m → MvPolynomial (Fin (r + 1)) F)
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F), Homogeneous_1 σ →
    (∀ y : Fin (r + 1) → Algebraic_1, y ≠ 0 →
      ((∀ i, aeval y (σ i) = 0) ↔ ∃ P, c.affine_ratio_cover_point_coordinates P y ∧ Set.range P.left ⊆ X)) → c.projective_law_condition X law →
    m + n + r ≤ g → (∀ i, (σ i).totalDegree ≤ g) → (∀ j l, (law j l).totalDegree ≤ g) →
    ∀ (P : A.FieldValuedPoint (algebraMap F Algebraic_1)) (z : Fin (r + 1) → F), c.affine_ratio_cover_point_coordinates P (fun l => z l) → Set.range P.left ⊆ X →
      (∃ H : Subgroup (A.FieldValuedPoint (algebraMap F Algebraic_1)), Infinite H ∧ ∀ b ∈ H, Set.range (P * b).left ⊆ X) ∨
        logHeight z ≤ a g * (∑ i, coeffHeight_1 (σ i) + ∑ j, ∑ l, coeffHeight_1 (law j l)) +
          B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def effective_faltings_condition_3 : Prop :=
  ∀ (F : Ground_1) [NumberField F] (A : AbelianVariety_1 F) (r : ℕ) (c : A.AffineRatioCover (r + 1)) (X : Set A.X.left),
    IsClosed X → ∃ (m n : ℕ) (σ : Fin m → MvPolynomial (Fin (r + 1)) F)
      (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F), Homogeneous_1 σ ∧
      (∀ y : Fin (r + 1) → Algebraic_1, y ≠ 0 →
        ((∀ i, aeval y (σ i) = 0) ↔ ∃ P, c.affine_ratio_cover_point_coordinates P y ∧ Set.range P.left ⊆ X)) ∧ c.projective_law_condition X law

end AbelianSetting_1
