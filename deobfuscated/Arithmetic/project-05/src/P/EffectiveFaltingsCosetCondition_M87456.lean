import P.SubgroupLocusFiniteCosetCover_M06268
import P.Value_M53349

namespace AbelianSetting_1

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial Corollaries_1.GeneratedCotangent_1

def effective_faltings_coset_condition_1 : Prop :=
  ∀ (K : Ground_1) [NumberField K] (A : AbelianVariety_1 K) (r : ℕ) (c : A.AffineRatioCover (r + 1))
    (s : MvPolynomial (Fin (r + 1)) K) (e : ℕ), s.IsHomogeneous e → (∃ P y, c.affine_ratio_cover_point_coordinates P y ∧ aeval y s ≠ 0) →
    (∀ (f : MvPolynomial (Fin (r + 1)) K) (m : ℕ), f.IsHomogeneous m →
      (∀ P y, c.affine_ratio_cover_point_coordinates P y → aeval y s = 0 → aeval y f = 0) → ∀ j, ∃ t : MvPolynomial (Fin (r + 1)) K,
        ∀ P y, c.affine_ratio_cover_point_coordinates P y → y j = 1 → aeval y f = aeval y (s * t)) →
    ∀ ε > (0 : ℝ), ∃ (Z : Set A.X.left) (B : ℕ → ℝ), IsClosed Z ∧ Z ≠ Set.univ ∧ ∀ (F : Ground_1) [NumberField F] (h : K ≤ F)
      (P : A.FieldValuedPoint (algebraMap K Algebraic_1)) (z : Fin (r + 1) → F), c.affine_ratio_cover_point_coordinates P (fun l => z l) →
      (∃ H : Subgroup (A.FieldValuedPoint (algebraMap K Algebraic_1)), Infinite H ∧ ∀ b ∈ H, Set.range (P * b).left ⊆ Z) ∨
        (e - ε) * logHeight z ≤ tuple_height_weight z (eval₂ (IntermediateField.inclusion h : K →+* F) z s) e +
          B (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def coset_height_condition : Prop :=
  ∀ (K : Ground_1) [NumberField K] (A : AbelianVariety_1 K) (r : ℕ) (c : A.AffineRatioCover (r + 1)) (n : ℕ)
    (σ : Fin n → MvPolynomial (Fin (r + 1)) K) (e : ℕ), (∀ i, (σ i).IsHomogeneous e) → ∀ W : Set A.X.left, IsClosed W →
    (∀ P y, c.affine_ratio_cover_point_coordinates P y → (∀ i, aeval y (σ i) = 0) → Set.range P.left ⊆ W) →
    (∀ Y ⊆ W, IsClosed Y → IsIrreducible Y → ∃ Y', IsClosed Y' ∧ IsIrreducible Y' ∧ Y ⊂ Y' ∧ Y' ≠ Set.univ) →
    ∀ ε > (0 : ℝ), ∃ (Z : Set A.X.left) (B : ℕ → ℝ), IsClosed Z ∧ Z ≠ Set.univ ∧ ∀ (F : Ground_1) [NumberField F] (h : K ≤ F)
      (P : A.FieldValuedPoint (algebraMap K Algebraic_1)) (z : Fin (r + 1) → F), c.affine_ratio_cover_point_coordinates P (fun l => z l) →
      (∃ H : Subgroup (A.FieldValuedPoint (algebraMap K Algebraic_1)), Infinite H ∧ ∀ b ∈ H, Set.range (P * b).left ⊆ Z) ∨
        (e - ε) * logHeight z ≤ logHeight (fun i => eval₂ (IntermediateField.inclusion h : K →+* F) z (σ i)) +
          B (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end AbelianSetting_1
