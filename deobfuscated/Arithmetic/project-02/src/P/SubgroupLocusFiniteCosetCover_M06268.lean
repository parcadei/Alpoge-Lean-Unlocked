import P.Value_M64896

namespace AbelianSetting_1

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module

def subgroup_locus_finite_coset_cover : Prop :=
  ∀ (K : Ground_1) [NumberField K] (A : AbelianVariety_1 K) (X : Set A.X.left), IsClosed X →
    ∀ Γ : Subgroup (A.FieldValuedPoint (algebraMap K Algebraic_1)), Γ.FG →
      ∃ s : Finset (A.FieldValuedPoint (algebraMap K Algebraic_1) × Subgroup (A.FieldValuedPoint (algebraMap K Algebraic_1))),
        ∀ P, (P ∈ Γ ∧ Set.range P.left ⊆ X) ↔ ∃ c ∈ s, c.1⁻¹ * P ∈ c.2

def infinite_translate_subgroup_or_height_bound : Prop :=
  ∀ (K : Ground_1) [NumberField K] (A : AbelianVariety_1 K) (m : ℕ) (c : A.AffineRatioCover m) (X : Set A.X.left), IsClosed X →
    ∃ B : ℕ → ℝ, ∀ (F : Ground_1) [NumberField F], K ≤ F →
      ∀ (P : A.FieldValuedPoint (algebraMap K Algebraic_1)) (z : Fin m → F), c.affine_ratio_cover_point_coordinates P (fun l => z l) →
        Set.range P.left ⊆ X →
        (∃ H : Subgroup (A.FieldValuedPoint (algebraMap K Algebraic_1)), Infinite H ∧ ∀ b ∈ H, Set.range (P * b).left ⊆ X) ∨
          logHeight z ≤ B (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end AbelianSetting_1
