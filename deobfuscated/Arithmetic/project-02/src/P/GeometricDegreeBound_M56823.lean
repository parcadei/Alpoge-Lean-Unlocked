import P.FieldValuedPoint_M38506

namespace AbelianSetting_1

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module

def geometric_degree_bound_1 (α : ℕ → ℕ) : Prop :=
  ∀ (K : Ground_1) [NumberField K] (A : AbelianVariety_1 K) (r : ℕ) (c : A.AffineRatioCover (r + 1)) (X : Set A.X.left), IsClosed X →
    ∃ (g : ℕ) (𝓗 : ℕ → Finset (Subgroup (A.FieldValuedPoint (algebraMap K Algebraic_1)))), ∀ (F : Ground_1) [NumberField F], K ≤ F →
      ∀ (P : A.FieldValuedPoint (algebraMap K Algebraic_1)) (n : ℕ) (z : Fin (r + 1) → F), Set.range P.left ⊆ X → n ≠ 0 →
        c.affine_ratio_cover_point_coordinates (P ^ n) (fun l => z l) → ∃ H ∈ 𝓗 (finrank ℚ F), ∃ (Q : A.FieldValuedPoint (algebraMap K Algebraic_1))
          (F' : Ground_1) (_ : NumberField F') (y : Fin (r + 1) → F'), F ≤ F' ∧ c.affine_ratio_cover_point_coordinates Q (fun l => y l) ∧
          Q⁻¹ * P ∈ H ∧ (∀ b ∈ H, Set.range (Q * b).left ⊆ X) ∧ finrank ℚ F' ≤ α (g + finrank ℚ F) * finrank ℚ F ∧
          logHeight y ≤ α (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

namespace SemiAbelianExtension

def geometric_degree_height_bound (α : ℕ → ℕ) (β : ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : Ground_1) [NumberField K] (G : SemiAbelianExtension K), ∃ (m : ℕ) (c : G.AffineRatioCover m),
    ∀ X : Set G.X.left, IsClosed X → ∃ (g : ℕ) (𝓗 : Finset (Subgroup G.FieldValuedPoint)), ∀ (F : Ground_1) [NumberField F], K ≤ F →
      ∀ (P : G.FieldValuedPoint) (z : Fin m → F), c.affine_ratio_cover_point_coordinates P (fun l => z l) → Set.range P.left ⊆ X →
        ∃ H ∈ 𝓗, ∃ (Q : G.FieldValuedPoint) (F' : Ground_1) (_ : NumberField F') (y : Fin m → F'), F ≤ F' ∧
          c.affine_ratio_cover_point_coordinates Q (fun l => y l) ∧ Q⁻¹ * P ∈ H ∧ (∀ b ∈ H, Set.range (Q * b).left ⊆ X) ∧
          finrank ℚ F' ≤ α g * finrank ℚ F ∧
          logHeight y ≤ α g * c.affine_ratio_height z + β g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end SemiAbelianExtension
end AbelianSetting_1
