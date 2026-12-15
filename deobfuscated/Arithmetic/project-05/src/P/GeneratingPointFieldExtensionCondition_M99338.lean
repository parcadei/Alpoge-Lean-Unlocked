import P.EffectiveFaltingsCosetCondition_M87456
import P.ReducedPeriodMatrix_M26525
import P.ArithmeticGeometryCondition_M56513

namespace AbelianSetting_1

open CategoryTheory AlgebraicGeometry MonObj Corollaries_1.LogCotangent_1 MvPolynomial

def analytic_derivative_bound : Prop :=
  ∀ (K : Ground_1) (A : AbelianVariety_1 K) (r : ℕ) (c : A.AffineRatioCover (r + 1)),
    (∀ (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ), q.IsHomogeneous m → ∃ Z : Set A.X.left, IsClosed Z ∧
      ∀ P y, c.affine_ratio_cover_point_coordinates P y → (Set.range P.left ⊆ Z ↔ aeval y q = 0)) ∧
    ∀ Y Z : Set A.X.left, IsClosed Y → IsClosed Z →
      (∀ P : A.FieldValuedPoint (algebraMap K Algebraic_1), Set.range P.left ⊆ Y → Set.range P.left ⊆ Z) → Y ⊆ Z

def intermediate_number_field_bound_1 : Prop := abelian_coordinate_compatibility → JacobianSystem → analytic_derivative_bound → coset_count_condition →
  Corollaries_1.LogCotangent_1.effective_faltings_coset_condition_1 → AbelianSetting_1.effective_faltings_coset_condition_1

def generating_point_field_extension_condition : Prop := abelian_coordinate_compatibility → projective_equation_criterion → JacobianSystem → analytic_derivative_bound → coset_count_condition →
  Corollaries_1.LogCotangent_1.coset_height_condition → AbelianSetting_1.coset_height_condition

end AbelianSetting_1
