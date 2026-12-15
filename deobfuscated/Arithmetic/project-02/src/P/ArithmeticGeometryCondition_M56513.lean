import P.SubgroupLocusFiniteCosetCover_M06268
import P.BaseChangeCompatibility_M89142

namespace AbelianSetting_1

open CategoryTheory AlgebraicGeometry MonObj NumberField Corollaries_1.LogCotangent_1 MvPolynomial

def abelian_coordinate_compatibility : Prop :=
  ∀ (K : Ground_1) (A : AbelianVariety_1 K) (r : ℕ) (c : A.AffineRatioCover (r + 1)),
    ∃ (n : ℕ) (ρ : Fin n → MvPolynomial (Fin (r + 1)) K) (T : PolynomialGroupFunctor ρ)
      (e : Additive (A.FieldValuedPoint (algebraMap K Algebraic_1)) ≃+ T.WittCoordinateLift Algebraic_1), Homogeneous_1 ρ ∧ (∀ j, T.AnalyticGroupCoordinatesAtOne j) ∧
      ∀ P y, T.BaseChangeCompatibility (e (.ofMul P)) y ↔ c.affine_ratio_cover_point_coordinates P y

def projective_equation_criterion : Prop :=
  ∀ (K : Ground_1) (A : AbelianVariety_1 K) (r : ℕ) (c : A.AffineRatioCover (r + 1)) (X : Set A.X.left), IsClosed X →
    ∃ (n : ℕ) (σ : Fin n → MvPolynomial (Fin (r + 1)) K), Homogeneous_1 σ ∧
      ∀ P y, c.affine_ratio_cover_point_coordinates P y → (Set.range P.left ⊆ X ↔ ∀ i, aeval y (σ i) = 0)

def abelian_variety_affine_ratio_cover : Prop := ∀ (K : Ground_1) [NumberField K] (A : AbelianVariety_1 K), ∃ m, Nonempty (A.AffineRatioCover m)

def geometric_height_condition_1 : Prop :=
  abelian_variety_affine_ratio_cover → abelian_coordinate_compatibility → projective_equation_criterion → JacobianSystem → empty_family_coset_index_condition → subgroup_locus_finite_coset_cover

def arithmetic_geometry_condition_11 : Prop := abelian_coordinate_compatibility → projective_equation_criterion → JacobianSystem → effective_faltings_cosets_3 → infinite_translate_subgroup_or_height_bound

end AbelianSetting_1
