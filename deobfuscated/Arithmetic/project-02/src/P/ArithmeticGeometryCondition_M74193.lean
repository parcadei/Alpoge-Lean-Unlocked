import P.FieldValuedPoint_M38506
import P.ArithmeticGeometryCondition_M56513
import P.AdditiveGroupFunctorLift_M24910

namespace AbelianSetting_1.SemiAbelianExtension

open CategoryTheory AlgebraicGeometry MonObj NumberField Corollaries_1.LogCotangent_1 MvPolynomial

def semiabelian_polynomial_functor_model : Prop :=
  ∀ (K : Ground_1) [NumberField K] (G : SemiAbelianExtension K), ∃ (r n : ℕ) (ρ : Fin n → MvPolynomial (Fin (r + 1)) K)
    (T : PolynomialGroupFunctor ρ) (X : AdditiveGroupFunctorLift T G.t) (ψ : ∀ (R : Type) [CommRing R] [Algebra K R],
      X.WittCoordinateLift R ≃+ Additive (Over.mk (specMap_1 (algebraMap K R)) ⟶ G.X)), Homogeneous_1 ρ ∧ (∀ j, T.AnalyticGroupCoordinatesAtOne j) ∧
      ∀ (R S : Type) [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] (f : R →ₐ[K] S) (P : X.WittCoordinateLift R),
        (ψ S (X.map f P)).toMul.left = specMap_1 (f : R →+* S) ≫ (ψ R P).toMul.left

def rational_point_condition_2 : Prop := abelian_variety_affine_ratio_cover → semiabelian_polynomial_functor_model

def arithmetic_geometry_condition_2 : Prop :=
  ∀ (K : Ground_1) (G : SemiAbelianExtension K) (r : ℕ) (κ : Type) (ρ : κ → MvPolynomial (Fin (r + 1)) K)
    (T : PolynomialGroupFunctor ρ) (ψ : ∀ (R : Type) [CommRing R] [Algebra K R],
      T.WittCoordinateLift R ≃+ Additive (Over.mk (specMap_1 (algebraMap K R)) ⟶ G.X)),
    (∀ (R S : Type) [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] (f : R →ₐ[K] S) (P : T.WittCoordinateLift R),
      (ψ S (T.map f P)).toMul.left = specMap_1 (f : R →+* S) ≫ (ψ R P).toMul.left) →
    (∃ c : G.AffineRatioCover (r + 1), (∀ o, c.AnalyticGroupCoordinatesAtOne o ↔ T.AnalyticGroupCoordinatesAtOne o) ∧
      ∀ P y, T.BaseChangeCompatibility P y ↔ c.affine_ratio_cover_point_coordinates (ψ Algebraic_1 P).toMul y) ∧
    ∀ X : Set G.X.left, IsClosed X → ∃ (n : ℕ) (σ : Fin n → MvPolynomial (Fin (r + 1)) K), Homogeneous_1 σ ∧
      ∀ P y, T.BaseChangeCompatibility P y → (Set.range (ψ Algebraic_1 P).toMul.left ⊆ X ↔ ∀ i, aeval y (σ i) = 0)

def arithmetic_geometry_condition_4 : Prop := semiabelian_polynomial_functor_model → additive_lift_polynomial_presentation → exists_complete_projective_addition_laws → arithmetic_geometry_condition_2 → exists_projective_addition_model

def arithmetic_geometry_condition_11 : Prop := exists_projective_addition_model → effective_faltings_cosets_3 → infinite_translate_subgroup_or_height_bound

def geometric_height_condition_1 : Prop := exists_projective_addition_model → Corollaries_1.LogCotangent_1.subgroup_locus_finite_coset_cover → subgroup_locus_finite_coset_cover

end AbelianSetting_1.SemiAbelianExtension
