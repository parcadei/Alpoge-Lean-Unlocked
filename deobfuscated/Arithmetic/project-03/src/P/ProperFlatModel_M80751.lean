import P.IntegralThetaFamily_M09421

namespace NumberFieldEmbeddings_1

open Eff_100 CategoryTheory Limits AlgebraicGeometry MvPolynomial MonoidalCategory CartesianMonoidalCategory
  TensorProduct

variable {K : Equ_100} {A : Abe_100 K} {ι : Type} {c : AffineRatioCover A.X ι} {O : ValuationSubring K}
  {G : Over (Spec (.of O))} {j : A.X.left ⟶ G.left}

structure ProperFlatModel (c : AffineRatioCover A.X ι) (G : Over (Spec (.of O))) (j : A.X.left ⟶ G.left) : Prop where
  proper : IsProper G.hom
  flat : Flat G.hom
  tangent_finrank_eq_trdeg_of_adjoin_eq_top : IsPullback j A.X.hom G.hom (specMap_1 O.subtype)
  points : ∀ (F : Type) [Field F] (i : K →+* F) (R : Subring F) [IsLocalRing R] (P : WittCoordinateLift A i), (∀ a ∈ O, i a ∈ R) →
    ((∃ Q : Spec (.of R) ⟶ G.left, specMap_1 R.subtype ≫ Q = P.derivation_compatibility_of_realizations ≫ j) ↔
      ∃ x, c.represents_in_ratio_cover P.derivation_compatibility_of_realizations x ∧ projective_polynomial_condition R x 1)
  exists_curve_derivation_bound : ∀ y : G.left, ∃ (U : G.left.Opens) (k : ι) (φ : MvPolynomial ι O →+* Γ(G.left, U)), y ∈ U ∧
    IsAffineOpen U ∧ Function.Surjective φ ∧ j ⁻¹ᵁ U = c.domain k ∧ ∀ (F : Type) [Field F] (i : K →+* F) (P : WittCoordinateLift A i) x,
      c.represents_in_ratio_cover P.derivation_compatibility_of_realizations x → x k = 1 → ∀ p, ev (P.derivation_compatibility_of_realizations ≫ j) U (φ p) = eval₂ (i.comp O.subtype) x p

open MonObj in
def tensor_multiplication_condition (j : A.X.left ⟶ G.left) (d : G ⊗ G ⟶ G) : Prop := ∀ {T : Over (Spec (.of K))} (P Q : T ⟶ A.X)
  (s : T.left ⟶ (G ⊗ G).left), s ≫ (fst G G).left = P.left ≫ j → s ≫ (snd G G).left = Q.left ≫ j →
    s ≫ d.left = (P / Q).left ≫ j

end NumberFieldEmbeddings_1
