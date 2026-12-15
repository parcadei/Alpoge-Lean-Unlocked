module
public import P.AdditiveGroupFunctorLift_M24910

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace AdditiveGroupFunctorLift
variable {T : PolynomialGroupFunctor ρ} {t : ℕ} (X : AdditiveGroupFunctorLift T t)

def field_vector_matrix_condition : Prop :=
  ∀ b, ∃ σ : ∀ (R : Type) [CommRing R] [Algebra k R], {x : Fin (r + 1) → R // x b = 1 ∧ ∀ i, aeval x (ρ i) = 0} →
      X.WittCoordinateLift R,
    (∀ (R : Type) [CommRing R] [Algebra k R] x, T.EtaleSolution (X.proj (σ R x)) b x.1) ∧
    ∀ (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) x y,
      (∀ l, y.1 l = f (x.1 l)) → X.map f (σ R x) = σ S y

def polynomial_order_condition_5 : Prop :=
  ∃ (r' n : ℕ) (ρ' : Fin n → MvPolynomial (Fin (r' + 1)) k) (T' : PolynomialGroupFunctor ρ')
    (φ : ∀ (R : Type) [CommRing R] [Algebra k R], X.WittCoordinateLift R ≃+ T'.WittCoordinateLift R) (o : Fin (r' + 1)) (e : Fin (r' + 1) → k)
    (ω : HomogeneousCoefficientSystem ρ') (h : ω.g = r' + 1), Homogeneous_1 ρ' ∧
    (∀ (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (P : X.WittCoordinateLift R),
      φ S (X.map f P) = T'.map f (φ R P)) ∧
    T'.EtaleSolution (0 : T'.WittCoordinateLift k) o e ∧ (∀ b, ω.Λ b = ∅ ↔ T'.AnalyticGroupCoordinatesAtOne b) ∧ T'.structure_polynomial_condition o e fun a => ω.c (a.cast h.symm)

end AdditiveGroupFunctorLift
end Corollaries_1.LogCotangent_1
