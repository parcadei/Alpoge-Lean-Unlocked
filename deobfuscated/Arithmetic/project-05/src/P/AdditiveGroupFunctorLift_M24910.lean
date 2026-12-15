module
public import P.BaseChangeCompatibility_M89142

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

structure AdditiveGroupFunctorLift (T : PolynomialGroupFunctor ρ) (t : ℕ) : Type 1 where
  WittCoordinateLift : ∀ (R : Type) [CommRing R] [Algebra k R], Type
  [group : ∀ (R : Type) [CommRing R] [Algebra k R], AddCommGroup (WittCoordinateLift R)]
  map : ∀ {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S], (R →ₐ[k] S) → WittCoordinateLift R →+ WittCoordinateLift S
  map_id : ∀ {R : Type} [CommRing R] [Algebra k R] (P : WittCoordinateLift R), map (AlgHom.id k R) P = P
  map_map : ∀ {R S U : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] [CommRing U] [Algebra k U]
    (f : R →ₐ[k] S) (f' : S →ₐ[k] U) (P : WittCoordinateLift R), map f' (map f P) = map (f'.comp f) P
  proj : ∀ {R : Type} [CommRing R] [Algebra k R], WittCoordinateLift R →+ T.WittCoordinateLift R
  proj_map : ∀ {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (P : WittCoordinateLift R),
    proj (map f P) = T.map f (proj P)
  witt_transform_of_linear_independent : ∀ {R : Type} [CommRing R] [Algebra k R], Additive (Fin t → Rˣ) →+ WittCoordinateLift R
  map_units_compatibility : ∀ {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (u : Fin t → Rˣ),
    map f (witt_transform_of_linear_independent (.ofMul u)) = witt_transform_of_linear_independent (.ofMul fun j => Units.map (f : R →* S) (u j))
  algebra_map_injective : ∀ {R : Type} [CommRing R] [Algebra k R], Function.Injective (witt_transform_of_linear_independent (R := R))
  exact : ∀ {R : Type} [CommRing R] [Algebra k R] (P : WittCoordinateLift R), proj P = 0 ↔ ∃ u, witt_transform_of_linear_independent u = P
  lift : ∀ {R : Type} [CommRing R] [Algebra k R] (P : T.WittCoordinateLift R), ∃ s : Set R, Ideal.span s = ⊤ ∧ ∀ f ∈ s,
    ∃ Q : WittCoordinateLift (Localization.Away f), proj Q = T.map (IsScalarTower.toAlgHom k R (Localization.Away f)) P

attribute [instance] AdditiveGroupFunctorLift.group

def exists_complete_projective_addition_laws : Prop :=
  ∀ (k : Type) [Field k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous_1 ρ →
    ∀ (T : PolynomialGroupFunctor ρ) (o : Fin (r + 1)) (e : Fin (r + 1) → k), T.EtaleSolution (0 : T.WittCoordinateLift k) o e →
    ∀ (ω : HomogeneousCoefficientSystem ρ) (h : ω.g = r + 1), (∀ b, ω.Λ b = ∅ ↔ T.AnalyticGroupCoordinatesAtOne b) →
      T.structure_polynomial_condition o e (fun a => ω.c (a.cast h.symm)) →
      ∃ G : ω.CompleteProjectiveAdditionLaws, ω.IntegralSubsetMonomials ∧ ω.Closed_1 ∧ ∀ (L : Type) [Field L] [Algebra k L],
        ∃ e : T.WittCoordinateLift L ≃+ G.FieldValuedPoint L, ∀ P x, (e P).BaseChangeCompatibility x ↔ T.BaseChangeCompatibility P x

def multivariate_condition_of_elimination : Prop := prime_ring_polynomial_factorization_condition → has_elimination_polynomial → polynomial_identity_condition_6 → exists_complete_projective_addition_laws

def additive_lift_polynomial_presentation : Prop :=
  ∀ (k : Type) [Field k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous_1 ρ →
    ∀ T : PolynomialGroupFunctor ρ, (∀ j, T.AnalyticGroupCoordinatesAtOne j) → ∀ (t : ℕ) (X : AdditiveGroupFunctorLift T t),
    ∃ (r' n : ℕ) (ρ' : Fin n → MvPolynomial (Fin (r' + 1)) k) (T' : PolynomialGroupFunctor ρ')
      (φ : ∀ (R : Type) [CommRing R] [Algebra k R], X.WittCoordinateLift R ≃+ T'.WittCoordinateLift R) (o : Fin (r' + 1)) (e : Fin (r' + 1) → k)
      (ω : HomogeneousCoefficientSystem ρ') (h : ω.g = r' + 1), Homogeneous_1 ρ' ∧
      (∀ (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (P : X.WittCoordinateLift R),
        φ S (X.map f P) = T'.map f (φ R P)) ∧
      T'.EtaleSolution (0 : T'.WittCoordinateLift k) o e ∧ (∀ b, ω.Λ b = ∅ ↔ T'.AnalyticGroupCoordinatesAtOne b) ∧ T'.structure_polynomial_condition o e fun a => ω.c (a.cast h.symm)

def polynomial_bound_reduction : Prop := prime_ring_polynomial_factorization_condition → additive_lift_polynomial_presentation

end Corollaries_1.LogCotangent_1
