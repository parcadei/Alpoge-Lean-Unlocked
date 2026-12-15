module
public import P.ExistsChartForParameterFiber_M04861

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open Module MvPolynomial TrivSqZeroExt
variable {k : Type} [Field k] {r : ℕ} {ι : Type}

structure PolynomialGroupFunctor (ρ : ι → MvPolynomial (Fin (r + 1)) k) : Type 1 where
  WittCoordinateLift : ∀ (R : Type) [CommRing R] [Algebra k R], Type
  [group : ∀ (R : Type) [CommRing R] [Algebra k R], AddCommGroup (WittCoordinateLift R)]
  map : ∀ {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S], (R →ₐ[k] S) → WittCoordinateLift R →+ WittCoordinateLift S
  map_id : ∀ {R : Type} [CommRing R] [Algebra k R] (P : WittCoordinateLift R), map (AlgHom.id k R) P = P
  map_map : ∀ {R S T : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] [CommRing T] [Algebra k T]
    (f : R →ₐ[k] S) (f' : S →ₐ[k] T) (P : WittCoordinateLift R), map f' (map f P) = map (f'.comp f) P
  AnalyticGroupCoordinatesAtOne : Fin (r + 1) → Prop
  EtaleSolution : ∀ {R : Type} [CommRing R] [Algebra k R], WittCoordinateLift R → Fin (r + 1) → (Fin (r + 1) → R) → Prop
  etale_solution_reindex_iff : ∀ {R : Type} [CommRing R] [Algebra k R] {P : WittCoordinateLift R} {j x}, EtaleSolution P j x → x j = 1 ∧ ∀ i, aeval x (ρ i) = 0
  smooth_coordinates_of_affine_open : ∀ {R : Type} [CommRing R] [Algebra k R] [Nontrivial R] {P : WittCoordinateLift R} {j x}, EtaleSolution P j x → AnalyticGroupCoordinatesAtOne j
  exists_etale_solution : ∀ {R : Type} [CommRing R] [Algebra k R] {j} {x : Fin (r + 1) → R}, AnalyticGroupCoordinatesAtOne j → x j = 1 →
    (∀ i, aeval x (ρ i) = 0) → ∃ P : WittCoordinateLift R, EtaleSolution P j x
  ext : ∀ {R : Type} [CommRing R] [Algebra k R] {P Q : WittCoordinateLift R} {j x}, EtaleSolution P j x → EtaleSolution Q j x → P = Q
  integral_scheme_condition_1 : ∀ {R : Type} [CommRing R] [Algebra k R] {P : WittCoordinateLift R} {i j x y}, EtaleSolution P j x → EtaleSolution P i y → x = x i • y
  smul : ∀ {R : Type} [CommRing R] [Algebra k R] {P : WittCoordinateLift R} {i j x} {u : R}, AnalyticGroupCoordinatesAtOne i → EtaleSolution P j x → u * x i = 1 →
    EtaleSolution P i (u • x)
  etale_solution_map_iff : ∀ {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) {P : WittCoordinateLift R} {j x},
    EtaleSolution P j x → EtaleSolution (map f P) j fun l => f (x l)
  cover : ∀ {L : Type} [Field L] [Algebra k L] (P : WittCoordinateLift L), ∃ j x, EtaleSolution P j x
  isOpen : ∀ {R : Type} [CommRing R] [Algebra k R] (P : WittCoordinateLift R) (j), ∃ I : Ideal R,
    ∀ (S : Type) [CommRing S] [Algebra k S] (f : R →ₐ[k] S), (∃ y, EtaleSolution (map f P) j y) ↔ I.map f = ⊤

attribute [instance] PolynomialGroupFunctor.group

namespace PolynomialGroupFunctor
variable {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : PolynomialGroupFunctor ρ)

def structure_polynomial_condition (o : Fin (r + 1)) (e : Fin (r + 1) → k)
    (c : Fin (r + 1) → Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra k R] (b : Fin (r + 1)) (x y : Fin (r + 1) → R) (P Q : T.WittCoordinateLift (DualNumber R)),
    T.EtaleSolution P b (fun l => inl (x l) + inr (y l)) → T.EtaleSolution Q b (fun l => inl (x l)) →
    T.EtaleSolution (P - Q) o fun a => inl (algebraMap k R (e a)) + inr (∑ l, aeval x (c a b l) * y l)

def etale_coordinate_condition_1 (o : Fin (r + 1)) (e : Fin (r + 1) → k) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra k R] (m m' : Fin (r + 1) → R) (P Q : T.WittCoordinateLift (DualNumber R)),
    T.EtaleSolution P o (fun a => inl (algebraMap k R (e a)) + inr (m a)) →
    T.EtaleSolution Q o (fun a => inl (algebraMap k R (e a)) + inr (m' a)) →
    T.EtaleSolution (P + Q) o fun a => inl (algebraMap k R (e a)) + inr (m a + m' a)

def BaseChangeCompatibility {L : Type} [Field L] [Algebra k L] (P : T.WittCoordinateLift L) (x : Fin (r + 1) → L) : Prop :=
  ∃ j, x j ≠ 0 ∧ T.EtaleSolution P j ((x j)⁻¹ • x)
end PolynomialGroupFunctor

def prime_ring_polynomial_factorization_condition : Prop :=
  ∀ (k : Type) [Field k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k) (T : PolynomialGroupFunctor ρ)
    (o : Fin (r + 1)) (e : Fin (r + 1) → k), T.EtaleSolution (0 : T.WittCoordinateLift k) o e → T.etale_coordinate_condition_1 o e ∧
    ∃ (M : ℕ) (c : Fin (r + 1) → Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k),
      (∀ a b l, (c a b l).IsHomogeneous M) ∧ (∀ a b, ∑ l, c a b l * X l = 0) ∧ T.structure_polynomial_condition o e c

def has_elimination_polynomial : Prop :=
  ∀ (k : Type) [Field k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k) (T : PolynomialGroupFunctor ρ)
    (o : Fin (r + 1)) (e : Fin (r + 1) → k) (c), T.EtaleSolution (0 : T.WittCoordinateLift k) o e → T.etale_coordinate_condition_1 o e → T.structure_polynomial_condition o e c →
    ∀ (L : Type) [Field L] [Algebra k L] (b : Fin (r + 1)) (x : Fin (r + 1) → L), T.AnalyticGroupCoordinatesAtOne b → x b = 1 →
      (∀ i, aeval x (ρ i) = 0) → ∀ a (D D' : Derivation k L L),
      D (∑ l, aeval x (c a b l) * D' (x l)) - D' (∑ l, aeval x (c a b l) * D (x l)) =
        ∑ l, aeval x (c a b l) * (⁅D, D'⁆ : Derivation k L L) (x l)

def polynomial_identity_condition_6 : Prop :=
  ∀ (k : Type) [Field k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k) (T : PolynomialGroupFunctor ρ),
    ∃ (n : ℕ) (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k),
      ∀ (L : Type) [Field L] [Algebra k L] (P Q : T.WittCoordinateLift L) x y, T.BaseChangeCompatibility P x → T.BaseChangeCompatibility Q y →
        (∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0) ∧
        ∀ j l, aeval (Sum.elim x y) (law j l) ≠ 0 → T.BaseChangeCompatibility (P - Q) fun l => aeval (Sum.elim x y) (law j l)

def JacobianSystem : Prop :=
  ∀ (k : Type) [Field k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous_1 ρ →
    ∀ T : PolynomialGroupFunctor ρ, (∀ j, T.AnalyticGroupCoordinatesAtOne j) → ∃ (ω : HomogeneousCoefficientSystem ρ) (G : ω.CompleteProjectiveAdditionLaws), ω.IntegralSubsetMonomials ∧ ω.Closed_1 ∧
      (∀ b, ω.Λ b = ∅) ∧ ∀ (L : Type) [Field L] [Algebra k L],
        ∃ e : T.WittCoordinateLift L ≃+ G.FieldValuedPoint L, ∀ P x, (e P).BaseChangeCompatibility x ↔ T.BaseChangeCompatibility P x

def polynomial_derivation_rank_condition : Prop := prime_ring_polynomial_factorization_condition → has_elimination_polynomial → polynomial_identity_condition_6 → JacobianSystem

end Corollaries_1.LogCotangent_1
