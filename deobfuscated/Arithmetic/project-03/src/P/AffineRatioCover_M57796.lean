import P.Isomorphic_M48523

namespace NumberFieldEmbeddings_1

open Eff_100 AlgebraicGeometry CategoryTheory NumberField Height

structure AffineRatioCover {K : Type} [Field K] (X : Over (Spec (.of K))) (ι : Type) where
  domain : ι → X.left.Opens
  ratio : ∀ j, ι → Γ(X.left, domain j)
  affine : ∀ j, IsAffineOpen (domain j)
  cover : ⨆ j, domain j = ⊤
  tangent_minor_self_eq_one : ∀ j, ratio j j = 1
  inf_eq : ∀ i j, domain j ⊓ domain i = X.left.basicOpen (ratio j i)
  ratio_mul : ∀ (R : Type) [CommRing R] (P : Spec (.of R) ⟶ X.left) i j k, ⊤ ≤ P ⁻¹ᵁ domain i →
    ⊤ ≤ P ⁻¹ᵁ domain j → ev P (domain j) (ratio j k) = ev P (domain j) (ratio j i) * ev P (domain i) (ratio i k)
  generate : ∀ j (s : Γ(X.left, domain j)), ∃ p : MvPolynomial ι K, ∀ (R : Type) [CommRing R]
    (e : K →+* R) (P : spec e ⟶ X), ⊤ ≤ P.left ⁻¹ᵁ domain j →
      ev P.left (domain j) s = p.eval₂ e fun i => ev P.left (domain j) (ratio j i)

def AffineRatioCover.represents_in_ratio_cover {K : Type} [Field K] {X : Over (Spec (.of K))} {ι : Type} (c : AffineRatioCover X ι) {R : Type}
    [CommRing R] (P : Spec (.of R) ⟶ X.left) (x : ι → R) : Prop :=
  ∃ j, ⊤ ≤ P ⁻¹ᵁ c.domain j ∧ IsUnit (x j) ∧ ∀ i, x i = x j * ev P (c.domain j) (c.ratio j i)

def bounded_integer_relations (H : ℕ) (R : List (List ℤ)) {K : Type} [Field K] [NumberField K] (x : K) : Prop :=
  logHeight₁ x ≤ H ∧ ∃ l ∈ R, (∃ a ∈ l, a ≠ 0) ∧ l.foldr (fun (a : ℤ) s => a + x * s) 0 = 0

def abelian_variety_height_condition_2 (H : ℕ) {K : Equ_100} (p : K → Prop) (A : Abe_100 K) : Prop :=
  ∃ m ≤ H, ∃ d ≤ H, ∃ (c : AffineRatioCover A.X (Fin m)) (o : Fin m → K) (S : Set ((Fin d → Fin m) → K)),
    c.represents_in_ratio_cover (0 : TranslatedThresholdFamily A).derivation_compatibility_of_realizations (fun i => o i) ∧ (∀ i, p (o i)) ∧ (∀ Q ∈ S, ∀ μ, p (Q μ)) ∧
      ∀ y : Fin m → Alg_100, (∃ P : TranslatedThresholdFamily A, c.represents_in_ratio_cover P.derivation_compatibility_of_realizations y) ↔
        y ≠ 0 ∧ ∀ Q ∈ S, ∑ μ, (Q μ : Alg_100) * ∏ j, y (μ j) = 0

def arithmetic_scheme_bound (β : ℕ → ℕ) : Prop := ∃ (H : ℕ → ℕ) (R : ℕ → List (List ℤ)), Computable H ∧ Computable R ∧
  ∀ (n : ℕ) (K : Equ_100) [NumberField K] (A : Abe_100 K), Module.finrank ℚ K ≤ β n → dim A ≤ β n →
    Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n → (∀ (w : Pad_200 K) (E : TaggedMatrixPreservation w), n < E.p → iterated_derivative_bound A w) →
      abelian_variety_height_condition_2 (H n) (bounded_integer_relations (H n) (R n)) A

def number_field_scheme_condition_3 : Prop := ∀ (K : Equ_100) (A B : Abe_100 K) (ι : Type) (c : AffineRatioCover A.X ι) (c' : AffineRatioCover B.X ι) (o : ι → Alg_100),
  (∀ y : ι → Alg_100, (∃ P : TranslatedThresholdFamily A, c.represents_in_ratio_cover P.derivation_compatibility_of_realizations y) ↔ ∃ Q : TranslatedThresholdFamily B, c'.represents_in_ratio_cover Q.derivation_compatibility_of_realizations y) →
    c.represents_in_ratio_cover (0 : TranslatedThresholdFamily A).derivation_compatibility_of_realizations o → c'.represents_in_ratio_cover (0 : TranslatedThresholdFamily B).derivation_compatibility_of_realizations o → Isomorphic_1 A B

def arithmetic_geometric_condition : Prop :=
  (NumberFieldPolynomials_2.ValuationIntegralityCriterion → ∀ b, arithmetic_scheme_bound fun _ => b) ∧ (NumberFieldPolynomials_2.number_field_polynomial_condition_19 → arithmetic_scheme_bound id) ∧ number_field_scheme_condition_3

end NumberFieldEmbeddings_1
