import Mathlib

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.extended_lie_algebra
open MvPolynomial IsLocalRing

abbrev Alg_100 := algebraicClosure ℚ ℂ
section
variable (p : ℕ) {n : ℕ} {R R' : Type} [CommRing R] [CommRing R']
def BoundedThetaHom (t : Fin n → R) : Prop := (eval₂Hom (Int.castRingHom R) t).Etale
def GradedFractionGenerators (t : Fin n → R) : Prop := BoundedThetaHom t ∧ IsDomain R ∧ IsDomain (R ⧸ Ideal.span {(p : R)})
abbrev FilteredCoefficientConditions (A : Type) [CommRing A] : Prop := IsAdicComplete (Ideal.span {(p : A)}) A
def val_166 (ι : R →+* R') : Prop := IsRegular (p : R') ∧ FilteredCoefficientConditions p R' ∧ (∀ r, ∃ r₀, (p : R') ∣ r - ι r₀) ∧ ∀ r₀, (p : R') ∣ ι r₀ → (p : R) ∣ r₀
def IsTraceDualFrame (d : Fin n → Derivation ℤ R R) (t : Fin n → R) : Prop := ∀ i j, d i (t j) = if i = j then 1 else 0
def ArithmeticCompatibility (φ : R →+* R') (δ : R →+ R') : Prop := ∀ a b, δ (a * b) = φ a * δ b + δ a * φ b
def DirectSumDecomposition (V : ValuationSubring ℂ) (σ : ℂ ≃+* ℂ) : Prop := ∀ x, IsAlgebraic ℚ x → (σ x ∈ V ↔ x ∈ V)
def GeneratedFunctionAlgebra (V : ValuationSubring ℂ) (σ : ℂ ≃+* ℂ) : Prop := ∀ x ∈ V, IsAlgebraic ℚ x → V.valuation (σ x - x) < 1
def algebraic_relation_of_cofinite_specializations (F : Type) [Field F] [Algebra Alg_100 F] (O : Subring ℂ) : Subring F := (O.comap (algebraMap Alg_100 ℂ)).map (algebraMap Alg_100 F)
end
def affine_embedding_principle (Q : ∀ {n : ℕ} {R : Type} [CommRing R], (Fin n → R) → Prop) : Prop := ∀ n (R : Type) [CommRing R] (t : Fin n → R), BoundedThetaHom t → Q t
def uniform_analytic_principle (Q : ∀ (_ : ℕ) (_ : ValuationSubring ℂ) {n : ℕ} {R : Type} [CommRing R], (Fin n → R) → Prop) : Prop :=
  ∀ (p : ℕ) (V : ValuationSubring ℂ) n (R : Type) [CommRing R] (t : Fin n → R), p.Prime → V.valuation p < 1 → FilteredCoefficientConditions p V → GradedFractionGenerators p t → Q p V t

def coordinate_ratio_analyticity_and_matrix_ode : Prop := affine_embedding_principle fun {_ R} _ t => (∃ d, IsTraceDualFrame d t) ∧ ∀ d, IsTraceDualFrame d t → (∀ i j a, d i (d j a) = d j (d i a)) ∧
  ∀ (A : Type) [CommRing A] (φ : R →+* A) δ, ArithmeticCompatibility φ δ → ∀ a, δ a = ∑ j, δ (t j) * φ (d j a)
def specialization_differential_valuation : Prop := affine_embedding_principle fun {n R} _ t => IsNoetherianRing R ∧ Algebra.FiniteType ℤ R ∧ (∀ q : ℕ, 0 < q → IsRegular (q : R)) ∧
  (∀ (A : Type) [CommRing A] (φ : R →+* A), (BoundedThetaHom (φ ∘ t) ↔ φ.Etale) ∧ ∀ q : ℕ, φ.Etale → GradedFractionGenerators q t → GradedFractionGenerators q (φ ∘ t) →
    ∀ r, (q : A) ∣ φ r → (q : R) ∣ r) ∧ (IsDomain R → IsIntegrallyClosed R ∧
  ∀ d (t' : Fin n → R), IsTraceDualFrame d t → IsUnit (Matrix.of fun i j => d i (t' j)) → BoundedThetaHom t')
def general_type_finite_sup_condition : Prop := affine_embedding_principle fun {_ R} _ t => ∀ p : ℕ, p = 0 ∨ p.Prime → ∃ E : Finset R, (∀ h ∈ E, (p : R) ∣ h * h - h ∧
  GradedFractionGenerators p (algebraMap R (Localization.Away h) ∘ t)) ∧ ∀ (k : Type) [CommRing k] [IsDomain k] (x : R →+* k), x p = 0 → ∃ h ∈ E, x h = 1
def witt_lift_analytic_polynomial_condition : Prop := affine_embedding_principle fun {_ R} _ t => ∀ (p : ℕ) (S R' A : Type) [CommRing S] [CommRing R'] [CommRing A] (ψ : S →+* R) (ψ' : S →+* R')
  (I : Ideal A) (ξ : R →+* A) (coordinate_values : R' →+* A), p.Prime → ψ'.Etale → I.IsPrime → (p : A) ∈ I → (∀ a ∈ I, IsUnit (1 + a)) →
    ξ.comp ψ = coordinate_values.comp ψ' → ∃ (Q : Type) (_ : CommRing Q) (η : R →+* Q) (η' : R' →+* Q) (ζ : Q →+* A), GradedFractionGenerators p (η ∘ t) ∧
      η.comp ψ = η'.comp ψ' ∧ ζ.comp η = ξ ∧ ζ.comp η' = coordinate_values ∧ ∀ q, ∃ a ∈ η.range ⊔ η'.range, (p : Q) ∣ q - a
def modular_matrix_condition_9 : Prop := ∀ (p n : ℕ) (R : Type) [CommRing R] (t : Fin n → R), p.Prime → GradedFractionGenerators p t → (∃ (R' : Type) (_ : CommRing R') (ι : R →+* R'),
  val_166 p ι) ∧ ∀ (R' : Type) [CommRing R'] (ι : R →+* R'), val_166 p ι → Function.Injective ι ∧ IsDomain R' ∧
    Function.Bijective (Ideal.quotientMap (Ideal.span {(p : R')}) ι (I := Ideal.span {(p : R)}) (by simp [Ideal.span_le])) ∧
    (∃ f : MvPolynomial (Fin n) (ZMod p) →+* R' ⧸ Ideal.span {(p : R')}, f.Etale ∧ ∀ i, f (X i) = Ideal.Quotient.mk _ (ι (t i))) ∧
    (∀ (A : Type) [CommRing A] (f : R →+* A), FilteredCoefficientConditions p A → ∃! f' : R' →+* A, f'.comp ι = f) ∧
    (∀ d : Derivation ℤ R R, ∃ d' : Derivation ℤ R' R', ∀ a, d' (ι a) = ι (d a)) ∧
    ∀ (A : Type) [CommRing A] (δ : R' →+ A), IsHausdorff (Ideal.span {(p : A)}) A → (∀ a, δ (ι a) = 0) → δ = 0
def cocharacter_analytic_continuation : Prop := ∀ (F : Type) [Field F] (P S S' : Subring F) (h : P ≤ S) (h' : P ≤ S'), IsNoetherianRing P → IsIntegrallyClosed P →
  (Subring.inclusion h).Etale → (Subring.inclusion h').Etale → (Subring.inclusion (le_sup_left : S ≤ S ⊔ S')).Etale ∧
  ∀ (R k : Type) [CommRing R] [IsDomain R] [Field k] (μ : S →+* R) (μ' : S' →+* R) (x : R →+* k) (ε : ↥(S ⊔ S') →+* k),
    Function.Injective μ → μ.comp (Subring.inclusion h) = μ'.comp (Subring.inclusion h') →
    x.comp μ = ε.comp (Subring.inclusion le_sup_left) → x.comp μ' = ε.comp (Subring.inclusion le_sup_right) →
    ∃ ν : ↥(S ⊔ S') →+* R, ν.comp (Subring.inclusion le_sup_left) = μ ∧ ν.comp (Subring.inclusion le_sup_right) = μ'
def differential_valuation_condition_2 : Prop := ∀ (S R : Type) [CommRing S] [CommRing R] (φ : S →+* R), φ.Etale → (∀ (V : ValuationSubring ℂ) (ε : S →+* V)
  (x : R →+* ResidueField V), x.comp φ = (residue V).comp ε → ∃! x' : R →+* V, x'.comp φ = ε ∧ (residue V).comp x' = x) ∧
  ∀ (k : Type) [Field k] (ε : S →+* PowerSeries k) (x : R →+* k), x.comp φ = PowerSeries.constantCoeff.comp ε →
    ∃ x' : R →+* PowerSeries k, x'.comp φ = ε
def matrix_growth_condition_1 : Prop := ∀ (S ι : Type) [CommRing S] (R : ι → Type) [∀ i, CommRing (R i)] (φ : ∀ i, S →+* R i), (∀ i, (φ i).Etale) →
  (∀ i (r : R i) (q : Ideal (R i)), q.IsPrime → r ∉ q → ∃ b, φ i b ∉ q ∧ ∀ (k : Type) [Field k] [IsAlgClosed k] (x : S →+* k), x b ≠ 0 →
    ∃ y : R i →+* k, y.comp (φ i) = x ∧ y r ≠ 0) ∧ ∀ I : Ideal S,
  (∀ 𝔪 : Ideal S, 𝔪.IsMaximal → I ≤ 𝔪 → ∃ i, ∃ q : Ideal (R i), q.IsPrime ∧ q.comap (φ i) = 𝔪) → ∃ E : Finset ι,
    ∀ (k : Type) [Field k] [IsAlgClosed k] (x : S →+* k), (∀ a ∈ I, x a = 0) → ∃ i ∈ E, ∃ y : R i →+* k, y.comp (φ i) = x
def theta_division_tower_for_conjugate_orders : Prop := uniform_analytic_principle fun p V {_ R} _ t => ∀ x : R →+* V, (∀ (Q : Type) [CommRing Q] (η : R →+* Q) r, GradedFractionGenerators p (η ∘ t) → ¬ (p : Q) ∣ r →
    ∃ x' : Q →+* V, IsUnit (x' r) ∧ (∀ a, IsAlgebraic ℚ (x' a : ℂ)) ∧ ∀ a, IsAlgebraic ℤ a → x' (η a) = x a) ∧
  ∀ (R' : Type) [CommRing R'] (ι : R →+* R') (y y' : R' →+* V), val_166 p ι → ∃ σ, DirectSumDecomposition V σ ∧ ∀ a, IsAlgebraic ℤ a → (y' a : ℂ) = σ (y a)
def derivation_constants_and_algebraic_agreement : Prop := uniform_analytic_principle fun p V {_ R} _ t => ∀ (R' A : Type) [CommRing R'] [CommRing A] (ι : R →+* R') d (W : Subring V) (j : W →+* A),
  val_166 p ι → IsTraceDualFrame d (ι ∘ t) → FilteredCoefficientConditions p A → IsDomain (A ⧸ Ideal.span {(p : A)}) → (∀ (x : R' →+* V) r, (∀ i, d i r = 0) → x r ∈ W) →
  (∀ ζ : R' →+* A, ∃ x : R' →+* V, ∀ r, (∀ i, d i r = 0) → ∃ w : W, w.1 = x r ∧ ζ r = j w) ∧ ∀ x x' : R' →+* V,
    (∀ r, IsAlgebraic ℤ r → ∀ w w' : W, w.1 = x r → w'.1 = x' r → j w = j w') → ∀ r, IsAlgebraic ℤ r → x r = x' r
def valuation_differential_condition_2 : Prop := ∀ (S R : Type) [CommRing S] [CommRing R] (φ : S →+* R) (ε : ℂ → S →+* ℂ) (x : R →+* ℂ), φ.Etale → x.comp φ = ε 0 →
  (∀ᶠ z in nhds (0 : ℂ), ∀ a, DifferentiableAt ℂ (ε · a) z) → ∃ ξ : ℂ → R →+* ℂ, ξ 0 = x ∧
    ∀ᶠ z in nhds (0 : ℂ), (ξ z).comp φ = ε z ∧ ∀ a, DifferentiableAt ℂ (ξ · a) z
def finite_etale_localization_model_exists : Prop := ∀ (p : ℕ) (R Q : Type) [CommRing R] [IsDomain R] [CommRing Q] (μ : Localization.Away (p : R) →+* Q), IsRegular (p : R) →
  IsDomain (R ⧸ Ideal.span {(p : R)}) → IsNoetherianRing (R ⧸ Ideal.span {(p : R)}) → μ.Etale → μ.Finite →
  ∃ (B : Subring Q) (ι : R →+* B), B.subtype.comp ι = μ.comp (algebraMap _ _) ∧ ι.Finite ∧ (Localization.awayMap ι p).Etale ∧
    IsIntegrallyClosedIn B (Localization.Away (p : B)) ∧ IsLocalization.Away (p : B) Q
def polynomial_method_hypothesis : Prop := ∀ (p : ℕ) (V : ValuationSubring ℂ), p.Prime → V.valuation p < 1 →
  (∀ a ∈ V, IsAlgebraic ℚ a → (∀ σ, DirectSumDecomposition V σ → σ a = a) → ∃ z : ℤ, (a - z) / p ∈ V) ∧ (∀ σ, GeneratedFunctionAlgebra V σ → DirectSumDecomposition V σ ∧ GeneratedFunctionAlgebra V σ.symm) ∧
  ∀ E : Finset ℂ, (∀ a ∈ E, IsAlgebraic ℚ a) → ((∀ a ∈ E, a ∈ V ∧ ∀ σ, GeneratedFunctionAlgebra V σ → σ a = a) → ∃ W : Subring ℂ, (Int.castRingHom W).Etale ∧
    W ≤ V.toSubring ⊓ (Subfield.closure E).toSubring ∧ ∀ a ∈ E, a ∈ W) ∧ ∃ q : ℕ, q.Coprime p ∧ ∀ σ, DirectSumDecomposition V σ →
      (∀ ω, ω ^ q = 1 → σ ω = ω) → ∃ τ, GeneratedFunctionAlgebra V τ ∧ ∀ a ∈ E, τ a = σ a
def scalar_extension_hypothesis : Prop := ∀ (p : ℕ) (V : ValuationSubring ℂ) (F : Type) [Field F] [Algebra Alg_100 F] (P B : Subring F) (h : P ⊔ algebraic_relation_of_cofinite_specializations F V.toSubring ≤ B)
  n (t : Fin n → P) (G : Subgroup ((ℂ ≃+* ℂ) × (B ≃+* B))) (E : Finset B), p.Prime → V.valuation p < 1 → BoundedThetaHom t →
  (Subring.inclusion h).Etale → (Subring.inclusion h).Finite → (∀ σ, GeneratedFunctionAlgebra V σ → ∃ Ψ, (σ, Ψ) ∈ G) →
  (∀ g ∈ G, DirectSumDecomposition V g.1 ∧ ∀ b : B, (b.1 ∈ P ∨ b ∈ E → g.2 b = b) ∧ (GeneratedFunctionAlgebra V g.1 → g.2 b - b ∈ (Ideal.span {(p : B)}).radical) ∧
    ∀ c c' : Alg_100, c'.1 = g.1 c → b.1 = algebraMap Alg_100 F c → (g.2 b).1 = algebraMap Alg_100 F c') →
  (∀ b, ∃ A : Finset Alg_100, ∀ g ∈ G, (∀ c ∈ A, g.1 c = c) → g.2 b = b) →
  ∃ (S : Subring F) (l : P ≤ S), (Subring.inclusion l).Etale ∧ S ⊔ algebraic_relation_of_cofinite_specializations F V.toSubring = B ∧
    ∀ b : B, (b ∈ E → b.1 ∈ S) ∧ (b.1 ∈ S → ∀ g ∈ G, g.2 b = b)
def valuation_derivative_bound_1 : Prop := ∀ (S R R' : Type) [CommRing S] [CommRing R] [CommRing R'] (ψ : S →+* R) (ψ' : S →+* R'), ∃ (Q : Type) (_ : CommRing Q)
  (η : R →+* Q) (η' : R' →+* Q), η.comp ψ = η'.comp ψ' ∧ η.range ⊔ η'.range = ⊤ ∧ (ψ'.Etale → η.Etale) ∧ (ψ'.Finite → η.Finite) ∧
    (∀ (A : Type) [CommRing A] (ξ : R →+* A) (coordinate_values : R' →+* A), ξ.comp ψ = coordinate_values.comp ψ' → ∃ ζ : Q →+* A, ζ.comp η = ξ ∧ ζ.comp η' = coordinate_values) ∧
    ∀ δ δ', ArithmeticCompatibility η δ → ArithmeticCompatibility η' δ' → (∀ a, δ (ψ a) = δ' (ψ' a)) → ∃ d : Derivation ℤ Q Q, (∀ a, d (η a) = δ a) ∧ ∀ a, d (η' a) = δ' a
def etale_and_finite_of_bounded_monic_relations : Prop := ∀ (F ι : Type) [Field F] [CharZero F] [Finite ι] (P : Subring F) (Q : Type) [CommRing Q] (μ : P →+* Q) (pr : ι → Q →+* F) n
  (t : Fin n → P) (d : Fin n → Derivation ℤ F F) (N : ℕ) (k : Subfield F) (l : k.toSubring ≤ P), (eval₂Hom (Subring.inclusion l) t).Etale →
  (∀ i j, d i (t j) = if i = j then 1 else 0) → (∀ i, ∀ a ∈ k, d i a = 0) → (∀ b, (pr b).comp μ = P.subtype) →
  (∀ q, (∀ b, pr b q = 0) → q = 0) → (∀ i q, ∃ q', ∀ b, pr b q' = d i (pr b q)) →
  (∀ q, ∃ f : Polynomial P, f.Monic ∧ f.natDegree ≤ N ∧ f.eval₂ μ q = 0) → μ.Etale ∧ μ.Finite

end finite_scale_index.extended_lie_algebra
