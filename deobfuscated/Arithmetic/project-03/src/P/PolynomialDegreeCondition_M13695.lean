module
public import P.HomogeneousVanishingPoint_M60411

@[expose] public section

namespace w_arith.AbelianHeights_1.valuation_level_condition

open MvPolynomial

def polynomial_degree_condition_17 : Prop :=
  ∀ (B S R K C : Type) [CommRing B] [CommRing S] [CommRing R] [CommRing K] [Algebra B S]
    [Algebra B R] [Algebra B K] [Algebra R K] [Algebra S K] [IsScalarTower B R K]
    [IsScalarTower B S K] [Algebra.IsPushout B R S K] [Fintype C] [LinearOrder C] (g n n' : ℕ)
    (𝔞 : Ideal (MvPolynomial C R)) (x : C → Sˣ) (y : C → Kˣ) (o : C)
    (e : Module.Basis (Fin g) S Ω[S⁄B]), n < n' → x o = 1 →
    (∀ a, (y a : K) = algebraMap S K (x a)) →
    Algebra.adjoin B (Set.range (fun a => (x a : S)) ∪ Set.range fun a => (((x a)⁻¹ : Sˣ) : S))
      = ⊤ →
    (∀ c, Algebra.FormallySmooth B (coordinate_subalgebra B x c)) →
    (∀ c a b, e.repr (KaehlerDifferential.D B S ((x a * (x c)⁻¹ : Sˣ) : S)) b ∈ coordinate_subalgebra B x c) →
    (∀ c a, ∃ (m : ℕ) (u v : Fin m → S), (∀ i, u i ∈ coordinate_subalgebra B x c ∧ v i ∈ coordinate_subalgebra B x c) ∧
      e a = ∑ i, u i • KaehlerDifferential.D B S (v i)) →
    Function.Injective (algebraMap R K) → HomogeneousVanishingPoint 𝔞 y → quotient_homogeneous_piece_growth 𝔞 2 n →
      ∃ 𝒟 : ApproximateRootTranslations g n n' C B S R K, 𝒟.base = algebraMap B R ∧ 𝒟.red = algebraMap S K ∧
        𝒟.local_ideal_lift = coordinate_subalgebra B x ∧ 𝒟.exists_chart_for_parameter_fiber = coordinate_subalgebra R y ∧
        (∀ c, 𝒟.pole c = ((y c)⁻¹ : Kˣ)) ∧ 𝒟.origin = o ∧ 𝒟.coframe = e ∧
        ∀ a v, 𝒟.coordinate_derivations_1 a v = e.repr (KaehlerDifferential.D B S v) a

def polynomial_specialization_hypothesis : Prop :=
  polynomial_degree_condition_25 → coordinate_subalgebra_denominator_clearing → multivariate_relation_property → polynomial_coefficient_condition_53 →
    polynomial_degree_condition_17

def polynomial_degree_hypothesis_2 : Prop :=
  ∀ (R K R' K' C : Type) [CommRing R] [CommRing K] [CommRing R'] [CommRing K'] [Algebra R K]
    [Algebra R' K'] (g : ℕ) (D : Fin g → Derivation R K K) (D' : Derivation R' K' K')
    (φ : R →+* R') (ψ : K →+* K') (N : Fin g → R') (y : C → Kˣ),
    (∀ r, ψ (algebraMap R K r) = algebraMap R' K' (φ r)) →
    Algebra.adjoin R (Set.range (fun a => (y a : K)) ∪ Set.range fun a => (((y a)⁻¹ : Kˣ) : K))
      = ⊤ →
    (∀ c, D' (ψ (y c)) = ∑ a, N a • ψ (D a (y c))) → ∀ z, D' (ψ z) = ∑ a, N a • ψ (D a z)

def polynomial_evaluation_hypothesis_1 : Prop :=
  ∀ (g n n' r : ℕ) (ι B S R K J L : Type) [CommRing B] [CommRing S] [CommRing R] [IsReduced R]
    [CommRing K] [Algebra B S] [Algebra R K] (𝒟 : ApproximateRootTranslations g n n' ι B S R K) (μ : 𝒟.TranslationTestFamily J L),
    (∀ (A : Type) [Field A] (y : R →+* A), Module.rank A (Submodule.span A
      (Set.range fun z => μ.specialization_at_marked_point y (𝒟.translation_linear_map z))) ≤ r) →
    ∀ (z : Fin (r + 1) → 𝒟.exists_polynomial_of_independent_ratios n) (γ : Fin (r + 1) → L),
      (Matrix.of fun i j => μ.form (γ i) (𝒟.translation_linear_map (z j))).det = 0

end w_arith.AbelianHeights_1.valuation_level_condition
