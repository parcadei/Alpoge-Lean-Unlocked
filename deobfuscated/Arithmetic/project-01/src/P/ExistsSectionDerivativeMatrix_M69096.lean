module
public import P.Place_M72878
public import P.NumberFieldExtensionCondition_M22139

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness
open AlgebraicGeometry NumberField Module IsLocalRing w_arith.V.SchemeSetting_1 ProperIntegralVariety

def apply_derivation_list {S R ι : Type} [CommRing S] [CommRing R] [Algebra S R] (δ : ι → Derivation S R R) (L : List ι) (h : R) :
    R := L.foldr (fun i x => δ i x) h

def exists_section_derivative_matrix {S R : Type} [CommRing S] [CommRing R] [Algebra S R] {n : ℕ} (δ : Fin n → Derivation S R R) (u : Fin n → R) :
    R := (Matrix.of fun i j => δ j (u i)).det

def Dominates_1 {K : Type} [Field K] (O : ValuationSubring K) {A : Type} [CommRing A] [IsLocalRing A] (ρ : A →+* K) :
    Prop := (∀ a, ρ a ∈ O) ∧ ∀ a ∈ maximalIdeal A, O.valuation (ρ a) < 1

def rationals_and_tuple_mem_valuation_subring {K ι : Type} [Field K] (O : ValuationSubring K) (t : ι → K) : Prop :=
  (∀ q : ℚ, (q : K) ∈ O) ∧ ∀ j, t j ∈ O

def has_local_bound : Prop := ∀ (R Γ : Type) [CommRing R] [LinearOrderedCommGroupWithZero Γ] (v : Valuation R Γ) (r : ℕ)
  (δ : Fin r → Derivation ℤ R R) (z : Fin r → R) (h : R), (∀ a, v a ≤ 1) → (∀ i, v (z i) ≠ 0 ∧ v (z i) < 1) →
  IsUnit (exists_section_derivative_matrix δ z) → Associated h (∏ i, z i) → ∃ L : Fin r → List (Fin r), (∀ m, (L m).length < r) ∧
    v (exists_section_derivative_matrix δ fun m => apply_derivation_list δ (L m) h) ≠ 0 ∧
      ∏ m, v (apply_derivation_list δ (L m) h) ≤ v h * v (exists_section_derivative_matrix δ fun m => apply_derivation_list δ (L m) h)

def formally_smooth_derivation_extension : Prop := ∀ (A R : Type) [CommRing A] [CommRing R] [Algebra A R] [Algebra.FormallySmooth A R]
  (d : Derivation ℤ A A), ∃ δ : Derivation ℤ R R, ∀ a, δ (algebraMap A R a) = algebraMap A R (d a)

def adic_derivation_extension : Prop := ∀ (R : Type) [CommRing R] (I : Ideal R) (d : Derivation ℤ R R),
  ∃ δ : Derivation ℤ (AdicCompletion I R) (AdicCompletion I R), ∀ a, δ (algebraMap R _ a) = algebraMap R _ (d a)

def has_good_reduction : Prop := ∀ (A R K : Type) [CommRing A] [IsLocalRing A] [CommRing R] [IsLocalRing R] [Algebra A R]
  [Module.Flat A R] [IsLocalHom (algebraMap A R)] [Field K] (ρ : A →+* K) (O : ValuationSubring K), Dominates_1 O ρ →
    ∃ (L : Type) (_ : Field L) (O' : ValuationSubring L) (ι : K →+* L) (ρ' : R →+* L),
      ρ'.comp (algebraMap A R) = ι.comp ρ ∧ Dominates_1 O' ρ' ∧ O'.comap ι = O

def local_valuation_condition_25 : Prop := ∀ (R : Type) [CommRing R] [IsLocalRing R] (n r : ℕ) (δ : Fin n → Derivation ℤ R R)
  (p : Fin n → R) (z : Fin r → R), Ideal.span (Set.range p) = maximalIdeal R → IsUnit (exists_section_derivative_matrix δ p) →
    local_ring_coordinate_condition z → ∃ l : Fin r ↪ Fin n, IsUnit (exists_section_derivative_matrix (δ ∘ l) z)

def global_valuation_condition : Prop := ∀ (A K : Type) [CommRing A] [IsLocalRing A] [Field K] (ρ : A →+* K) (O : ValuationSubring K)
  (n : ℕ) (d : Fin n → Derivation ℤ A A) (y p : Fin n → A) (h : A), Dominates_1 O ρ →
  (∀ i l, d l (y i) = if i = l then 1 else 0) → Ideal.span (Set.range p) = maximalIdeal A → IsUnit (exists_section_derivative_matrix d p) →
  ρ h ≠ 0 → local_equation_condition h → ∃ u : Fin n → A,
    (∀ i, (∃ l, u i = y l) ∨ ∃ L : List (Fin n), L.length < n ∧ u i = apply_derivation_list d L h) ∧ ρ (exists_section_derivative_matrix d u) ≠ 0 ∧
      ∏ i, O.valuation (ρ (u i)) ≤ O.valuation (ρ h) * O.valuation (ρ (exists_section_derivative_matrix d u))

def local_degree_bound_1 : Prop := has_local_bound → formally_smooth_derivation_extension → adic_derivation_extension → has_good_reduction → local_valuation_condition_25 →
  global_valuation_condition

def exists_valuation_center_1 : Prop := ∀ (k : Type) [Field k] (V : ProperIntegralVariety k) (O : ValuationSubring V.K),
  (∀ c : k, algebraMap k V.K c ∈ O) → ∃ x : V.X, ∀ f, formal_series_relation x f → f ∈ O

def function_field_fraction_of_stalk : Prop := ∀ (k : Type) [Field k] (V : ProperIntegralVariety k) (U : V.X.affineOpens) (x : V.X) (f : V.K),
  x ∈ U.1 → formal_series_relation x f → ∃ a b : V.K, (∀ y ∈ U.1, formal_series_relation y a ∧ formal_series_relation y b) ∧ is_unit_at x b ∧ b * f = a

def affine_generators_exist : Prop := ∀ (k : Type) [Field k] (V : ProperIntegralVariety k) (U : V.X.affineOpens), (∃ x, x ∈ U.1) →
  ∃ (s : ℕ) (t : Fin s → V.K), HomogeneousVanishingPoint U t

def valuation_bound_5 : Prop := ∀ (k : Type) [Field k] (V : ProperIntegralVariety k) (U : V.X.affineOpens) (O : ValuationSubring V.K),
  (∃ x, x ∈ U.1) → (∀ f, (∀ x ∈ U.1, formal_series_relation x f) → f ∈ O) → ∃ x ∈ U.1, IsClosed ({x} : Set V.X) ∧
    ∃ O' ≤ O, Dominates_1 O' (algebraMap (V.X.presheaf.stalk x) V.K)

def number_field_valuation_condition_199 : Prop := ∀ (k : Type) [Field k] (V : ProperIntegralVariety k) (U : V.X.affineOpens) (s : ℕ) (t : Fin s → V.K)
  (x : V.X), HomogeneousVanishingPoint U t → x ∈ U.1 → ∃ I : Fin V.dim → Fin s,
    LinearIndependent V.K (fun l => KaehlerDifferential.D k V.K (t (I l))) ∧ ∀ f, formal_series_relation x f →
      ∃ c : Fin V.dim → V.K, (∀ l, formal_series_relation x (c l)) ∧
        KaehlerDifferential.D k V.K f = ∑ l, c l • KaehlerDifferential.D k V.K (t (I l))

def ramification_condition_6 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : ProperIntegralVariety k) (x : V.X),
  IsClosed ({x} : Set V.X) → ∃ p : Fin V.dim → V.X.presheaf.stalk x, Ideal.span (Set.range p) = maximalIdeal _ ∧
    ∀ f, formal_series_relation x f → ∃ c : Fin V.dim → V.K, (∀ l, formal_series_relation x (c l)) ∧
      KaehlerDifferential.D k V.K f = ∑ l, c l • KaehlerDifferential.D k V.K (algebraMap _ V.K (p l))

def number_field_valuation_approximation : Prop := ∀ (k : Type) [Field k] (V : ProperIntegralVariety k), Module.rank V.K Ω[V.K⁄k] = V.dim

def valuation_approximation_condition_4 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : ProperIntegralVariety k) (U : V.X.affineOpens) (s : ℕ)
  (t : Fin s → V.K) (K D : V.CartierDivisor) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) (κ h : V.K) (O : ValuationSubring V.K),
  (∃ x, x ∈ U.1) → HomogeneousVanishingPoint U t → K.is_admissible_volume_form ω → K.regular_on_affine U κ → D.vojta_conjecture_for_places →
  D.regular_on_affine U h → rationals_and_tuple_mem_valuation_subring O t → ∃ (I : Fin V.dim → Fin s) (d : Fin V.dim → Derivation k V.K V.K)
    (u : Fin V.dim → V.K), (∀ i l, d l (t (I i)) = if i = l then 1 else 0) ∧ (∃ c ∈ O, κ⁻¹ • ω = c • plucker_coordinates (t ∘ I)) ∧
      (∀ i, (∃ l, u i = t l) ∨ ∃ L : List (Fin V.dim), L.length < V.dim ∧ u i = apply_derivation_list d L h) ∧
        1 ≤ O.valuation (h * exists_section_derivative_matrix d u / ∏ i, u i)

def local_valuation_condition_3 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : ProperIntegralVariety k) (U : V.X.affineOpens) (s : ℕ)
  (t : Fin s → V.K) (K : V.CartierDivisor) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) (κ : V.K) (O : ValuationSubring V.K),
  (∃ x, x ∈ U.1) → HomogeneousVanishingPoint U t → K.is_admissible_volume_form ω → K.regular_on_affine U κ → rationals_and_tuple_mem_valuation_subring O t →
    ∃ I : Fin V.dim → Fin s, ∃ c ∈ O, κ⁻¹ • ω = c • plucker_coordinates (t ∘ I)

def is_locally_integral : Prop := global_valuation_condition → valuation_bound_5 → number_field_valuation_condition_199 → ramification_condition_6 → number_field_valuation_approximation →
  intermediate_field_arithmetic_condition → valuation_approximation_condition_4

def finite_place_condition_1 : Prop := valuation_bound_5 → number_field_valuation_condition_199 → intermediate_field_arithmetic_condition → local_valuation_condition_3

def finite_place_bound_1 : Prop := function_field_fraction_of_stalk → number_field_valuation_condition_199

end w_arith.MonotoneChainCompleteness
