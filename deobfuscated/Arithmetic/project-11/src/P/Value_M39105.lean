import P.Place_M10993
import P.PolynomialSizeParameters_M97649

noncomputable section
namespace ExplicitBounds_1.NumberFieldPlaces_1
open w_arith w_arith.PlaneModel_1
open NumberField Polynomial IntermediateField Module WithZero w_arith.D

structure FixedPairDecomposition (Ω : Type) [Field Ω] [Algebra Alg_100 Ω] where
  t : Ω
  transcendental : Transcendental Alg_100 t
  finite : FiniteDimensional Alg_100⟮t⟯ Ω
  d : Derivation Alg_100 Ω Ω
  degree_eq_one : d t = 1

namespace FixedPairDecomposition
variable {Ω : Type} [Field Ω] [Algebra Alg_100 Ω] (C : FixedPairDecomposition Ω)

def residue_degree_eq_finrank_of_surjective : ℕ := finrank Alg_100⟮C.t⟯ Ω
def Over (v : Place_1 Ω) (b : Alg_100) (e : ℕ) : Prop :=
  0 < e ∧ v.1 (C.t - algebraMap Alg_100 Ω b) = exp (-e : ℤ)
def place_t_eq_exp_one_of_one_lt : Prop := ∀ v : Place_1 Ω, 1 < v.1 C.t → v.1 C.t = exp (1 : ℤ)
def admissible_index_map (s : Ω) : Prop := IsIntegral (Algebra.adjoin Alg_100 {C.t}) s ∧ Alg_100⟮C.t, s⟯ = ⊤ ∧
  ∀ v b e, C.Over v b e → 2 ≤ e → v.1 (C.d s) = exp (e - 1 : ℤ)
def map_coefficients_of_algebra_compatibility (ρ : Ω) (N M : ℕ) (w : Ω) : Ω :=
  ((List.range N).flatMap fun e => (List.range M).map fun i => (e + 1, M - i)).foldl
    (fun u (p : ℕ × ℕ) => p.1 * ρ * C.d u + p.2 * C.d ρ * u) w
end FixedPairDecomposition

section Model
variable {K : Type} [Field K] [NumberField K]

def Sized_1 (P : (𝓞 K)[X][X]) (n : ℕ) (Λ : ℝ) : Prop :=
  P.natDegree ≤ n ∧ ∀ i, (P.coeff i).natDegree ≤ n ∧
  ∀ j, Real.log (max 1 (house (((P.coeff i).coeff j : 𝓞 K) : K))) ≤ Λ

def value_1 {L : Type} [Field L] (φ : K →+* L) (t y : L) (P : (𝓞 K)[X][X]) : L :=
  P.eval₂ (eval₂RingHom (φ.comp (algebraMap (𝓞 K) K)) t) y

variable (K) in
structure ProjectiveImageCriterion (δ : ℕ) (Λ : ℝ) where
  g : (𝓞 K)[X][X]
  B : (𝓞 K)[X][X]
  Δ : (𝓞 K)[X]
  R : (𝓞 K)[X]
  monic : g.Monic
  degree : g.natDegree ≤ δ
  weight : ∀ i, (g.coeff i).natDegree ≤ δ * (g.natDegree - i)
  exists_integer_of_power_basis_exists_root : g ∣ B * derivative g - C Δ
  ne_zero : Δ ≠ 0
  separable : (R.map (algebraMap (𝓞 K) K)).Separable
  zeros : ∃ n, Δ.map (algebraMap (𝓞 K) K) ∣ R.map (algebraMap (𝓞 K) K) ^ n
  sized : Sized_1 g (2 * δ ^ 3) Λ ∧ Sized_1 B (2 * δ ^ 3) Λ ∧ Sized_1 (C Δ) (2 * δ ^ 3) Λ ∧
      Sized_1 (C R) (2 * δ ^ 3) Λ

def ProjectiveImageCriterion.DifferentialCoordinateSystem {δ : ℕ} {Λ : ℝ} (M : ProjectiveImageCriterion K δ Λ) (i : K →+* Alg_100) {Ω : Type} [Field Ω]
    [Algebra Alg_100 Ω] (C : FixedPairDecomposition Ω)
    (y : Ω) : Prop :=
  value_1 ((algebraMap Alg_100 Ω).comp i) C.t y M.g = 0 ∧ Alg_100⟮C.t, y⟯ = ⊤ ∧ C.residue_degree_eq_finrank_of_surjective = M.g.natDegree
end Model

def number_field_subextension_condition_1 : Prop := ∀ (Ω : Type) [Field Ω] [Algebra Alg_100 Ω] (C : FixedPairDecomposition Ω),
  (∀ v : Place_1 Ω, v.1 C.t ≤ 1 → ∃ b e, C.Over v b e) ∧ (∀ v b e, C.Over v b e → e ≤ C.residue_degree_eq_finrank_of_surjective) ∧
  (∀ b, {v | ∃ e, C.Over v b e}.encard ≤ C.residue_degree_eq_finrank_of_surjective) ∧
  ∀ w : Ω, (∀ v : Place_1 Ω, v.1 C.t ≤ 1 → v.1 w ≤ 1) → IsIntegral (Algebra.adjoin Alg_100 {C.t}) w

def number_field_extension_condition_21 : Prop := ∀ (Ω : Type) [Field Ω] [Algebra Alg_100 Ω] (C : FixedPairDecomposition Ω) (v : Place_1 Ω)
    (b : Alg_100) (e : ℕ) (j : ℤ)
  (w : Ω), C.Over v b e → v.1 w = exp (-j) → v.1
      (e * (C.t - algebraMap Alg_100 Ω b) * C.d w - j * w) < v.1 w

def intermediate_field_height_condition_5 : Prop := ∀ (Ω : Type) [Field Ω] [Algebra Alg_100 Ω] (C : FixedPairDecomposition Ω) (v : Place_1 Ω) (b : Alg_100)
    (e N M : ℕ)
  (R : Alg_100[X]) (w : Ω), C.Over v b e → e ≤ N → R.eval b = 0 → (derivative R).eval b ≠ 0 →
    (v.1 w ≤ exp (M : ℤ) → v.1 (C.map_coefficients_of_algebra_compatibility (aeval C.t R) N M w) ≤ 1) ∧
    (v.1 w ≤ 1 → v.1 (C.map_coefficients_of_algebra_compatibility (aeval C.t R) N M w) = v.1 w)
def valuation_control_of_derivative_estimate : Prop := number_field_extension_condition_21 → intermediate_field_height_condition_5

def placewise_absolute_value_bound : Prop := ∀ (K : Type) [Field K] [NumberField K] (δ : ℕ) (Λ : ℝ) (M : ProjectiveImageCriterion K δ Λ)
    (i : K →+* Alg_100)
  (Ω : Type) [Field Ω] [Algebra Alg_100 Ω] (C : FixedPairDecomposition Ω) (y : Ω) (v : Place_1 Ω) (b : Alg_100) (e : ℕ),
      M.DifferentialCoordinateSystem i C y →
    C.Over v b e → 2 ≤ e → value_1 i b 0 (.C M.Δ) = 0 ∧ ∃ c : Fin (2 * δ ^ 3 + 1) × Fin δ → Alg_100,
      v.1 ((∑ p, c p • (C.t ^ (p.1 : ℕ) * y ^ (p.2 : ℕ))) / value_1 ((algebraMap Alg_100 Ω).comp i) C.t y
          (.C M.Δ)) = exp (-1 : ℤ)

def number_field_extension_condition : Prop := ∀ (Ω : Type) [Field Ω] [Algebra Alg_100 Ω] (C : FixedPairDecomposition Ω) (g : ℕ) (s : Ω)
    (S : Finset Alg_100), 2 ≤ g →
  Genus_1 Ω g → C.place_t_eq_exp_one_of_one_lt → C.admissible_index_map s → (∀ v b e, C.Over v b e → 2 ≤ e → b ∈ S) →
    2 ≤ C.residue_degree_eq_finrank_of_surjective ∧ ∃ l ≤ S.card * C.residue_degree_eq_finrank_of_surjective, ∀ A B : Alg_100[X], B ≠ 0 →
      (Algebra.norm Alg_100⟮C.t⟯ ((l : Ω) + C.d s) : Ω) * aeval C.t B = aeval C.t A →
          2 * C.residue_degree_eq_finrank_of_surjective < B.natDegree

def power_monomial_condition : Prop := ∀ (K : Type) [Field K] [NumberField K] (i : K →+* Alg_100) (Ω : Type) [Field Ω]
    [Algebra Alg_100 Ω]
  (C : FixedPairDecomposition Ω) (s : Ω) (a l : ℕ) (G : (OrthogonalTripotentDecomposition K)[X]), 1 ≤ a → 2 ≤ C.residue_degree_eq_finrank_of_surjective → CommonFormallyEtaleHypersurfaceChart a C.residue_degree_eq_finrank_of_surjective G →
      Alg_100⟮C.t, s⟯ = ⊤ →
    G.eval₂ (MvPolynomial.eval₂Hom ((algebraMap Alg_100 Ω).comp i) ![1, C.t]) s = 0 →
    (∀ A B : Alg_100[X], B ≠ 0 → (Algebra.norm Alg_100⟮C.t⟯ ((l : Ω) + C.d s) : Ω) * aeval C.t B =
        aeval C.t A →
      2 * C.residue_degree_eq_finrank_of_surjective < B.natDegree) →
    Data_1 a C.residue_degree_eq_finrank_of_surjective G 0 (-1) (MvPolynomial.C (l : K) * MvPolynomial.X 0 ^ (a - 1))

def exponent_growth_condition : Prop := ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* Alg_100)
    (G : MvPolynomial (Fin 2) K)
  (H : ℝ), G.totalDegree ≤ δ → HasLargeHeight_1 (MvPolynomial.map i G) → (∀ m, AbcStatement_1.ht (G.coeff m) ≤ H) →
    ∃ (M : ProjectiveImageCriterion K δ ((δ * finrank ℚ K + 2) ^ 14 * (H + 1))) (Ω : Type) (_ : Field Ω)
        (_ : Algebra Alg_100 Ω) (C : FixedPairDecomposition Ω)
      (y : Ω) (g : ℕ), M.DifferentialCoordinateSystem i C y ∧ C.place_t_eq_exp_one_of_one_lt ∧ 2 ≤ g ∧ Genus_1 Ω g ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j, AbcStatement_1.ht (P j) ≤ (δ + 2) ^ 6 * (H + 1) ∨
        ∃ t₀ y₀ : K, value_1 (RingHom.id K) t₀ y₀ M.g = 0 ∧ AbcStatement_1.ht (P j) ≤
            (δ + 2) ^ 6 * (H + 1 + AbcStatement_1.ht t₀)

def bounded_polynomial_numerator_exists : Prop := ∀ (K : Type) [Field K] [NumberField K] (δ : ℕ) (Λ L : ℝ) (M : ProjectiveImageCriterion K δ Λ)
    (i : K →+* Alg_100)
  (Ω : Type) [Field Ω] [Algebra Alg_100 Ω] (C : FixedPairDecomposition Ω) (y : Ω) (A : (𝓞 K)[X][X]), M.DifferentialCoordinateSystem i C y →
    Sized_1 A (2 * δ ^ 3) L → ∃ A' : (𝓞 K)[X][X], Sized_1 A' (14 * δ ^ 8) (L + (δ + 2) ^ 10 * (Λ + 1)) ∧
      let ev := value_1 ((algebraMap Alg_100 Ω).comp i) C.t y
      C.map_coefficients_of_algebra_compatibility (ev (.C M.R)) δ (2 * δ ^ 4) (ev A / ev (.C M.Δ)) =
          ev A' / ev (.C M.Δ) ^ (2 * δ ^ 5 + 1)

def tower_height_condition : Prop := ∀ (K : Type) [Field K] [NumberField K] (δ : ℕ) (Λ : ℝ) (M : ProjectiveImageCriterion K δ Λ)
    (i : K →+* Alg_100)
  (Ω : Type) [Field Ω] [Algebra Alg_100 Ω] (C : FixedPairDecomposition Ω) (y : Ω), M.DifferentialCoordinateSystem i C y →
    ∃ A : (𝓞 K)[X][X], Sized_1 A (14 * δ ^ 8) ((δ + 2) ^ 12 * (Λ + 1)) ∧
      let ev := value_1 ((algebraMap Alg_100 Ω).comp i) C.t y
      C.admissible_index_map (ev A / ev (.C M.Δ) ^ (2 * δ ^ 5 + 1))
def tower_height_of_placewise_bounds : Prop := number_field_subextension_condition_1 → number_field_extension_condition_21 → intermediate_field_height_condition_5 → placewise_absolute_value_bound → bounded_polynomial_numerator_exists →
    tower_height_condition

def height_le_or_exists_specialized_root : Prop := ∀ (K : Type) [Field K] [NumberField K] (δ m n : ℕ) (Λ L : ℝ)
    (M : ProjectiveImageCriterion K δ Λ)
  (i : K →+* Alg_100) (Ω : Type) [Field Ω] [Algebra Alg_100 Ω] (C : FixedPairDecomposition Ω) (y : Ω) (A : (𝓞 K)[X][X]),
      M.DifferentialCoordinateSystem i C y →
    Sized_1 A m L → n ≤ m →
    let ev := value_1 ((algebraMap Alg_100 Ω).comp i) C.t y
    IsIntegral (Algebra.adjoin Alg_100 {C.t}) (ev A / ev (.C M.Δ) ^ n) →
    ∃ G : (OrthogonalTripotentDecomposition K)[X], CommonFormallyEtaleHypersurfaceChart (2 * δ * m) C.residue_degree_eq_finrank_of_surjective G ∧ bivariate_coefficient_height G ≤ (m + δ + 2) ^ 14 * (L + Λ + 1) ∧
      G.eval₂ (MvPolynomial.eval₂Hom ((algebraMap Alg_100 Ω).comp i) ![1, C.t])
          (ev A / ev (.C M.Δ) ^ n) = 0 ∧
      ∀ t₀ y₀ : K, value_1 (RingHom.id K) t₀ y₀ M.g = 0 →
        AbcStatement_1.ht t₀ ≤ Λ + 1 ∨ ∃ s₀ : K, G.eval₂ (MvPolynomial.eval ![1, t₀]) s₀ = 0

def bivariate_point_height_alternative : Prop := ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* Alg_100)
    (G : MvPolynomial (Fin 2) K)
  (H : ℝ), G.totalDegree ≤ δ → HasLargeHeight_1 (MvPolynomial.map i G) → (∀ m, AbcStatement_1.ht (G.coeff m) ≤ H) →
    ∃ N ≤ δ, ∃ (G' : (OrthogonalTripotentDecomposition K)[X]) (α β : K) (lam : OrthogonalTripotentDecomposition K), Data_1 (28 * δ ^ 9) N G' α β lam ∧
      bivariate_coefficient_height G' + AbcStatement_1.ht α + AbcStatement_1.ht β + hP_1 lam ≤ (δ * finrank ℚ K + 2) ^ 200 * (H + 1) ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j, AbcStatement_1.ht (P j) ≤
          (δ * finrank ℚ K + 2) ^ 200 * (H + 1) ∨
        ∃ s t : K, G'.eval₂ (MvPolynomial.eval ![1, t]) s = 0 ∧ AbcStatement_1.ht (P j) ≤
            (δ + 2) ^ 6 * (H + 1 + AbcStatement_1.ht t)
def height_alternative_of_auxiliary_estimates : Prop :=
  exponent_growth_condition → placewise_absolute_value_bound → tower_height_condition → height_le_or_exists_specialized_root → number_field_extension_condition → power_monomial_condition → bivariate_point_height_alternative

end ExplicitBounds_1.NumberFieldPlaces_1
