import P.Value_M24014
import P.Siegel_M99756
import P.NaturalScalarFamilyCondition_M80696
import P.IsIntegralOfPrimeLocalTests_M79584

noncomputable section
namespace w_arith.IntegralPoints_1
open NumberField Polynomial IntermediateField Module PlaneModel_1 D

def conjugate_point_condition {R : Type} [CommRing R] (A : R[X][X]) (e : ℕ) : Prop := ∀ j, A.coeff j ≠ 0 → (A.coeff j).natDegree + j ≤ e

def FieldTuple (G : MvPolynomial (Fin 2) Alg_100) {Ω : Type} [Field Ω] [Algebra Alg_100 Ω] (x y : Ω) : Prop :=
  Irreducible G ∧ Transcendental Alg_100 x ∧ Alg_100⟮x, y⟯ = ⊤ ∧ MvPolynomial.aeval ![x, y] G = 0

def intermediate_number_field_condition_2 : Prop := ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* Alg_100) (G : MvPolynomial (Fin 2) K)
  (H : ℝ) (Ω : Type) [Field Ω] [Algebra Alg_100 Ω] (x y : Ω), G.totalDegree ≤ δ → (∀ m, AbcStatement_1.ht (G.coeff m) ≤ H) →
    FieldTuple (MvPolynomial.map i G) x y →
    ∃ (M : ProjectiveImageCriterion K δ ((δ * finrank ℚ K + 2) ^ 20 * (H + 1))) (C : FixedPairDecomposition Ω) (κ : ℕ) (a₀ : 𝓞 K), κ ≤ δ ∧ a₀ ≠ 0 ∧
      Real.log (max 1 (house (a₀ : K))) ≤ (δ * finrank ℚ K + 2) ^ 20 * (H + 1) ∧ C.t = x - κ * y ∧
      M.DifferentialCoordinateSystem i C (algebraMap Alg_100 Ω (i a₀) * y) ∧ conjugate_point_condition M.g M.g.natDegree ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → value_1 (RingHom.id K) (P 0 - κ * P 1) (a₀ * P 1) M.g = 0

def number_field_extension_condition : Prop := ∀ (Ω : Type) [Field Ω] [Algebra Alg_100 Ω] (C : FixedPairDecomposition Ω) (g n : ℕ) (s : Ω) (S : Finset Alg_100),
  Genus_1 Ω g → {v : Place_1 Ω | 1 < v.1 C.t}.encard = n → 2 < 2 * g + n → C.admissible_index_map s →
  (∀ v b e, C.Over v b e → 2 ≤ e → b ∈ S) →
    2 ≤ C.residue_degree_eq_finrank_of_surjective ∧ ∃ l ≤ S.card * C.residue_degree_eq_finrank_of_surjective, ∀ A B : Alg_100[X], B ≠ 0 →
      (Algebra.norm Alg_100⟮C.t⟯ ((l : Ω) + C.d s) : Ω) * aeval C.t B = aeval C.t A → C.residue_degree_eq_finrank_of_surjective < B.natDegree

def power_monomial_condition : Prop := ∀ (K : Type) [Field K] [NumberField K] (i : K →+* Alg_100) (Ω : Type) [Field Ω] [Algebra Alg_100 Ω]
  (C : FixedPairDecomposition Ω) (s : Ω) (a l : ℕ) (G : (OrthogonalTripotentDecomposition K)[X]), 1 ≤ a → 2 ≤ C.residue_degree_eq_finrank_of_surjective → CommonFormallyEtaleHypersurfaceChart a C.residue_degree_eq_finrank_of_surjective G → Alg_100⟮C.t, s⟯ = ⊤ →
    G.eval₂ (MvPolynomial.eval₂Hom ((algebraMap Alg_100 Ω).comp i) ![1, C.t]) s = 0 →
    (∀ A B : Alg_100[X], B ≠ 0 → (Algebra.norm Alg_100⟮C.t⟯ ((l : Ω) + C.d s) : Ω) * aeval C.t B = aeval C.t A →
      C.residue_degree_eq_finrank_of_surjective < B.natDegree) →
    Data_1 a C.residue_degree_eq_finrank_of_surjective l (dehomogenize_ne_zero_of_is_homogeneous G) ∧ Irreducible ((dehomogenize_ne_zero_of_is_homogeneous G).map (mapRingHom (algebraMap K (AlgebraicClosure K)))) ∧
      bivariate_height (dehomogenize_ne_zero_of_is_homogeneous G) ≤ bivariate_coefficient_height G ∧ ∀ t₀ s₀ : K, G.eval₂ (MvPolynomial.eval ![1, t₀]) s₀ = aeval_section_eq_inv_smul (dehomogenize_ne_zero_of_is_homogeneous G) t₀ s₀

def siegel_of_weighted_submodule_criterion : Prop :=
  placewise_absolute_value_bound → tower_height_condition → height_le_or_exists_specialized_root → intermediate_number_field_condition_2 → number_field_extension_condition → power_monomial_condition → weighted_submodule_criterion → Siegel_1

def intermediate_field_extension_condition_2 : Prop := ∀ (δ H g n : ℕ) (f : MvPolynomial (Fin 2) ℤ), Sized_1 f δ H →
  Type_sym (MvPolynomial.map (Int.castRingHom Alg_100) f) g n → 2 < 2 * g + n → ∀ z : Fin 2 → ℤ, MvPolynomial.eval z f = 0 →
    ∀ j, |z j| ≤ 2 ^ ((15 * (δ + 1)) ^ (45 * 10 ^ 15) * (H + 1))
def subfield_extension_condition_1 : Prop := Siegel_1 → intermediate_field_extension_condition_2

def intermediate_field_arithmetic_condition_5 : Prop := ∀ G : MvPolynomial (Fin 2) Alg_100,
  (Irreducible G → (∃ a b : Alg_100, a ≠ 0 ∧ G = MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b) ∨ ∃ g n, Type_sym G g n) ∧
  ∀ g n, Type_sym G g n → 1 ≤ n

def top {R : Type} [CommRing R] (A : R[X][X]) (e : ℕ) : R[X] :=
  ∑ j ∈ Finset.range (e + 1), monomial j ((A.coeff j).coeff (e - j))
def val {Ω : Type} [Field Ω] [Algebra Alg_100 Ω] (t y : Ω) (A : Alg_100[X][X]) : Ω :=
  A.eval₂ (eval₂RingHom (algebraMap Alg_100 Ω) t) y
def Flat {δ : ℕ} {Λ : ℝ} (M : ProjectiveImageCriterion ℚ δ Λ) : Prop := conjugate_point_condition M.g M.g.natDegree ∧
  ((top M.g M.g.natDegree).map ((algebraMap ℚ Alg_100).comp (algebraMap (𝓞 ℚ) ℚ))).Separable
def place_element_condition {Ω : Type} [Field Ω] [Algebra Alg_100 Ω] (o : Place_1 Ω) (u : Ω) : Prop :=
  o.1 u = WithZero.exp (1 : ℤ) ∧ ∀ v : Place_1 Ω, v ≠ o → v.1 u ≤ 1

def subfield_height_condition : Prop := ∀ (δ : ℕ) (Λ : ℝ) (M : ProjectiveImageCriterion ℚ δ Λ) (Ω : Type) [Field Ω] [Algebra Alg_100 Ω] (C : FixedPairDecomposition Ω) (y : Ω),
  M.DifferentialCoordinateSystem (algebraMap ℚ Alg_100) C y → conjugate_point_condition M.g M.g.natDegree →
    ∃ (M' : ProjectiveImageCriterion ℚ δ ((δ + 2) ^ 20 * (Λ + 1))) (C' : FixedPairDecomposition Ω) (b : ℕ), b ≤ 2 * δ ^ 3 ∧ C'.t = (C.t - b)⁻¹ ∧
      M'.DifferentialCoordinateSystem (algebraMap ℚ Alg_100) C' (y * C'.t) ∧ Flat M'

def IntegralSubsetMonomials : Prop := ∀ (δ : ℕ) (Λ : ℝ) (M : ProjectiveImageCriterion ℚ δ Λ) (Ω : Type) [Field Ω] [Algebra Alg_100 Ω] (C : FixedPairDecomposition Ω) (y : Ω),
  M.DifferentialCoordinateSystem (algebraMap ℚ Alg_100) C y → ∃ (r n : ℕ) (A : Fin r → (𝓞 ℚ)[X][X]), r ≤ (δ + 2) ^ 6 ∧ n ≤ (δ + 2) ^ 12 ∧
    let ev := value_1 ((algebraMap Alg_100 Ω).comp (algebraMap ℚ Alg_100)) C.t y
    (∀ ν, PlaneModel_1.Sized_1 (A ν) ((δ + 2) ^ 20) ((δ + 2) ^ 30 * (Λ + 1)) ∧
      IsIntegral (Algebra.adjoin Alg_100 {C.t}) (ev (A ν) / ev (.C M.Δ) ^ n)) ∧
    ∀ w : Ω, IsIntegral (Algebra.adjoin Alg_100 {C.t}) w →
      ∃ (α : Alg_100[X][X]) (c : Fin r → Alg_100), w = val C.t y α + ∑ ν, c ν • (ev (A ν) / ev (.C M.Δ) ^ n)
def intermediate_field_degree_condition_33 : Prop := number_field_subextension_condition_1 → number_field_extension_condition_21 → intermediate_field_height_condition_5 → placewise_absolute_value_bound → bounded_polynomial_numerator_exists → IntegralSubsetMonomials

def power_and_bounded_value_degree_bounds : Prop := ∀ (δ : ℕ) (Λ : ℝ) (M : ProjectiveImageCriterion ℚ δ Λ) (Ω : Type) [Field Ω] [Algebra Alg_100 Ω] (C : FixedPairDecomposition Ω) (y : Ω),
  M.DifferentialCoordinateSystem (algebraMap ℚ Alg_100) C y → Flat M → C.place_t_eq_exp_one_of_one_lt ∧ (∀ v : Place_1 Ω, v.1 y ≤ max 1 (v.1 C.t)) ∧
    ∃ θ : Place_1 Ω → Alg_100, Set.BijOn θ {v | 1 < v.1 C.t}
        {η | ((top M.g M.g.natDegree).map ((algebraMap ℚ Alg_100).comp (algebraMap (𝓞 ℚ) ℚ))).eval η = 0} ∧
      ∀ (A : Alg_100[X][X]) (e : ℕ), A.natDegree < M.g.natDegree →
        (conjugate_point_condition A e ↔ ∀ v : Place_1 Ω, 1 < v.1 C.t → v.1 (val C.t y A) ≤ WithZero.exp (e : ℤ)) ∧
        (conjugate_point_condition A e → ∀ v : Place_1 Ω, 1 < v.1 C.t →
          (v.1 (val C.t y A) < WithZero.exp (e : ℤ) ↔ (top A e).eval (θ v) = 0))

def bounded_degree_numerator_representation : Prop := ∀ (Ω : Type) [Field Ω] [Algebra Alg_100 Ω] (C : FixedPairDecomposition Ω) (o : Place_1 Ω),
  (Genus_1 Ω 0 → ∃ u, place_element_condition o u) ∧ ∀ u, place_element_condition o u → Alg_100⟮u⟯ = ⊤ ∧
    ∃ Q : Alg_100[X], Q ≠ 0 ∧ Q.natDegree ≤ C.residue_degree_eq_finrank_of_surjective ∧ ∀ φ : Ω, (∀ v : Place_1 Ω, v.1 φ ≤ max 1 (v.1 C.t)) →
      ∃ A : Alg_100[X], A.natDegree ≤ C.residue_degree_eq_finrank_of_surjective ∧ φ * aeval u Q = aeval u A

def intermediate_field_condition_66 : Prop := ∀ (δ : ℕ) (Λ : ℝ) (M : ProjectiveImageCriterion ℚ δ Λ) (Ω : Type) [Field Ω] [Algebra Alg_100 Ω] (C : FixedPairDecomposition Ω)
  (y : Ω), M.DifferentialCoordinateSystem (algebraMap ℚ Alg_100) C y → Flat M → Genus_1 Ω 0 →
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (i : E →+* Alg_100) (A : (𝓞 E)[X][X]) (n : ℕ) (o : Place_1 Ω),
      n ≤ (δ + 2) ^ 12 ∧ PlaneModel_1.Sized_1 A ((δ + 2) ^ 40) ((δ + 2) ^ 100 * (Λ + 1)) ∧
      place_element_condition o (value_1 ((algebraMap Alg_100 Ω).comp i) C.t y A /
        value_1 ((algebraMap Alg_100 Ω).comp (algebraMap ℚ Alg_100)) C.t y (.C M.Δ) ^ n)
def intermediate_field_extension_condition_3 : Prop := number_field_subextension_condition_1 → IntegralSubsetMonomials → power_and_bounded_value_degree_bounds → bounded_degree_numerator_representation → linear_system_solution_quot_size_bound → intermediate_field_condition_66

def has_bounded_algebraic_relation {Ω : Type} [Field Ω] [Algebra Alg_100 Ω] (x y : Ω) (δ : ℕ) (L : ℝ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (i : E →+* Alg_100) (A B Q : E[X]) (u : Ω), Alg_100⟮u⟯ = ⊤ ∧ Q ≠ 0 ∧
    (∀ P ∈ [A, B, Q], P.natDegree ≤ δ ∧ ∀ k, AbcStatement_1.ht (P.coeff k) ≤ L) ∧
    x * aeval u (Q.map i) = aeval u (A.map i) ∧ y * aeval u (Q.map i) = aeval u (B.map i)

def intermediate_field_bound_21 : Prop := ∀ (δ : ℕ) (Λ : ℝ) (M : ProjectiveImageCriterion ℚ δ Λ) (Ω : Type) [Field Ω] [Algebra Alg_100 Ω] (C : FixedPairDecomposition Ω)
  (y : Ω), M.DifferentialCoordinateSystem (algebraMap ℚ Alg_100) C y → Flat M → Genus_1 Ω 0 → has_bounded_algebraic_relation C.t y δ ((δ + 2) ^ 150 * (Λ + 1))
def intermediate_field_bound_condition_3 : Prop := intermediate_field_condition_66 → power_and_bounded_value_degree_bounds → bounded_degree_numerator_representation → linear_system_solution_quot_size_bound → intermediate_field_bound_21

def intermediate_field_degree_condition_17 : Prop := ∀ (δ H : ℕ) (f : MvPolynomial (Fin 2) ℤ) (Ω : Type) [Field Ω] [Algebra Alg_100 Ω] (x y : Ω),
  Sized_1 f δ H → FieldTuple (MvPolynomial.map (Int.castRingHom Alg_100) f) x y → Genus_1 Ω 0 →
    has_bounded_algebraic_relation x y δ ((δ + 2) ^ 200 * (H + 1))
def ideal_factorization_condition_2 : Prop := intermediate_number_field_condition_2 → subfield_height_condition → intermediate_field_bound_21 → intermediate_field_degree_condition_17

end w_arith.IntegralPoints_1
