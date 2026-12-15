import Mathlib
import P.CharacteristicLocus_M31286
import P.ProjectiveImageCriterion_M12491
import P.ValuativeRankOneBounds_M62595
import P.ExistsUniformValuationBoundOfIsAlgebra_M68187
import P.ComplexCrossRatio_M58674

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_2

open EllipticFunctionArithmetic AnalyticFieldExtensions_1 ContinuousDifferentiability_1 MvPolynomial Filter Topology
open AnalyticFieldExtensions_1.Z (complex_tuple_rank_condition ValuativeRankOneBounds complexify_polynomials)
open differentiable_map_condition_3 (total_degree_aeval_le_sq)

noncomputable section

section
variable (K : Type) {F F' ι I : Type} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
def CanonicalAnticommutationRelations (δ : ℕ) (y : ι → F) (S : Finset ι) : Prop :=
  ∃ G : MvPolynomial ι K, G ≠ 0 ∧ G.totalDegree ≤ δ ∧ (∀ i ∈ G.vars, i ∈ S) ∧ aeval y G = 0
def RationalBoxApproximation (δ z : ℕ) (y : ι → F) : Prop := ∀ S : Finset ι, S.card = z + 1 → CanonicalAnticommutationRelations K δ y S
def coordinate_specialization_condition_3 (δ e : ℕ) (η : ι → F) (y : ι → F') : Prop :=
  (∀ G : MvPolynomial ι K, aeval η G = 0 → aeval y G = 0) ∧
  (∀ G : MvPolynomial ι K, G.totalDegree ≤ e → aeval y G = 0 → aeval η G = 0) ∧
  ∀ S : Finset ι, AlgebraicIndependent K (fun i : S => η i) ∨ CanonicalAnticommutationRelations K δ η S
variable {K}
def eval_polynomial_tower_2 (t : I → F) (u : F) (m : Polynomial (MvPolynomial I K)) : F :=
  Polynomial.eval₂ (aeval t : MvPolynomial I K →ₐ[K] F).toRingHom u m
end

def siegel_family_number_field_valuation_condition : Prop :=
  ∀ (K F I ι : Type) [Field K] [Field F] [Algebra K F] [Fintype I] [Fintype ι] (M δ : ℕ) (t : I → F) (η : ι → F)
    (m : ι → Polynomial (MvPolynomial I K)) (G : MvPolynomial ι K), Fintype.card I ≤ M → Fintype.card ι ≤ M → M ≤ δ →
    2 ≤ δ → (∀ j, (m j).natDegree ≤ δ ∧ (∀ k, ((m j).coeff k).totalDegree ≤ δ) ∧ aeval t (m j).leadingCoeff ≠ 0 ∧
      eval_polynomial_tower_2 t (η j) (m j) = 0) → G.totalDegree ≤ δ → aeval η G ≠ 0 → ∃ R : Polynomial (MvPolynomial I K),
        R.coeff 0 ≠ 0 ∧ (R.coeff 0).totalDegree ≤ δ ^ (2 * M + 4) ∧ eval_polynomial_tower_2 t (aeval η G) R = 0

def normalized_weight_valuation_condition : Prop :=
  ∀ (K Ω F I ι : Type) [Field K] [Field Ω] [IsAlgClosed Ω] [Field F] [Algebra K Ω] [Algebra K F] [Fintype ι]
    (t : I → Ω) (z : I → F) (y : ι → F) (m : ι → Polynomial (MvPolynomial I K)), AlgebraicIndependent K t →
    (∀ j, aeval z (m j).leadingCoeff ≠ 0 ∧ eval_polynomial_tower_2 z (y j) (m j) = 0) → ∃ η : ι → Ω, (∀ j, eval_polynomial_tower_2 t (η j) (m j) = 0) ∧
      ∀ G : MvPolynomial (I ⊕ ι) K, aeval (Sum.elim t η) G = 0 → aeval (Sum.elim z y) G = 0

def admissible_growth : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) (ι : Type) [Fintype ι] (M δ : ℕ) (y : ι → ℂ), Countable K → Fintype.card ι ≤ M → M ≤ δ →
    2 ≤ δ → ∃ (h_le_8259 : ℕ) (η : ι → ℂ), δ ≤ h_le_8259 ∧ h_le_8259 ≤ δ ^ (4 * M + 8) ^ 2 ^ M ∧ coordinate_specialization_condition_3 K h_le_8259 (h_le_8259 ^ 2) η y

def dedekind_ideal_property : Prop :=
  ∀ (K F ι : Type) [Field K] [CharZero K] [Field F] [Algebra K F] [Fintype ι] (δ : ℕ) (η l : ι → F),
    (∀ S : Finset ι, AlgebraicIndependent K (fun i : S => η i) ∨ CanonicalAnticommutationRelations K δ η S) → (∀ G : MvPolynomial ι K, G.totalDegree ≤ δ →
      aeval η G = 0 → ∑ j, aeval η (pderiv j G) * l j = 0) → ∃ D : Derivation K F F, ∀ j, D (η j) = l j

def valuation_extension_assumption : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) (F ι κ : Type) [Field F] [Algebra K F] [Fintype ι] [Fintype κ] (y l : ι → F) (w : κ → F),
    Countable K → (∀ G : MvPolynomial ι K, aeval y G = 0 → ∑ j, aeval y (pderiv j G) * l j = 0) →
    ∃ (E : IntermediateField K F) (φ : E →ₐ[K] ℂ) (D : Derivation K ℂ ℂ) (y' l' : ι → E) (w' : κ → E),
      (∀ j, y' j = y j ∧ l' j = l j ∧ D (φ (y' j)) = φ (l' j)) ∧ ∀ k, w' k = w k

def bounded_derivation_specialization : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) (ι : Type) [Fintype ι] (M δ : ℕ) (y : ι → ℂ) (D : Derivation K ℂ ℂ), Countable K →
    2 * Fintype.card ι ≤ M → M ≤ δ → 2 ≤ δ → ∃ (h_le_8259 : ℕ) (η : ι → ℂ) (D' : Derivation K ℂ ℂ), δ ≤ h_le_8259 ∧
      h_le_8259 ≤ δ ^ (4 * M + 8) ^ 2 ^ M ∧ coordinate_specialization_condition_3 K h_le_8259 h_le_8259 (Sum.elim η fun i => D' (η i)) (Sum.elim y fun i => D (y i))

def valuation_subring_index_condition (D : ℂ → ℂ) (t P Q R : ℂ) : Prop :=
  Q ^ 3 ≠ R ^ 2 ∧ D P = D t * (P ^ 2 - Q) ∧ D Q = D t * (4 * (P * Q - R)) ∧ D R = D t * (6 * (P * R - Q ^ 2))

def intermediate_field_ideal_condition_2 : Prop :=
  ∀ (C : IntermediateField ℚ ℂ) (D : Derivation C ℂ ℂ) (ι : Type) (f : ι → ℂ → ℂ) (A B : ι → MvPolynomial ι C),
    (∀ i, AnalyticAt ℂ (f i) 0 ∧ aeval (fun k => f k 0) (B i) ≠ 0 ∧ D (f i 0) = deriv (f i) 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), deriv (f i) s * aeval (fun k => f k s) (B i) = aeval (fun k => f k s) (A i)) →
    ∀ H : MvPolynomial ι C, aeval (fun k => f k 0) H = 0 → ∀ᶠ s in 𝓝 (0 : ℂ), aeval (fun k => f k s) H = 0

def theta_valuation_condition : Prop :=
  ∀ (C : IntermediateField ℚ ℂ) (D : Derivation C ℂ ℂ) (t P Q R : Fin 2 → ℂ) (H G : MvPolynomial (Fin 2) C),
    (∀ i, D (t i) ≠ 0 ∧ valuation_subring_index_condition D (t i) (P i) (Q i) (R i)) → H ≠ 0 → G ≠ 0 → aeval t H = 0 → aeval (coordinate_combination Q R) G = 0 →
      ∃ N ≤ G.totalDegree, complex_polynomial_relation N (coordinate_combination Q R 0) (coordinate_combination Q R 1)

structure AlgebraicCoordinateData {n : ℕ} (k : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (J T1 I : Finset (Fin n)) : Prop where
  lie_102 : Countable k
  rational_matrix_bound_of_similitude : algebraicClosure ℚ ℂ ≤ k
  mem : ∀ i, i ∈ J ↔ IsAlgebraic k (x i)
  sub : I ⊆ T1
  ne : I.Nonempty
  ind : AlgebraicIndependent k fun i : I => x i
  alg : ∀ i, IsAlgebraic (IntermediateField.adjoin k (x '' (I : Set (Fin n)))) (x i)
  exists_scalar_transform_of_homogeneous : ∀ i, i ∉ J → ∃ a ∈ T1, ∃ N, complex_polynomial_relation N (x i) (x a)

def polynomial_relation_condition_18 : Prop :=
  ∀ (n : ℕ) (k : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (J T1 I : Finset (Fin n)), AlgebraicCoordinateData k x J T1 I →
    ∃ (D : Derivation k ℂ ℂ) (t P Q R : Fin n → ℂ) (w : Option (Fin n) → ℂ) (a : Fin n → Option (Fin n))
      (g : Fin n → Fin 4 → ℂ), (∀ G : MvPolynomial (Fin n) k, aeval (coordinate_combination Q R) G = 0 ↔ aeval x G = 0) ∧
      ∀ i, valuation_subring_index_condition D (t i) (P i) (Q i) (R i) ∧ (D (t i) = 0 ↔ i ∈ J) ∧ (∀ e, D (g i e) = 0) ∧ (i ∉ J →
        (∀ b, a i = some b → b ∈ T1 \ I) ∧ g i 2 * w (a i) + g i 3 ≠ 0 ∧
          t i * (g i 2 * w (a i) + g i 3) = g i 0 * w (a i) + g i 1)

def even_theta_relations_compatibility : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∃ Φ : MvPolynomial (Fin 2) ℚ, Φ.totalDegree ≤ 2 * N ^ 4 ∧
    ∀ x y : ℂ, aeval ![x, y] Φ = 0 ↔ complex_polynomial_relation N x y

def tripotent_analytic_subfield_condition : Prop :=
  ∀ (n δ : ℕ) (K k : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (J T1 I : Finset (Fin n)), K ≤ k → AlgebraicCoordinateData k x J T1 I → 2 ≤ δ →
    ∃ ξ : Fin n → ℂ, coordinate_specialization_condition_3 K (δ ^ ex n) δ ξ x ∧ (∀ i a N, i ∉ J → complex_polynomial_relation N (ξ i) (ξ a) → N ≤ δ ^ ex n) ∧
      ∀ S : Finset (Fin n), Disjoint S J → (∀ i ∈ S, ∀ a ∈ S, i ≠ a → ∀ N, ¬ complex_polynomial_relation N (ξ i) (ξ a)) →
        S.card + total_degree_aeval_le_sq K (fun i : J => ξ i) + I.card ≤ T1.card + total_degree_aeval_le_sq K ξ

def complex_intermediate_field_bound (D : ℕ) (K : IntermediateField ℚ ℂ) : Prop :=
  ∃ (r : ℕ) (t : Fin r → ℂ) (K₀ : IntermediateField (EllipticFunctionArithmetic.C.NoetherianSetSystem t) ℂ), AlgebraicIndependent ℚ t ∧
    FiniteDimensional (EllipticFunctionArithmetic.C.NoetherianSetSystem t) K₀ ∧ Module.finrank (EllipticFunctionArithmetic.C.NoetherianSetSystem t) K₀ ≤ D ∧ K₀.restrictScalars ℚ = K

def complex_coordinate_matching {n : ℕ} (IndependentResidueFamily : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (FilteredCoefficientConditions : Finset (Fin n)) (p : Fin n → ℂ) : Prop :=
  ∃ H : Fin n → Fin 2 → Fin 2 → Polynomial (Polynomial ℂ), ∃ᶠ z in 𝓝[≠] p, AnalyticFieldExtensions_1.complex_coordinate_transform_1 z ∈ AnalyticFieldExtensions_1.complex_polynomial_locus IndependentResidueFamily ∧
    ∃ (g : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (t : ℂ), ∀ i, (g i).det ≠ 0 ∧
      g i 0 0 * z (a i) + g i 0 1 = z i * (g i 1 0 * z (a i) + g i 1 1) ∧ (i ∈ FilteredCoefficientConditions → g i 1 0 ≠ 0) ∧
      ∀ r s, (H i r s).map (Polynomial.evalRingHom t) ≠ 0 ∧ (H i r s).evalEval t (g i r s) = 0

def sequence_growth_condition_with_threshold (ν : ℕ → ℕ) (h n₀ : ℕ) : Prop :=
  ∀ n ≤ n₀, ∀ (δ : ℕ) (IndependentResidueFamily : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (FilteredCoefficientConditions : Finset (Fin n)) (T : ℝ)
    (Adj_101 : Finset (Fin n → ℂ)), (∀ G ∈ IndependentResidueFamily, G.totalDegree ≤ δ) → 1 ≤ T →
    (∀ z ∈ Adj_101, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ T) ∧ mobius_family_condition IndependentResidueFamily a FilteredCoefficientConditions g z) →
    (ν δ : ℝ) * T ^ ((1 : ℝ) / h) < (Adj_101.card : ℝ) → ∃ p ∈ Adj_101, complex_coordinate_matching IndependentResidueFamily a FilteredCoefficientConditions p

def integer_constraint_entry (z : ℂ) : Fin 4 → ℂ := ![2 * Real.pi * Complex.I * z / 12, EisensteinSeries.E2 (UpperHalfPlane.ofComplex z),
  ModularForm.E₄ (UpperHalfPlane.ofComplex z), ModularForm.E₆ (UpperHalfPlane.ofComplex z)]
def is_analytic_over_of_involution_preserving {F : Type} [CommRing F] (y : Fin 4 → F) : Fin 4 → F :=
  ![1, y 1 ^ 2 - y 2, 4 * (y 1 * y 2 - y 3), 6 * (y 1 * y 3 - y 2 ^ 2)]

def complex_family_condition : Prop :=
  ∀ (n : ℕ) (F : Fin n → MvPolynomial (Fin n × Fin 4) ℂ) (p : Fin n → ℂ), (∀ i, 0 < (p i).im) → ∀ᶠ z in 𝓝[≠] p,
    (∀ j, eval (fun k => integer_constraint_entry (z k.1) k.2) (F j) = 0) → (Matrix.of fun j i => ∑ e,
      eval (fun k => integer_constraint_entry (z k.1) k.2) (pderiv (i, e) (F j)) * is_analytic_over_of_involution_preserving (integer_constraint_entry (z i)) e).det = 0

def lie_word_weight_condition {ι : Type} [Fintype ι] (g : LinearApproximation.Mie_100 ι) (Λ : Finset ι) (p : ι → ℝ) : Prop :=
  ∀ H : ι → Polynomial (Polynomial ℝ), ∀ᶠ x in 𝓝 p, g x = 0 → (∃ t, ∀ l ∈ Λ,
    (H l).map (Polynomial.evalRingHom t) ≠ 0 ∧ (H l).evalEval t (x l) = 0) → ∀ i, i ∉ Λ → x i = p i

def ModularDivisibilityData {ι : Type} [Fintype ι] [DecidableEq ι] {c : ℕ} (K : LinearApproximation.PolynomialListBounds c) (S : ℕ) (L : List (LinearApproximation.Mie_100 ι)) (g : LinearApproximation.Mie_100 ι)
    (Λ : Finset ι) (T : ℝ) (P : Finset (ι → ℝ)) : Prop :=
  K.ok S L ∧ g ∈ LinearApproximation.W L ^ S ∧ 1 ≤ T ∧
    (∀ p, ∃ F : MvPolynomial ι ℝ, F.totalDegree ≤ S ∧ ∀ x, eval x F = g (Λ.piecewise x p)) ∧
    ∀ p ∈ P, g p = 0 ∧ (∀ l ∈ Λ, |p l| ≤ T ∧ ∃ k : ℤ, p l = k) ∧ ∀ p' ∈ P,
      (g (Λ.piecewise p' p) = 0 → lie_word_weight_condition g Λ (Λ.piecewise p' p)) ∧ ((∀ i, i ∉ Λ → p i = p' i) → p = p')

def piecewise_vanishing_card_bound : Prop :=
  ∀ (c : ℕ) (K : LinearApproximation.PolynomialListBounds c) (ι : Type) [Fintype ι] [DecidableEq ι] (S : ℕ) (L : List (LinearApproximation.Mie_100 ι)) (g : LinearApproximation.Mie_100 ι)
    (Λ : Finset ι) (T : ℝ) (P : Finset (ι → ℝ)), ModularDivisibilityData K S L g Λ T P → ∀ p' ∈ P, (∀ p ∈ P, g (Λ.piecewise p' p) = 0) →
      P.card ≤ LinearApproximation.exists_ring_maps_with_nilpotent_images (c + 1) S

def polynomial_identity_condition_5 : Prop :=
  ∀ (c : ℕ) (K : LinearApproximation.PolynomialListBounds c) (ι : Type) [Fintype ι] [DecidableEq ι] (S e : ℕ) (L : List (LinearApproximation.Mie_100 ι)) (g : LinearApproximation.Mie_100 ι)
    (Λ J : Finset ι) (T : ℝ) (P : Finset (ι → ℝ)), ModularDivisibilityData K S L g Λ T P → S ≤ e → e ≤ 2 ^ (2 * S) → J ⊆ Λ →
    (∀ j ∈ Λ, j ∉ J → LinearApproximation.indexed_monomial_sum_vanishes_on ((2 * e) ^ S) (insert j J) P) → P.Nonempty →
      ∃ P', LinearApproximation.PlaneCurveAtInfinity (LinearApproximation.exists_ring_maps_with_nilpotent_images (Λ.card + c + 8) S * T ^ (8 * (S : ℝ) ^ 2 / e)) P P' ∧
        (LinearApproximation.indexed_monomial_sum_vanishes_on ((2 * e) ^ S) J P' ∨ ∃ p' ∈ P', ∀ p ∈ P', g (Λ.piecewise p' p) = 0)

def tripotent_extension_condition : Prop :=
  ∀ (c : ℕ) (K : LinearApproximation.PolynomialListBounds c) (ι : Type) [Fintype ι] [DecidableEq ι] (S : ℕ) (L : List (LinearApproximation.Mie_100 ι)) (g : LinearApproximation.Mie_100 ι)
    (Λ : Finset ι) (T : ℝ) (P : Finset (ι → ℝ)), ModularDivisibilityData K S L g Λ T P →
      (P.card : ℝ) ≤ LinearApproximation.exists_ring_maps_with_nilpotent_images (Λ.card + c + 11) S * T ^ (1 / (S : ℝ))

def exists_fixed_tripotent_of_idempotent (n h δ : ℕ) : ℕ := exists_ring_maps_with_nilpotent_images (4 * n + 19) (8 * δ + h + 6 * n + 16)
def auxiliary_coefficient_polynomial : Prop := ∀ n h : ℕ, 1 ≤ h → sequence_growth_condition_with_threshold (exists_fixed_tripotent_of_idempotent n h) h n

def aeval_zero_transfer_to_complex_coordinates : Prop :=
  ∀ (n : ℕ) (K : IntermediateField ℚ ℂ) (IndependentResidueFamily : Finset (MvPolynomial (Fin n) K)) (T FilteredCoefficientConditions : Finset (Fin n)) (a : Fin n → Fin n)
    (p : Fin n → ℂ), Countable K → (∀ i, 0 < (p i).im) → (∀ i ∈ FilteredCoefficientConditions, a i = i) → (∀ i, i ∉ FilteredCoefficientConditions → a i ∈ T) →
    complex_coordinate_matching (complexify_polynomials IndependentResidueFamily) a FilteredCoefficientConditions p → ∃ (k : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (J T1 I : Finset (Fin n)), K ≤ k ∧
      AlgebraicCoordinateData k x J T1 I ∧ T1.card + ((J \ FilteredCoefficientConditions).image a).card ≤ I.card + T.card ∧ (∀ G ∈ IndependentResidueFamily, aeval x G = 0) ∧
      ∀ G : MvPolynomial (Fin n) K, aeval x G = 0 → aeval (AnalyticFieldExtensions_1.complex_coordinate_transform_1 p) G = 0

structure CubicSplittingHeightData (A B : ℕ) (ν : ℕ → ℕ) (n : ℕ) : Prop where
  one : 1 ≤ A
  abc : residue_matrix_condition_6.witt_lift_weierstrass_height_condition A B
  mono : Monotone ν
  le : ∀ x, x ≤ ν x
  exists_uniform_valuation_bound_of_is_algebraic : sequence_growth_condition_with_threshold ν (4 * exists_integral_lift_of_integer B) n

def SiegelGeometryCoreHypotheses (ν : ℕ → ℕ) (A B D n δ : ℕ) : ℕ := (4 * A * D * ν (δ ^ ex n ^ (n + 1))) ^ (2 * exists_integral_lift_of_integer B)
def ComplexPeriodPresentation {n : ℕ} (X : ℕ) (x : Fin n → ℂ) : Prop := ∃ i k, ∃ N ≤ X, EllipticFunctionArithmetic.Bou_100 N x i k

def projective_image_homogenization_principle : Prop :=
  ∀ (A B : ℕ) (ν : ℕ → ℕ) (n δ D r : ℕ) (K : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (IndependentResidueFamily : Finset (MvPolynomial (Fin n) K)),
    CubicSplittingHeightData A B ν n → complex_intermediate_field_bound D K → 2 ≤ δ → (∀ i, IsAlgebraic K (x i)) → complex_tuple_rank_condition x r → r < n →
    (∀ G ∈ IndependentResidueFamily, G.totalDegree ≤ δ ∧ aeval x G = 0) → ComplexPeriodPresentation ((4 * A * D * ν δ) ^ (2 * exists_integral_lift_of_integer B)) x ∨
      ∃ (σ : ℂ →ₐ[K] ℂ) (T FilteredCoefficientConditions : Finset (Fin n)) (a : Fin n → Fin n) (p : Fin n → ℂ), T.card ≤ r ∧ ValuativeRankOneBounds T FilteredCoefficientConditions a x ∧
        (∀ i, 0 < (p i).im) ∧ complex_coordinate_matching (complexify_polynomials IndependentResidueFamily) a FilteredCoefficientConditions p ∧ AnalyticFieldExtensions_1.complex_coordinate_transform_1 p = fun i => σ (x i)

def Core (al : Prop) : Prop :=
  ∀ (A B : ℕ) (ν : ℕ → ℕ) (n δ D r v : ℕ) (K : IntermediateField ℚ ℂ) (x : Fin n → ℂ), CubicSplittingHeightData A B ν n → complex_intermediate_field_bound D K → 2 ≤ δ →
    (al → ∀ i, IsAlgebraic K (x i)) → RationalBoxApproximation K δ v x → complex_tuple_rank_condition x r → r + v < n + total_degree_aeval_le_sq K x → ComplexPeriodPresentation (SiegelGeometryCoreHypotheses ν A B D n δ) x

def finite_witnesses_for_derivation_defect_drop : Prop :=
  ∀ (A B : ℕ) (ν : ℕ → ℕ) (n δ D : ℕ) (K : IntermediateField ℚ ℂ) (p q : Ideal (MvPolynomial (Fin n) ℂ)), CubicSplittingHeightData A B ν n →
    complex_intermediate_field_bound D K → 2 ≤ δ → p.IsPrime → q.IsPrime → p ≤ q → complex_set_ideal_degree_condition K δ p → local_derivation_defect q < local_derivation_defect p →
      ∃ i k, ∃ N ≤ SiegelGeometryCoreHypotheses ν A B D n δ, (∀ y ∈ complex_zero_locus_of_ideal q, complex_polynomial_relation N (y i) (y k)) ∧ ¬ ∀ y ∈ complex_zero_locus_of_ideal p, complex_polynomial_relation N (y i) (y k)

def power_series_evaluation_condition {k ι : Type} [Field k] (K : Set k) (δ : ℕ) (S : Finset ι) (G : MvPolynomial ι k) : Prop :=
  G ≠ 0 ∧ G.totalDegree ≤ δ ∧ G.vars ⊆ S ∧ ∀ m, G.coeff m ∈ K

def prime_ideal_cover_by_polynomial_conditions : Prop :=
  ∀ (k ι : Type) [Field k] [Fintype ι] [DecidableEq ι] (n δ : ℕ) (K : Subfield k) (I : Finset ι) (G : ι → MvPolynomial ι k),
    Fintype.card ι ≤ n → n ≤ δ → 2 ≤ δ → (∀ j, j ∉ I → power_series_evaluation_condition K δ (insert j I) (G j)) →
    ∃ (R : ι → MvPolynomial ι k) (Qs : Finset (Ideal (MvPolynomial ι k))), Qs.card ≤ δ ^ n ∧
      (∀ j, power_series_evaluation_condition K δ I (R j) ∧ (j ∉ I → ∀ x, eval x (R j) ≠ 0 → {u | eval (Function.update x j u) (G j) = 0}.Finite)) ∧
      (∀ q' ∈ Qs, q'.IsPrime ∧ (∀ j, j ∉ I → G j ∈ q') ∧ (∀ F ∈ q', F.vars ⊆ I → F = 0) ∧ ∀ e F, δ ≤ e →
        power_series_evaluation_condition K e Finset.univ F → F ∉ q' → ∃ R' ∈ q' ⊔ Ideal.span {F}, power_series_evaluation_condition K (e ^ (2 * n + 4)) I R') ∧
      ∀ q : Ideal (MvPolynomial ι k), q.IsPrime → (∀ j, j ∉ I → G j ∈ q) → (∃ j, R j ∈ q) ∨ ∃ q' ∈ Qs, q' ≤ q

def uniform_ideal_degree_control : Prop :=
  ∀ (n δ : ℕ) (K : IntermediateField ℚ ℂ) (f : ℕ → ℕ) (𝒬 : Set (Ideal (MvPolynomial (Fin n) ℂ))), n ≤ δ → 2 ≤ δ →
    Monotone f → (∀ x, x ≤ f x) → (∀ q ∈ 𝒬, q.IsPrime) →
    (∀ e q', δ ≤ e → q'.IsPrime → complex_set_ideal_degree_condition K e q' → ∃ Fs : Finset (MvPolynomial (Fin n) ℂ), Fs.card ≤ f e ∧
      (∀ F ∈ Fs, power_series_evaluation_condition (K : Set ℂ) (f e) Finset.univ F ∧ F ∉ q') ∧ ∀ q ∈ 𝒬, q' < q → ∃ F ∈ Fs, F ∈ q) →
    𝒬.Finite ∧ 𝒬.ncard ≤ ((fun e => f e ^ 2 ^ (n + 5))^[n + 1] δ) ^ (n + 1) ^ 2 ∧
      ∀ q ∈ 𝒬, complex_set_ideal_degree_condition K ((fun e => f e ^ 2 ^ (n + 5))^[n + 1] δ) q

def non_cm_polynomial_relation_index_bound : Prop :=
  ∀ (A B n e D : ℕ) (K : IntermediateField ℚ ℂ) (q : Ideal (MvPolynomial (Fin n) ℂ)), 1 ≤ A → residue_matrix_condition_6.witt_lift_weierstrass_height_condition A B → complex_intermediate_field_bound D K →
    1 ≤ e → q.IsPrime → complex_set_ideal_degree_condition K e q → (∀ i c, IsCM_1 c → (∀ x ∈ complex_zero_locus_of_ideal q, x i = c) → complex_size_condition ((2 * A * D * e) ^ exists_integral_lift_of_integer B : ℕ) c) ∧
      ∀ (i k : Fin n) (N : ℕ), (∃ x ∈ complex_zero_locus_of_ideal q, ¬ IsCM_1 (x i)) → (∀ x ∈ complex_zero_locus_of_ideal q, complex_polynomial_relation N (x i) (x k)) →
        N ≤ (2 * A * D * e) ^ exists_integral_lift_of_integer B

def valuation_bound_of_not_integral (ν : ℕ → ℕ) (A B D n δ : ℕ) : ℕ := (4 * A * D * ν (δ ^ ex n ^ (n + 1))) ^ (exists_integral_lift_of_integer B * 2 ^ (n + 10))

def analytic_subfield_hypothesis_1 : Prop :=
  ∀ (A B : ℕ) (ν : ℕ → ℕ) (n δ D : ℕ) (K : IntermediateField ℚ ℂ) (p : Ideal (MvPolynomial (Fin n) ℂ)), CubicSplittingHeightData A B ν n →
    complex_intermediate_field_bound D K → n ≤ δ → 2 ≤ δ → is_bounded_polynomial_ideal K δ p → subgroup_growth_condition K ((valuation_bound_of_not_integral ν A B D n)^[n + 2] δ) p

structure MatrixImplicationChain : Prop where
  rel : siegel_family_number_field_valuation_condition
  lift : normalized_weight_valuation_condition
  finite_extension_of_valuation : siegel_family_number_field_valuation_condition → normalized_weight_valuation_condition → admissible_growth
  exists_glued_residue_data : dedekind_ideal_property
  emb : dedekind_ideal_property → valuation_extension_assumption
  finite_extension_of_polynomial : dedekind_ideal_property → admissible_growth → bounded_derivation_specialization
  exists_unique_power_series_lift : intermediate_field_ideal_condition_2
  rat : intermediate_field_ideal_condition_2 → theta_valuation_condition
  log : valuation_extension_assumption → even_theta_relations_compatibility → polynomial_relation_condition_18
  phi : even_theta_relations_compatibility
  wz : bounded_derivation_specialization → theta_valuation_condition → polynomial_relation_condition_18 → even_theta_relations_compatibility → tripotent_analytic_subfield_condition
  exists_iterate_stable_prime_subset : tripotent_analytic_subfield_condition → even_theta_relations_compatibility → nat_function_growth_condition_3
  fork : siegel_family_number_field_valuation_condition → normalized_weight_valuation_condition → prime_ideal_cover_by_polynomial_conditions
  algebraic_relation_of_cofinite_specializations : LinearApproximation.alg_of_size_of_invariant_siegel_quot → LinearApproximation.independent_multiples_small_span_bound → piecewise_vanishing_card_bound
  low : LinearApproximation.alg_of_size_of_invariant_siegel_quot → LinearApproximation.intermediate_field_valuation_condition → prime_ideal_cover_by_polynomial_conditions → polynomial_identity_condition_5
  lie_102 : LinearApproximation.alg_of_size_of_invariant_siegel_quot → piecewise_vanishing_card_bound → polynomial_identity_condition_5 → tripotent_extension_condition
  exists_uniform_valuation_bound_of_is_algebraic : LinearApproximation.alg_of_size_of_invariant_siegel_quot → ContinuousDifferentiability_1.K.polynomial_matrix_identity_and_normalization → tripotent_extension_condition → auxiliary_coefficient_polynomial
  fin : complex_family_condition
  acc : valuation_extension_assumption → theta_valuation_condition → even_theta_relations_compatibility → complex_family_condition → aeval_zero_transfer_to_complex_coordinates
  mul_106 : mobius_matrix_entry_bound → bounded_complex_self_relation → projective_image_homogenization_principle
  scaled_product_le_scaled_sq : projective_image_homogenization_principle → aeval_zero_transfer_to_complex_coordinates → tripotent_analytic_subfield_condition → even_theta_relations_compatibility → Core True
  shifted_commutator_sandwich_eq_zero : Core True → Core False
  def_101 : Core False → finite_witnesses_for_derivation_defect_drop
  tree : prime_ideal_cover_by_polynomial_conditions → uniform_ideal_degree_control
  trace_pairing_centralizer : bounded_complex_self_relation → non_cm_polynomial_relation_index_bound
  top : uniform_ideal_degree_control → finite_witnesses_for_derivation_defect_drop → even_theta_relations_compatibility → non_cm_polynomial_relation_index_bound → analytic_subfield_hypothesis_1
  num : auxiliary_coefficient_polynomial → analytic_subfield_hypothesis_1 → characteristic_locus_subgroup_growth

theorem arithmetic_growth_of_auxiliary_bounds (l : MatrixImplicationChain) : nat_function_growth_condition_3 ∧ (LinearApproximation.alg_of_size_of_invariant_siegel_quot → LinearApproximation.independent_multiples_small_span_bound → LinearApproximation.intermediate_field_valuation_condition → ContinuousDifferentiability_1.K.polynomial_matrix_identity_and_normalization → mobius_matrix_entry_bound → bounded_complex_self_relation → auxiliary_coefficient_polynomial ∧ characteristic_locus_subgroup_growth) :=
  have e := l.emb l.exists_glued_residue_data
  have r := l.rat l.exists_unique_power_series_lift
  have w := l.wz (l.finite_extension_of_polynomial l.exists_glued_residue_data (l.finite_extension_of_valuation l.rel l.lift)) r (l.log e l.phi) l.phi
  have f := l.fork l.rel l.lift
  ⟨l.exists_iterate_stable_prime_subset w l.phi, fun al weierstrass_invariants_and_torsion_mem hy eval_complexity_bound h7 lo =>
    have p := l.exists_uniform_valuation_bound_of_is_algebraic al eval_complexity_bound (l.lie_102 al (l.algebraic_relation_of_cofinite_specializations al weierstrass_invariants_and_torsion_mem) (l.low al hy f))
    ⟨p, l.num p (l.top (l.tree f) (l.def_101 (l.shifted_commutator_sandwich_eq_zero (l.scaled_product_le_scaled_sq (l.mul_106 h7 lo) (l.acc e r l.phi l.fin) w l.phi))) l.phi (l.trace_pairing_centralizer lo))⟩⟩

end

end AnalyticFieldExtensions_2
