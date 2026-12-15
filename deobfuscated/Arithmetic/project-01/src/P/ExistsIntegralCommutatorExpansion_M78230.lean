import Mathlib
import P.SmoothHomogeneousPresentation_M77948
import P.BoundedCoefficientFamily_M44476
import P.NumberFieldCoordinateConditions_M83901
import P.ExistsNonzeroMinorAndLargerVanish_M83831

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_1.S

noncomputable section

def exists_integral_commutator_expansion {R : Type} [CommRing R] (p q : Fin 3 → R) : Fin 3 → R :=
  ![p 0 * q 1 - p 1 * q 0, 2 * (p 0 * q 2 - p 2 * q 0), p 1 * q 2 - p 2 * q 1]

def combine_triples {R ι : Type} [CommRing R] (u v : ι → Fin 3 → R) : ι → Fin 3 → R :=
  fun i => exists_integral_commutator_expansion (u i) (v i)

def coordinate_matrix_2 {R : Type} [CommRing R] (p : Fin 3 → R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun j m => exists_integral_commutator_expansion p (Pi.single m 1) j

def omega {C K : Type} [Field C] [Field K] [CharZero K] [Algebra C K] (t l s r : K)
    (δ : Derivation C K K) : Fin 3 → K :=
  ![(δ t - residue_matrix_condition_6.a l * s * δ l) - (δ s + 2 * residue_matrix_condition_6.a l * r * s * δ l) / s * t +
      (-(δ r + (1 / 2 + residue_matrix_condition_6.a l * r ^ 2) * δ l) / s) * t ^ 2,
    (δ s + 2 * residue_matrix_condition_6.a l * r * s * δ l) / s - 2 * (-(δ r + (1 / 2 + residue_matrix_condition_6.a l * r ^ 2) * δ l) / s) * t,
    -(δ r + (1 / 2 + residue_matrix_condition_6.a l * r ^ 2) * δ l) / s]

def derivation_triples {C K ι : Type} [Field C] [Field K] [CharZero K] [Algebra C K] (t l s r : ι → K)
    (δ : Derivation C K K) : ι → Fin 3 → K :=
  fun i => omega (t i) (l i) (s i) (r i) δ

def triple_coordinate_subspace (C : Type) {K ι : Type} [Field C] [Field K] [CharZero K] [Algebra C K]
    (t l s r : ι → K) : Submodule K (ι → Fin 3 → K) :=
  Submodule.span K (Set.range (derivation_triples (C := C) t l s r))

def exists_map_of_aeval_eq_zero_iff (C K ι : Type) [Field C] [Field K] [Algebra C K] : (ι → Fin 3 → C) →ₗ[C] (ι → Fin 3 → K) :=
  ((Algebra.linearMap C K).compLeft (Fin 3)).compLeft ι

def linear_relation_space (C : Type) {K ι : Type} [Field C] [Field K] [CharZero K] [Algebra C K]
    (t l s r : ι → K) : Submodule C (ι → Fin 3 → C) :=
  ((triple_coordinate_subspace C t l s r).restrictScalars C).comap (exists_map_of_aeval_eq_zero_iff C K ι)

def ternary_parameter_matrix {K : Type} [Field K] (t s r : K) : Matrix (Fin 3) (Fin 3) K :=
  !![1 / s, t / s, t ^ 2 / s;
     r / s, r * t / s + 1 / 2, r * t ^ 2 / s + t;
     r ^ 2 / s, r ^ 2 * t / s + r, r ^ 2 * t ^ 2 / s + 2 * r * t + s]

def ternary_coordinate_transform {K : Type} [Field K] (t s r : K) (q : Fin 3 → K) : Fin 3 → K := (ternary_parameter_matrix t s r).mulVec q

def field_pair_expression {F : Type} [Field F] (e0 e1 : F) : F := 1 / (e1 - e0)

def ternary_scalar {F : Type} [Field F] (e0 e1 e2 : F) : F := field_pair_expression e0 e1 * (e2 - e0)

def field_parameter_expression {F : Type} [Field F] (P e0 e1 e2 : F) : F := field_pair_expression e0 e1 * P - (2 * ternary_scalar e0 e1 e2 - 1) / 3

def symmetric_lift_of_box {F : Type} [Field F] (l : F) : F := 256 * (l ^ 2 - l + 1) ^ 3 / (l ^ 2 * (l - 1) ^ 2)

def derivation_stable {C F : Type} [Field C] [Field F] [Algebra C F] (D : Derivation C F F)
    (L : IntermediateField C F) (lam : F →ₗ[L] L) : Derivation C L L :=
  lam.compDer (D.compAlgebraMap L)

structure Std (C K : Type) [Field C] [Field K] [CharZero K] [Algebra C K] (ι : Type)
    (t l s r : ι → K) (LieDirectSumDecomposition : Set (Derivation C K K)) : Prop where
  section_ne_zero_of_interpolation : ∀ i, s i ≠ 0
  coeff_ne_zero_1 : ∀ i, l i ≠ 0
  coeff_ne_one : ∀ i, l i ≠ 1
  transcendental_family : ∀ i, Transcendental C (t i)
  transcendental_coord : ∀ i, Transcendental C (l i)
  fg : (⊤ : IntermediateField C K).FG
  exists_polynomial_relations_of_integral : ∀ D ∈ LieDirectSumDecomposition, ∀ i, D (t i) = residue_matrix_condition_6.a (l i) * s i * D (l i) ∧
    D (s i) = -2 * residue_matrix_condition_6.a (l i) * r i * s i * D (l i) ∧
    D (r i) = -(1 / 2 + residue_matrix_condition_6.a (l i) * r i ^ 2) * D (l i)
  ne : ∃ D ∈ LieDirectSumDecomposition, D ≠ 0
  ker : ∀ f : K, (∀ D ∈ LieDirectSumDecomposition, D f = 0) → ∃ c : C, algebraMap C K c = f

def intermediate_field_polynomial_condition_80 : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (A B : Set F), exi_111 C (A ∪ B) ≤ exi_111 C A + exi_111 C B

def exists_valuation_exponent_multiple : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (A B : Set F),
    (∀ a ∈ A, IsAlgebraic (IntermediateField.adjoin C B) a) → exi_111 C (A ∪ B) = exi_111 C B

def algebraic_matroid_rank_union_adjoin : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (A B : Set F),
    exi_111 C (A ∪ B) = exi_111 C B + exi_111 (IntermediateField.adjoin C B) A

def subfield_polynomial_condition_1 : Prop :=
  ∀ (C C' F : Type) [Field C] [Field C'] [Field F] [Algebra C C'] [Algebra C' F] [Algebra C F]
    [IsScalarTower C C' F] (A : Set F), exi_111 C' A ≤ exi_111 C A

def intermediate_field_polynomial_condition_41 : Prop :=
  ∀ (C F F' : Type) [Field C] [Field F] [Field F'] [Algebra C F] [Algebra C F'] (ι : Type)
    (x : ι → F) (y : ι → F'),
    (∀ p : MvPolynomial ι C, MvPolynomial.aeval x p = 0 ↔ MvPolynomial.aeval y p = 0) →
      ∀ S : Set ι, exi_111 C (x '' S) = exi_111 C (y '' S)

def intermediate_field_polynomial_condition_55 : Prop :=
  ∀ (n : ℕ) (q : Ideal (MvPolynomial (Fin n) ℂ)) [q.IsPrime],
    ((polynomial_ideal_complexity q : ℕ) : ℕ∞) = exi_111 ℂ (Set.range fun i : Fin n =>
      algebraMap (MvPolynomial (Fin n) ℂ ⧸ q) (FractionRing (MvPolynomial (Fin n) ℂ ⧸ q))
        (Ideal.Quotient.mk q (MvPolynomial.X i)))

def intermediate_field_polynomial_bound_4 : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [CharZero K] [Algebra K F], (⊤ : IntermediateField K F).FG →
    ∀ y : F, Transcendental K y → ∃ δ : Derivation K F F, δ y = 1

def subfield_polynomial_relation : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [CharZero K] [Algebra K F] (δ : Derivation K F F) (y : F),
    IsAlgebraic K y → δ y = 0

def intermediate_polynomial_condition_6 : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [CharZero K] [Algebra K F], (⊤ : IntermediateField K F).FG →
    Module.Finite F (Derivation K F F) ∧
      (Module.finrank F (Derivation K F F) : ℕ∞) ≤ exi_111 K (Set.univ : Set F)

def subfield_polynomial_generation : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (δ : Derivation C F F) (S : Set F),
    (∀ y ∈ S, δ y ∈ IntermediateField.adjoin C S) →
      ∃ δ' : Derivation C (IntermediateField.adjoin C S) (IntermediateField.adjoin C S),
        ∀ f : IntermediateField.adjoin C S, (δ' f : F) = δ f

def subfield_polynomial_descent : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [CharZero F] [Algebra C F] (δ : Derivation C F F)
    (L : IntermediateField C F), (∀ f ∈ L, δ f ∈ L) →
      ∀ y : F, IsAlgebraic L y → δ y ∈ IntermediateField.adjoin L {y}

def intermediate_polynomial_extension_1 : Prop :=
  ∀ (C F F' : Type) [Field C] [Field F] [Field F'] [IsAlgClosed C] [CharZero C] [Algebra C F]
    [Algebra C F'] [Algebra F F'] [IsScalarTower C F F'] [FiniteDimensional F F']
    (D : Derivation C F F), (∀ f : F, D f = 0 → ∃ c : C, algebraMap C F c = f) →
      ∃ D' : Derivation C F' F', (∀ f : F, D' (algebraMap F F' f) = algebraMap F F' (D f)) ∧
        ∀ f' : F', D' f' = 0 → ∃ c : C, algebraMap C F' c = f'

def intermediate_field_derivation_condition_2 : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [CharZero F] [Algebra C F] (D : Derivation C F F)
    (t P Q R e : F), Q ^ 3 ≠ R ^ 2 → D P = D t * (P ^ 2 - Q) → D Q = D t * (4 * (P * Q - R)) →
      D R = D t * (6 * (P * R - Q ^ 2)) → e ^ 3 - 3 * Q * e + 2 * R = 0 →
        D e = D t * (2 * P * e + 2 * e ^ 2 - 4 * Q)

def finite_field_family_condition_4 : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [CharZero F] [Algebra C F] (D : Derivation C F F)
    (t P Q R e0 e1 e2 : F), Q ^ 3 ≠ R ^ 2 → D P = D t * (P ^ 2 - Q) →
      D Q = D t * (4 * (P * Q - R)) → D R = D t * (6 * (P * R - Q ^ 2)) →
      e0 ^ 3 - 3 * Q * e0 + 2 * R = 0 → e1 ^ 3 - 3 * Q * e1 + 2 * R = 0 →
      e2 ^ 3 - 3 * Q * e2 + 2 * R = 0 → e0 ≠ e1 → e0 ≠ e2 → e1 ≠ e2 →
        field_pair_expression e0 e1 ≠ 0 ∧ ternary_scalar e0 e1 e2 ≠ 0 ∧ ternary_scalar e0 e1 e2 ≠ 1 ∧
        D t = residue_matrix_condition_6.a (ternary_scalar e0 e1 e2) * field_pair_expression e0 e1 * D (ternary_scalar e0 e1 e2) ∧
        D (field_pair_expression e0 e1) =
          -2 * residue_matrix_condition_6.a (ternary_scalar e0 e1 e2) * field_parameter_expression P e0 e1 e2 * field_pair_expression e0 e1 * D (ternary_scalar e0 e1 e2) ∧
        D (field_parameter_expression P e0 e1 e2) =
          -(1 / 2 + residue_matrix_condition_6.a (ternary_scalar e0 e1 e2) * field_parameter_expression P e0 e1 e2 ^ 2) * D (ternary_scalar e0 e1 e2) ∧
        1728 * Q ^ 3 / (Q ^ 3 - R ^ 2) = symmetric_lift_of_box (ternary_scalar e0 e1 e2)

def intermediate_field_lift_condition_1 : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [CharZero F] [Algebra C F] (ι : Type) [Fintype ι]
    (t l s r x : ι → F), (∀ i, l i ≠ 0) → (∀ i, l i ≠ 1) → (∀ i, x i = symmetric_lift_of_box (l i)) →
      exi_111 C (Set.range t ∪ Set.range l ∪ Set.range s ∪ Set.range r) ≤
        exi_111 C (Set.range t) + exi_111 C (Set.range x) + 2 * (Fintype.card ι : ℕ∞)

def field_algebra_condition_8 : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (D : Derivation C F F),
    (∀ f : F, D f = 0 → ∃ c : C, algebraMap C F c = f) → ∀ L : IntermediateField C F,
      (∃ f ∈ L, D f ≠ 0) →
        (∃ lam : F →ₗ[L] L, derivation_stable D L lam ≠ 0) ∧
          ∀ f : L, (∀ lam : F →ₗ[L] L, derivation_stable D L lam f = 0) → ∃ c : C, algebraMap C L c = f

def intermediate_field_polynomial_condition_7 : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] [IsAlgClosed C] [CharZero C]
    (D : Derivation C F F), (∀ f : F, D f = 0 → ∃ c : C, algebraMap C F c = f) →
    ∀ (ι : Type) [Fintype ι] [Nonempty ι] (t P Q R : ι → F),
      (∀ i, D (t i) ≠ 0) → (∀ i, Q i ^ 3 ≠ R i ^ 2) →
      (∀ i, D (P i) = D (t i) * (P i ^ 2 - Q i) ∧ D (Q i) = D (t i) * (4 * (P i * Q i - R i)) ∧
        D (R i) = D (t i) * (6 * (P i * R i - Q i ^ 2))) →
      ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : Algebra C K) (t' l s r : ι → K)
        (LieDirectSumDecomposition : Set (Derivation C K K)),
        Std C K ι t' l s r LieDirectSumDecomposition ∧
        exi_111 C (Set.univ : Set K) ≤
          exi_111 C (Set.range t) + exi_111 C (Set.range (coordinate_combination Q R)) + 2 * (Fintype.card ι : ℕ∞) ∧
        (∀ i k : ι, exi_111 C ({t' i, t' k} : Set K) = exi_111 C ({t i, t k} : Set F)) ∧
        (∀ i k : ι, exi_111 C ({coordinate_combination Q R i, coordinate_combination Q R k} : Set F) ≤ exi_111 C ({l i, l k} : Set K))

def intermediate_field_polynomial_condition_14 : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero K] [Algebra C K] (t l s r : K)
    (δ : Derivation C K K), s ≠ 0 → δ t = residue_matrix_condition_6.a l * s * δ l →
      δ s = -2 * residue_matrix_condition_6.a l * r * s * δ l → δ r = -(1 / 2 + residue_matrix_condition_6.a l * r ^ 2) * δ l →
        omega t l s r δ = 0

def intermediate_polynomial_condition_8 : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero K] [Algebra C K] (t l s r : K)
    (δ δ' : Derivation C K K), s ≠ 0 → l ≠ 0 → l ≠ 1 →
      omega t l s r ⁅δ, δ'⁆ = (fun j => δ (omega t l s r δ' j)) - (fun j => δ' (omega t l s r δ j)) +
        exists_integral_commutator_expansion (omega t l s r δ) (omega t l s r δ')

def ternary_matrix_det_eq_half : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (t s r : K), s ≠ 0 → (ternary_parameter_matrix t s r).det = 1 / 2

def ternary_transform_quadratic_vector : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (t s r : K), s ≠ 0 → ternary_coordinate_transform t s r ![t ^ 2, -2 * t, 1] = ![0, 0, s]

def field_polynomial_condition : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero K] [Algebra C K] (t l s r : K)
    (δ : Derivation C K K), s ≠ 0 → l ≠ 0 → l ≠ 1 →
      (ternary_parameter_matrix t s r).map δ = δ l • (residue_matrix_condition_6.M.parameter_matrix_3 l * ternary_parameter_matrix t s r) + ternary_parameter_matrix t s r * coordinate_matrix_2 (omega t l s r δ)

def subfield_polynomial_condition_3 : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero K] [Algebra C K] (t l s r : K) (f : K)
    (δ δ' : Derivation C K K), omega t l s r (f • δ + δ') = f • omega t l s r δ + omega t l s r δ'

def intermediate_field_polynomial_condition_79 : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero C] [IsAlgClosed C] [CharZero K] [Algebra C K]
    (ι : Type) [Fintype ι] (t l s r : ι → K) (LieDirectSumDecomposition : Set (Derivation C K K)),
    Std C K ι t l s r LieDirectSumDecomposition → exi_111 C (Set.univ : Set K) ≤ 3 * (Fintype.card ι : ℕ∞) →
      triple_coordinate_subspace C t l s r ≠ ⊤

def field_polynomial_descent_condition : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero C] [IsAlgClosed C] [CharZero K] [Algebra C K]
    (ι : Type) [Fintype ι] (t l s r : ι → K) (LieDirectSumDecomposition : Set (Derivation C K K)),
    Std C K ι t l s r LieDirectSumDecomposition →
      triple_coordinate_subspace C t l s r = Submodule.span K (exists_map_of_aeval_eq_zero_iff C K ι '' (linear_relation_space C t l s r : Set (ι → Fin 3 → C)))

def intermediate_field_relation_condition_7 : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero C] [IsAlgClosed C] [CharZero K] [Algebra C K]
    (ι : Type) [Fintype ι] (t l s r : ι → K) (LieDirectSumDecomposition : Set (Derivation C K K)),
    Std C K ι t l s r LieDirectSumDecomposition → ∀ u ∈ linear_relation_space C t l s r, ∀ v ∈ linear_relation_space C t l s r, combine_triples u v ∈ linear_relation_space C t l s r

def field_polynomial_lift_condition : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero C] [IsAlgClosed C] [CharZero K] [Algebra C K]
    (ι : Type) [Fintype ι] (t l s r : ι → K) (LieDirectSumDecomposition : Set (Derivation C K K)),
    Std C K ι t l s r LieDirectSumDecomposition → exi_111 C (Set.univ : Set K) ≤ 3 * (Fintype.card ι : ℕ∞) →
      linear_relation_space C t l s r ≠ ⊤

def obs_100 : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero C] [IsAlgClosed C] [CharZero K] [Algebra C K]
    (ι : Type) [Fintype ι] (t l s r : ι → K) (LieDirectSumDecomposition : Set (Derivation C K K)),
    Std C K ι t l s r LieDirectSumDecomposition →
    triple_coordinate_subspace C t l s r = Submodule.span K (exists_map_of_aeval_eq_zero_iff C K ι '' (linear_relation_space C t l s r : Set (ι → Fin 3 → C))) →
      ∀ (i : ι) (q : Fin 3 → C), ∃ h ∈ linear_relation_space C t l s r, h i = q

def DominatesAckermann : Prop :=
  ∀ (C : Type) [Field C] [CharZero C] (ι : Type) [Fintype ι] (h : Submodule C (ι → Fin 3 → C)),
    (∀ u ∈ h, ∀ v ∈ h, combine_triples u v ∈ h) → h ≠ ⊤ → (∀ (i : ι) (q : Fin 3 → C), ∃ u ∈ h, u i = q) →
      ∃ i k : ι, i ≠ k ∧ ∃ θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C),
        (∀ p q, θ (exists_integral_commutator_expansion p q) = exists_integral_commutator_expansion (θ p) (θ q)) ∧ ∀ u ∈ h, u k = θ (u i)

def LieComparisonWitness : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero C] [IsAlgClosed C] [CharZero K] [Algebra C K]
    (ι : Type) [Fintype ι] (t l s r : ι → K) (LieDirectSumDecomposition : Set (Derivation C K K)),
    Std C K ι t l s r LieDirectSumDecomposition →
    triple_coordinate_subspace C t l s r = Submodule.span K (exists_map_of_aeval_eq_zero_iff C K ι '' (linear_relation_space C t l s r : Set (ι → Fin 3 → C))) →
      ∀ i k : ι, i ≠ k → ∀ θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C),
        (∀ p q, θ (exists_integral_commutator_expansion p q) = exists_integral_commutator_expansion (θ p) (θ q)) → (∀ u ∈ linear_relation_space C t l s r, u k = θ (u i)) →
          exi_111 C ({t i, t k} : Set K) ≤ 1 ∧ exi_111 C ({l i, l k} : Set K) ≤ 1

def analytic_image_condition_3 : Prop :=
  intermediate_field_polynomial_condition_80 → exists_valuation_exponent_multiple → algebraic_matroid_rank_union_adjoin → subfield_polynomial_condition_1 → intermediate_field_polynomial_condition_41 → intermediate_field_polynomial_condition_55 → intermediate_field_polynomial_bound_4 → subfield_polynomial_relation → intermediate_polynomial_condition_6 → subfield_polynomial_generation → subfield_polynomial_descent → intermediate_polynomial_extension_1 →
    intermediate_field_derivation_condition_2 → finite_field_family_condition_4 → intermediate_field_lift_condition_1 → field_algebra_condition_8 → intermediate_field_polynomial_condition_7 → intermediate_field_polynomial_condition_14 → intermediate_polynomial_condition_8 → ternary_matrix_det_eq_half → ternary_transform_quadratic_vector → field_polynomial_condition → subfield_polynomial_condition_3 →
      intermediate_field_polynomial_condition_79 → field_polynomial_descent_condition → intermediate_field_relation_condition_7 → field_polynomial_lift_condition → obs_100 → DominatesAckermann → LieComparisonWitness → AnalyticFieldExtensions_1.analytic_polynomial_condition_local

theorem commutator_expansion_eq (p q : Fin 3 → ℚ) : exists_integral_commutator_expansion p q = EllipticFunctionArithmetic.I.exists_integral_commutator_expansion p q := rfl

theorem commutator_expansion_basis : exists_integral_commutator_expansion (![1, 0, 0] : Fin 3 → ℚ) ![0, 1, 0] = ![1, 0, 0] ∧
    exists_integral_commutator_expansion (![1, 0, 0] : Fin 3 → ℚ) ![0, 0, 1] = ![0, 2, 0] ∧
    exists_integral_commutator_expansion (![0, 1, 0] : Fin 3 → ℚ) ![0, 0, 1] = ![0, 0, 1] := by
  refine ⟨?_, ?_, ?_⟩ <;> ext j <;> fin_cases j <;> simp [exists_integral_commutator_expansion]

example : Prop := residue_matrix_condition_6.M.lie_word_functionals ∧ residue_matrix_condition_6.M.lie_word_functional_list ∧ residue_matrix_condition_6.G.exists_unique_derivation_on_localization ∧ residue_matrix_condition_6.G.valuation_height_condition_5

end

end AnalyticFieldExtensions_1.S
