module
public import P.ProjectivePolynomialCondition_M73533
public import P.CompactChartDensityGluing_M08593
public import P.CommonFormallyEtaleHypersurfaceChart_M67441

@[expose] public section

noncomputable section
namespace w_arith.arithmetic_scheme_condition_1
open Module MvPolynomial Filter Height Real
open w_arith.V (FieldValuedPoint)
open w_arith.V.weighted_order_bound (NumberFieldLimitModel rational_place_norm subfield_degree_condition)

abbrev Place_1 : Type := Option Nat.Primes

def SublatticeShiftAndTailConditions (y : Place_1 → ℝ) (C : ℝ) : Prop := (Function.support y).Finite ∧ ∑ᶠ w, |y w| ≤ C ∧
  ∑ᶠ (q : Nat.Primes) (_ : y (some q) ≠ 0), log (q : ℕ) ≤ C
def number_field_family_height_1 {r t : ℕ} (y : Fin t → Place_1 → ℝ) (B : Fin r → Fin t → ℚ) : ℝ := ∑ᶠ w, log (⨆ s : Fin r ↪ Fin t,
  rational_place_norm w (Matrix.of fun a e => B a (s e)).det * exp (-∑ e, y (s e) w))
def place_polynomial_value {t : ℕ} (y : Fin t → Place_1 → ℝ) (w : Place_1) (Λ : MvPolynomial (Fin t) ℚ) : ℝ :=
  ⨆ m : Λ.support, rational_place_norm w (Λ.coeff m) * exp (∑ b, m.1 b * y b w)
def point_family_bound {t : ℕ} (y : Fin t → Place_1 → ℝ) (E Ω : Submodule ℚ (Fin t → ℚ)) (T : ℕ) (H e : ℝ) : Prop :=
  ∀ T' ≤ T, ∀ Λ : Finset (Fin t) → MvPolynomial (Fin t) ℚ,
    (∀ s, (Λ s).IsHomogeneous T' ∧ (∀ m, logHeight₁ ((Λ s).coeff m) ≤ H) ∧ ∀ u ∈ Ω, eval u (Λ s) = eval u (Λ ∅)) →
    (∃ u ∈ E, eval u (Λ ∅) ≠ 0) → ∀ σ : Place_1 → Finset (Fin t), -(T' * e) ≤ ∑ᶠ w, log (place_polynomial_value y w (Λ (σ w)))
def place_subspace_approximation {t : ℕ} (y : Fin t → Place_1 → ℝ) (E Ω : Submodule ℚ (Fin t → ℚ)) (e : ℝ) : Prop :=
  ∃ (r : ℕ) (B : Fin r → Fin t → ℚ), LinearIndependent ℚ B ∧ E ≤ Submodule.span ℚ (Set.range B) ∧
    (∀ a, B a ∈ Ω) ∧ number_field_family_height_1 y B ≤ e
def LieWeightReduction : Prop := ∀ (t : ℕ) (C : ℝ), ∀ δ > (0 : ℝ), ∃ (T : ℕ) (H J₀ : ℝ), ∀ J ≥ J₀, ∀ ε ≥ (0 : ℝ),
  ∀ (y : Fin t → Place_1 → ℝ) (E : Submodule ℚ (Fin t → ℚ)) (G : Set (Fin t → ℚ)),
    (∀ b, SublatticeShiftAndTailConditions (y b) (C * J) ∧ ∑ᶠ w, y b w ≤ ε * J) → (∀ u ∈ G, ∀ b, logHeight₁ (u b) ≤ C * J) →
    E ≤ Submodule.span ℚ G → point_family_bound y E (Submodule.span ℚ G) T (H * J) (ε * J) →
      place_subspace_approximation y E (Submodule.span ℚ G) ((δ + 3 * t ^ 2 * ε) * J)

structure RationalUltrascale : Type 1 where
  U : Ultrafilter ℕ
  J : ℕ → ℝ
  tendsto : Tendsto J U atTop
  𝔸 : NumberFieldLimitModel U J fun _ => ℚ

def RationalUltrascale.point_lies_in_open (𝒮 : RationalUltrascale) {M : ℕ} (P : ℕ → Set (Fin (M + 1) → ℚ)) (x : Fin (M + 1) → 𝒮.𝔸.L) : Prop :=
  ∀ᶠ i in 𝒮.U, (fun a => 𝒮.𝔸.val i (x a)) ∈ P i

def RationalUltrascale.log_has_finite_support_of_finite_ne_one (𝒮 : RationalUltrascale) {γ : Type} [Fintype γ] (g : γ → 𝒮.𝔸.L) (V : Finset (γ → ℚ)) (i : ℕ) (w : Place_1) : ℝ :=
  ⨆ η : V, ∑ a, (η.1 a : ℝ) * log (rational_place_norm w (𝒮.𝔸.val i (g a)))

def integral_polynomial_condition_84 : Prop := ∀ (𝒮 : RationalUltrascale) (γ φ : Type) [Fintype γ] [Fintype φ] (g : γ → 𝒮.𝔸.L)
  (V : φ → Finset (γ → ℚ)) (C : ℕ), (∀ a, g a ≠ 0) →
  (∀ p : ℕ, p.Prime → C < p → ∃ (m : ℕ) (A : Fin m → MvPolynomial γ ℤ) (R : Fin m → φ → MvPolynomial γ ℤ),
    (∀ j, (A j).totalDegree ≤ C * p) ∧
    (∀ j c, ∀ ν ∈ (R j c).support, ∃ η ∈ convexHull ℚ (V c : Set (γ → ℚ)), ∀ a, |(ν a : ℚ) - p * η a| ≤ C) ∧
    ∀ (S : Type) [Field S] [IsAlgClosed S] [CharP S p] (z : FieldValuedPoint 𝒮.𝔸.L S), (∀ a, g a ∈ z.A ∧ (g a)⁻¹ ∈ z.A) →
      ∀ c, (∀ j c', aeval (fun a => z.val (g a)) (R j c - R j c') = 0) ∧
        aeval (fun a => z.val (g a)) (∑ j, A j * R j c) = 1) →
  ∀ ε > (0 : ℝ), ∀ᶠ i in 𝒮.U, ∀ σ : Place_1 → φ,
    -(ε * 𝒮.J i) ≤ ∑ᶠ w, 𝒮.log_has_finite_support_of_finite_ne_one g (V (σ w)) i w

structure System extends RationalUltrascale where
  M : ℕ
  q : ℕ
  β : ℕ
  P : ℕ → ℕ → Set (Fin (M + 1) → ℚ)
  f : Fin (M + 1) → MvPolynomial (Fin (M + 1)) 𝔸.L
  I : Ideal (MvPolynomial (Fin (M + 1)) 𝔸.L)
  pos : 1 ≤ M
  two_le : 2 ≤ q
  cone : ∀ j i, ∀ y ∈ P j i, y ≠ 0 ∧ logHeight y ≤ J i ∧ ∀ c : ℚ, c ≠ 0 → c • y ∈ P j i
  anti : ∀ j i, P (j + 1) i ⊆ P j i
  homogeneous : ∀ l, (f l).IsHomogeneous q
  der_100 : ∀ j x, toRationalUltrascale.point_lies_in_open (P (j + 1)) x → toRationalUltrascale.point_lies_in_open (P j) (lift f x)
  dense : ∀ j g, g ∈ I ↔ ∀ x, toRationalUltrascale.point_lies_in_open (P j) x → eval x g = 0
  prime : I.IsPrime
  normal : IsIntegrallyClosed (MvPolynomial (Fin (M + 1)) 𝔸.L ⧸ I)
  integral_solution_of_inverse_matrices : ∀ g ∈ I, g.IsHomogeneous 1 → g = 0
  local_ratio_and_ne_zero : ∀ a, X a ^ β ∈ I ⊔ Ideal.span (Set.range f)

namespace System
variable (𝒯 : System)
abbrev finite_coordinate_space : Type := Fin (𝒯.M + 1) → 𝒯.𝔸.L
abbrev Poly : Type := MvPolynomial (Fin (𝒯.M + 1)) 𝒯.𝔸.L
def DifferentialCoordinateSystem (S : Set 𝒯.𝔸.L) (x : 𝒯.finite_coordinate_space) : Prop := (∀ j, 𝒯.toRationalUltrascale.point_lies_in_open (𝒯.P j) x) ∧
  (∀ ε > (0 : ℝ), ∀ᶠ i in 𝒯.U, ∑ᶠ q : Nat.Primes, |log (⨆ a, rational_place_norm (some q) (𝒯.𝔸.val i (x a)))| ≤ ε * 𝒯.J i) ∧
  ∀ g : 𝒯.Poly, (∀ m, g.coeff m ∈ Subfield.closure S) → eval x g = 0 → g ∈ 𝒯.I
def coordinate_sequence_condition (S : Set 𝒯.𝔸.L) (x : ℕ → 𝒯.finite_coordinate_space) : Prop := ∀ b, 𝒯.DifferentialCoordinateSystem (S ∪ {y | ∃ b' < b, ∃ a, y = x b' a}) (x b)
def derivation_expansion_comparison (x : ℕ → 𝒯.finite_coordinate_space) (s : Fin (𝒯.M + 1) → ℕ) : 𝒯.𝔸.L := (Matrix.of fun a e => x (s a) e).det
def specialization_at_marked_point (i : ℕ) (Δ : 𝒯.Poly) (k : ℕ) (x : ℕ → 𝒯.finite_coordinate_space) (t : ℕ) : Submodule ℚ (Fin t → ℚ) := Submodule.span ℚ
  {u | ∃ m : Fin (𝒯.M + 1) →₀ ℕ, m.degree = k ∧ u = fun b : Fin t => 𝒯.𝔸.val i (eval (x b) (Δ * monomial m 1))}
def weighted_submodule_criterion (Q : ∀ t : ℕ, (ℕ → Fin t → Place_1 → ℝ) → (ℕ → Submodule ℚ (Fin t → ℚ)) →
    (ℕ → Submodule ℚ (Fin t → ℚ)) → ℝ → Prop) : Prop :=
  ∃ (Δ : 𝒯.Poly) (c : ℕ) (S : Set 𝒯.𝔸.L), Δ.IsHomogeneous c ∧ Δ ∉ 𝒯.I ∧ S.Countable ∧ ∀ x, 𝒯.coordinate_sequence_condition S x →
    ∃ C : ℕ → ℝ, ∀ ε > (0 : ℝ), ∃ v g : ℕ → ℕ → Place_1 → ℝ,
      (∀ b, ∀ᶠ i in 𝒯.U, SublatticeShiftAndTailConditions (v i b) (C b * 𝒯.J i) ∧ SublatticeShiftAndTailConditions (g i b) (C b * 𝒯.J i) ∧
        ∑ᶠ w, v i b w ≤ ε * 𝒯.J i ∧ ∑ᶠ w, g i b w ≤ ε * 𝒯.J i) ∧
      ∀ t k : ℕ, Q t (fun i b w => v i b w + k * g i b w) (fun i => 𝒯.specialization_at_marked_point i Δ k x t)
        (fun i => 𝒯.specialization_at_marked_point i 1 (k + c) x t) ((k + 1) * ε)
end System

def exists_derivation_adjustment_for_square_bounds : Prop := ∀ (𝒯 : System) (S : Set 𝒯.𝔸.L), S.Countable →
  (∀ P' : ℕ → Set (Fin (𝒯.M + 1) → ℚ), (∀ i, ∀ y ∈ P' i, ∀ c : ℚ, c ≠ 0 → c • y ∈ P' i) →
    (∀ j g, (∀ x, 𝒯.toRationalUltrascale.point_lies_in_open (fun i => 𝒯.P j i ∩ P' i) x → eval x g = 0) → g ∈ 𝒯.I) →
      ∃ x, 𝒯.DifferentialCoordinateSystem S x ∧ 𝒯.toRationalUltrascale.point_lies_in_open P' x) ∧
  ∀ x, 𝒯.DifferentialCoordinateSystem (S ∪ {y | ∃ l m, y = (𝒯.f l).coeff m}) x → ∃ c : 𝒯.𝔸.L, 𝒯.DifferentialCoordinateSystem S (c • lift 𝒯.f x)
def weighted_sum_condition : Prop := ∀ 𝒯 : System, 𝒯.weighted_submodule_criterion fun _ y E Ω e => ∀ (T : ℕ) (H : ℝ), ∀ᶠ i in 𝒯.U,
  point_family_bound (y i) (E i) (Ω i) T (H * 𝒯.J i) (e * 𝒯.J i)
def ultrafilter_bounded : Prop := ∀ 𝒯 : System, 𝒯.weighted_submodule_criterion fun t y E Ω e => ∀ᶠ i in 𝒯.U,
  place_subspace_approximation (y i) (E i) (Ω i) ((1 + 3 * t ^ 2) * e * 𝒯.J i)
def rational_exponent_condition : Prop := ∀ 𝒯 : System, ∃ S : Set 𝒯.𝔸.L, S.Countable ∧ ∀ x, 𝒯.coordinate_sequence_condition S x →
  ∀ s₁ s₂ s₃ s₄ : Fin (𝒯.M + 1) → ℕ,
    Finset.univ.val.map s₁ + Finset.univ.val.map s₂ = Finset.univ.val.map s₃ + Finset.univ.val.map s₄ →
      𝒯.𝔸.has_negligible_height (𝒯.derivation_expansion_comparison x s₁ * 𝒯.derivation_expansion_comparison x s₂ / (𝒯.derivation_expansion_comparison x s₃ * 𝒯.derivation_expansion_comparison x s₄))

def integral_polynomial_condition_29 : Prop := (w_arith.V.nat_predicate_condition fun _ => True) → integral_polynomial_condition_84
def polynomial_integrality_bound : Prop := LieWeightReduction → weighted_sum_condition → ultrafilter_bounded
def ring_structure_condition : Prop := ultrafilter_bounded → rational_exponent_condition
def index_block_hypothesis_1 : Prop := subfield_degree_condition → exists_derivation_adjustment_for_square_bounds → rational_exponent_condition → number_field_condition_at_degree 1

end w_arith.arithmetic_scheme_condition_1
