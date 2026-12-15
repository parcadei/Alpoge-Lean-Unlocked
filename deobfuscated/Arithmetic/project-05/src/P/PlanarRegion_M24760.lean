module
public import P.PlanarSetCondition_M77892

@[expose] public section

noncomputable section

namespace Corollaries_1.IntegralPolynomialModules

open NumberField IsDedekindDomain Module Polynomial AbcStatement_1

def number_field_pair_height_1 {F : Type} [Field F] [NumberField F] (p q : Finset F) (z w : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : 1 < v.valuation F z ∨ 1 < v.valuation F w ∨
      (∃ a ∈ p, v.valuation F (z - a) < 1) ∨ ∃ b ∈ q, v.valuation F (w - b) < 1),
    Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def exceptional_polynomial_height_bound (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ p q : Finset F, ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin 2) F) (C : ℝ), G ≠ 0 ∧
    ∀ z w : F, z ∉ p → w ∉ q → MvPolynomial.eval ![z, w] G ≠ 0 →
      ((p.card : ℝ) - 1 - ε) * ht z + ((q.card : ℝ) - 1 - ε) * ht w ≤
        number_field_pair_height_1 p q z w + C

def number_field_ideal_bound_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = 2 → exceptional_polynomial_height_bound F

def global_sieve_condition : Prop :=
  ∀ P : Fin 4 → ℚ × ℚ, Function.Injective P → ∃ Q : MvPolynomial (Fin 2) ℚ, Q ≠ 0 ∧
    ∀ x y : ℚ, (∀ i, ∃ t : ℚ, (x - (P i).1) ^ 2 + (y - (P i).2) ^ 2 = t ^ 2) →
      MvPolynomial.eval ![x, y] Q = 0

def rational_quadruple_condition (P : Fin 4 → ℚ × ℚ) : Prop :=
  ∃ i j k : Fin 4, ((P j).1 - (P i).1) * ((P k).2 - (P i).2) -
    ((P j).2 - (P i).2) * ((P k).1 - (P i).1) ≠ 0

def rational_distance_locus_polynomial_vanishing : Prop :=
  ∀ P : Fin 4 → ℚ × ℚ, Function.Injective P → rational_quadruple_condition P →
    ∃ Q : MvPolynomial (Fin 2) ℝ, Q ≠ 0 ∧ ∀ x y : ℝ,
      (∀ i, ∃ t : ℚ, (x - (P i).1) ^ 2 + (y - (P i).2) ^ 2 = (t : ℝ) ^ 2) →
        MvPolynomial.eval ![x, y] Q = 0

def uniform_sieve_condition : Prop :=
  ∃ Q : MvPolynomial (Fin 2) ℝ, Q ≠ 0 ∧ ∀ x y : ℝ,
    (∃ t : ℚ, x ^ 2 + y ^ 2 = (t : ℝ) ^ 2) → (∃ t : ℚ, (x - 1) ^ 2 + y ^ 2 = (t : ℝ) ^ 2) →
      (∃ t : ℚ, x ^ 2 + (y - 1) ^ 2 = (t : ℝ) ^ 2) →
        (∃ t : ℚ, (x - 1) ^ 2 + (y - 1) ^ 2 = (t : ℝ) ^ 2) → MvPolynomial.eval ![x, y] Q = 0

def planar_region (a b c : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := {p | a * p 0 + b * p 1 = c}

def local_sieve_condition : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), planar_set_condition_1 S → ∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) →
    (S ∩ planar_region a b c).Infinite → (S \ planar_region a b c).encard ≤ 4

def ideal_sieve_condition : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), planar_set_condition_1 S →
    ∀ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r → (S ∩ Metric.sphere c r).Infinite →
      (S \ Metric.sphere c r).encard ≤ 4

def large_prime_tail_condition : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), planar_set_condition_1 S → S.Infinite →
    (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ (S ∩ planar_region a b c).Infinite) ∨
      ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r ∧ (S ∩ Metric.sphere c r).Infinite

def line_or_circle_with_at_most_four_exceptions : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), planar_set_condition_1 S → S.Infinite →
    (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ (S \ planar_region a b c).encard ≤ 4) ∨
      ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r ∧ (S \ Metric.sphere c r).encard ≤ 4

def dedekind_field_hypothesis_8 : Prop := number_field_ideal_bound_condition → global_sieve_condition

def dedekind_field_condition_holds_2 : Prop := number_field_ideal_bound_condition → rational_distance_locus_polynomial_vanishing

def dedekind_field_property_1 : Prop := number_field_ideal_bound_condition → uniform_sieve_condition

def dedekind_field_criterion_1 : Prop := differential_exactness_dedekind_property → local_sieve_condition

def dedekind_field_hypothesis_3 : Prop := differential_exactness_dedekind_property → ideal_sieve_condition

def dedekind_field_relation : Prop := large_prime_tail_condition → differential_exactness_dedekind_property → line_or_circle_with_at_most_four_exceptions

end Corollaries_1.IntegralPolynomialModules
