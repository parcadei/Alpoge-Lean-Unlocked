module
public import P.DedekindValuationCondition_M55864

@[expose] public section

noncomputable section

namespace w_arith.number_field_dedekind_domain_condition

open AbcStatement_1 w_arith.uniform_boundedness_of_preperiodic_points IsDedekindDomain NumberField Real Module Height

def dedekind_ideal_condition_9 : Prop :=
  ∀ (d : ℕ) (ε : ℝ), 0 < ε → ∃ (G : MvPolynomial (Fin 4) ℤ) (e : ℕ) (C : ℝ), G.IsHomogeneous e ∧
    ¬ (∑ i, MvPolynomial.X i) ∣ G ∧ ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ t : Fin 4 → F, Function.Injective t → MvPolynomial.aeval t G ≠ 0 →
        logHeight (permuted_quartic_term t) ≤ pair_family_height_1 (five_point_configuration t) + ε * pair_family_height (five_point_configuration t) +
          log |(discr F : ℝ)| + C

def dedekind_arithmetic_condition_33 : Prop := weierstrass_integrality_condition_4 → dedekind_ideal_condition_9

def homogeneous_nonvanishing_transfer : Prop :=
  ∀ (G : MvPolynomial (Fin 4) ℤ) (e : ℕ), G.IsHomogeneous e → ¬ (∑ i, MvPolynomial.X i) ∣ G →
    ∃ G' : MvPolynomial (Fin 3) ℤ, G' ≠ 0 ∧ G'.IsWeightedHomogeneous ![2, 3, 4] (24 * e) ∧
      ∀ (K : Type) [Field K] (a x y : K) (t : Fin 4 → K), four_coordinate_relation_1 a x y t →
        MvPolynomial.aeval ![x, y, a] G' ≠ 0 → MvPolynomial.aeval t G ≠ 0

def dedekind_prime_condition : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F),
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + a * x + b → four_coordinate_relation_1 (a : F) x y t →
      Function.Injective t ∧
      pair_family_height_1 (five_point_configuration t) ≤ (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
        (_ : v.valuation F (((2 * (4 * a ^ 3 + 27 * b ^ 2)).natAbs : ℕ) : F) < 1),
          log (Ideal.absNorm v.asIdeal)) ∧
      pair_family_height (five_point_configuration t) ≤
        C * finrank ℚ F * log (max (max |(x : ℝ)| 2) (max |(a : ℝ)| |(b : ℝ)|))

def dedekind_prime_of_valuation_condition : Prop := dedekind_valuation_condition_4 → dedekind_prime_condition

end w_arith.number_field_dedekind_domain_condition
