module
public import P.NumberFieldHeightCondition_M18555
public import P.HomogeneousFamilyGrowthBound_M37195

@[expose] public section

noncomputable section

namespace w_arith.number_field_dedekind_domain_condition.ExplicitInequalities_1

open AbcStatement_1 w_arith.uniform_boundedness_of_preperiodic_points IsDedekindDomain NumberField Real Module Height

def weighted_discriminant_bound_off_hypersurface (E C : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, ∃ (G : MvPolynomial (Fin 3) ℤ) (w : ℕ), G ≠ 0 ∧ w ≤ E m ∧
    G.IsWeightedHomogeneous ![2, 3, 4] w ∧ ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      y ^ 2 = x ^ 3 + a * x + b → MvPolynomial.eval ![x, y, a] G ≠ 0 →
        |(x : ℝ)| ^ (1 / 2 : ℝ) * max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (1 / 6 : ℝ) ≤
          (C m : ℝ) * |((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : ℝ)| ^ (1 + 1 / ((m : ℝ) + 1))

def height_exponent_condition (E C : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, ∃ (G : MvPolynomial (Fin 3) ℤ) (w : ℕ), G ≠ 0 ∧ w ≤ E m ∧
    G.IsWeightedHomogeneous ![2, 3, 4] w ∧ ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      y ^ 2 = x ^ 3 + a * x + b → MvPolynomial.eval ![x, y, a] G ≠ 0 →
        |(x : ℝ)| ≤ (C m : ℝ) * max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (5 / 3 + 1 / ((m : ℝ) + 1))

def degree_threshold (m : ℕ) : ℕ := 151200 * m + 302399

def diagonal_exponent_bound (E : ℕ → ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ d ∈ Finset.range 25, 24 * E d (degree_threshold m)

def three_pow_degree_threshold_sum (C : ℕ → ℕ → ℕ) (m : ℕ) : ℕ :=
  3 ^ (2 * (10 + ∑ d ∈ Finset.range 25, (C d (degree_threshold m) + d ^ 3 + d ^ 2)))

def specialized_exponent_bound (E : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : ℕ := diagonal_exponent_bound (fun d n => 4 * E 5 d n) m

def specialized_constant_bound (C : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : ℕ := three_pow_degree_threshold_sum (C 5) m

def extension_bound_of_ternary_estimate (E : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : ℕ := specialized_exponent_bound E (2 * m + 1)

def conductor_bound_of_ternary_estimate (C : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : ℕ := 923521 * specialized_constant_bound C (2 * m + 1) ^ 2

end w_arith.number_field_dedekind_domain_condition.ExplicitInequalities_1
