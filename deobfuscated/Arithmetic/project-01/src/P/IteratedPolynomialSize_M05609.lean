module
public import P.DedekindIdealCondition_M07399
public import P.Bounded_M51105

@[expose] public section

noncomputable section

namespace w_arith.number_field_dedekind_domain_condition.ExplicitInequalities_1.Sized_1

open AbcStatement_1 w_arith.uniform_boundedness_of_preperiodic_points IsDedekindDomain NumberField Real Module Height MvPolynomial

def iterated_polynomial_size {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

def uniform_ideal_bound_4 (E C : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, ∃ (G : MvPolynomial (Fin 3) ℤ) (w : ℕ), G ≠ 0 ∧ w_arith.V.EffectiveForm_1.Bounded_1 (E m) G ∧ w ≤ E m ∧
    G.IsWeightedHomogeneous ![2, 3, 4] w ∧ ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      y ^ 2 = x ^ 3 + a * x + b → MvPolynomial.eval ![x, y, a] G ≠ 0 →
        |(x : ℝ)| ^ (1 / 2 : ℝ) * max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (1 / 6 : ℝ) ≤
          (C m : ℝ) * |((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : ℝ)| ^ (1 + 1 / ((m : ℝ) + 1))

def uniform_extension_bound_1 (E C : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, ∃ (G : MvPolynomial (Fin 3) ℤ) (w : ℕ), G ≠ 0 ∧ w_arith.V.EffectiveForm_1.Bounded_1 (E m) G ∧ w ≤ E m ∧
    G.IsWeightedHomogeneous ![2, 3, 4] w ∧ ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      y ^ 2 = x ^ 3 + a * x + b → MvPolynomial.eval ![x, y, a] G ≠ 0 →
        |(x : ℝ)| ≤ (C m : ℝ) * max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (5 / 3 + 1 / ((m : ℝ) + 1))

def genus_degree_bound_2 (g : ℕ) : ℕ := g * (g + 3)

def genus_dimension_bound (g : ℕ) : ℕ := 108 * g + 3

def binary_bound_specialization (E : ℕ → ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ d ∈ Finset.range 25, genus_dimension_bound (E d (degree_threshold m))

def ternary_bound_specialization (E : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : ℕ :=
  binary_bound_specialization (fun d n => genus_degree_bound_2 (E 5 d n)) m

def diagonal_growth_bound (E : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : ℕ := ternary_bound_specialization E (2 * m + 1)

end w_arith.number_field_dedekind_domain_condition.ExplicitInequalities_1.Sized_1
