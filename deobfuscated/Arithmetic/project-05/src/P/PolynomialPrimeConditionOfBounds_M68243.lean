module
public import P.EtaleSolution_M71087
public import P.DifferentialExactness_M42899
public import P.PolynomialConditionOfAuxiliaryBounds_M03900

@[expose] public section

namespace Corollaries_1.four_term_relation

open AbcStatement_1 Real Filter Topology Polynomial

def prime_count_hypothesis : Prop :=
  ∀ q : ℕ, ∀ ε > (0 : ℝ), ∃ A : ℝ, ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable →
    f.natDegree = q → ∀ H : ℝ, 2 ≤ H → (∀ i, |(f.coeff i : ℝ)| ≤ H) → ∀ a b : ℤ, IsCoprime a b →
      b * differential_exactness f a b ≠ 0 →
        max |(a : ℝ)| |(b : ℝ)| ^ ((q : ℝ) - 1 - ε) ≤ H ^ A * (naturalRadical_1 (b * differential_exactness f a b).natAbs : ℝ)

open Classical in
noncomputable def polynomial_prime_count (f : ℤ[X]) (X : ℕ) : ℕ :=
  ((Finset.Icc 1 X).filter fun m : ℕ => Squarefree (f.eval (m : ℤ))).card

def uniform_prime_polynomial_bound : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ η > (0 : ℝ), ∃ C : ℝ, ∀ X : ℕ, 1 ≤ X →
    |(polynomial_prime_count f X : ℝ) - logarithmic_coefficient_size f 2 * X| ≤ C * (X : ℝ) ^ (1 - η)

def integer_polynomial_prime_condition (f : ℤ[X]) : Prop :=
  ∀ l : ℕ, l.Prime → ∃ a : ℤ, IsCoprime a l ∧ ¬ ((l : ℤ) ^ 2 ∣ f.eval a)

def local_prime_polynomial_condition : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → integer_polynomial_prime_condition f →
    {p : ℕ | p.Prime ∧ Squarefree (f.eval (p : ℤ))}.Infinite

def prime_polynomial_hypothesis_5 : Prop := prime_count_hypothesis → differential_exactness_dedekind_property

def polynomial_prime_hypothesis_1 : Prop := prime_count_hypothesis → uniform_prime_polynomial_bound

def prime_polynomial_criterion_4 : Prop := prime_count_hypothesis → local_prime_polynomial_condition

def has_large_squarefree_square_divisor (f : ℤ[X]) (X : ℝ) (m : ℤ) : Prop :=
  ∃ d : ℕ, Squarefree d ∧ X ^ (1 / 2 : ℝ) < d ∧ (d : ℤ) ^ 2 ∣ f.eval m

def prime_value_condition_1 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ η > (0 : ℝ), ∃ (l : ℕ) (X₀ : ℝ),
    ∀ X : ℝ, X₀ ≤ X → ∀ m₁ m₂ m₃ : ℤ, X ≤ m₁ → m₁ + l < m₂ → m₂ + l < m₃ → (m₃ : ℝ) ≤ 2 * X →
      ((m₃ - m₁ : ℤ) : ℝ) ≤ X ^ η →
        ¬ (has_large_squarefree_square_divisor f X m₁ ∧ has_large_squarefree_square_divisor f X m₂ ∧ has_large_squarefree_square_divisor f X m₃)

def prime_value_count_bound : Prop := prime_count_hypothesis → prime_value_condition_1

open Classical in
noncomputable def polynomial_value_count (f : ℤ[X]) (X : ℝ) : ℕ :=
  ((Finset.Icc ⌈X⌉ ⌊2 * X⌋).filter fun m : ℤ => has_large_squarefree_square_divisor f X m).card

def prime_value_density_condition : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ η > (0 : ℝ), ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
    (polynomial_value_count f X : ℝ) ≤ C * X ^ (1 - η)

def prime_value_upper_bound : Prop := prime_value_condition_1 → prime_value_density_condition

open Classical in
noncomputable def integer_pair_poly_bound (f : ℤ[X]) (X : ℕ) : ℕ :=
  ((Finset.Icc 1 X).filter fun m : ℕ => has_large_squarefree_square_divisor f X m).card

def uniform_polynomial_prime_condition : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ η > (0 : ℝ), ∃ C : ℝ, ∀ X : ℕ, 1 ≤ X →
    (integer_pair_poly_bound f X : ℝ) ≤ C * (X : ℝ) ^ (1 - η)

def prime_value_lower_bound : Prop := prime_value_density_condition → uniform_polynomial_prime_condition

def polynomial_prime_distribution_1 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ d : ℕ, Squarefree d →
    (polynomial_residue_count f (d ^ 2) : ℝ) ≤ C * (d : ℝ) ^ ε

open Classical in
def polynomial_prime_density_1 : Prop :=
  ∀ (f : ℤ[X]) (q X : ℕ), 1 ≤ q →
    |(((Finset.Icc 1 X).filter fun m : ℕ => (q : ℤ) ∣ f.eval (m : ℤ)).card : ℝ) -
        (polynomial_residue_count f q : ℝ) * X / q| ≤ polynomial_residue_count f q

def polynomial_prime_counting_condition : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ C : ℝ, ∀ Y : ℕ, 1 ≤ Y →
    |∑ d ∈ Finset.Icc 1 Y, (ArithmeticFunction.moebius d : ℝ) * polynomial_residue_count f (d ^ 2) / (d : ℝ) ^ 2 -
        logarithmic_coefficient_size f 2| ≤ C * (Y : ℝ) ^ (-(1 / 2 : ℝ))

def is_dedekind_bound : Prop :=
  ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε

def polynomial_prime_density_condition : Prop :=
  polynomial_prime_distribution_1 → polynomial_prime_density_1 → uniform_polynomial_prime_condition → polynomial_prime_counting_condition → is_dedekind_bound →
    uniform_prime_polynomial_bound

open Classical in
def prime_value_estimate : Prop :=
  ∀ l : ℕ, l.Prime → ∀ a : ℤ, IsCoprime a l → ∀ X : ℕ, 1 ≤ X →
    ∑ p ∈ (Finset.range (X + 1)).filter (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ a [ZMOD (l : ℤ) ^ 2]),
        Real.log p ≤ ((X : ℝ) / (l : ℝ) ^ 2 + 1) * (Real.log ((l : ℝ) ^ 2) + 5) + Real.log X

open Classical in
def prime_value_summability : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ C : ℝ, ∀ z X : ℕ, 2 ≤ z → 1 ≤ X →
    ∑ p ∈ (Finset.range (X + 1)).filter
        (fun p : ℕ => p.Prime ∧ ∃ l : ℕ, l.Prime ∧ z < l ∧ l ^ 2 ≤ X ∧ (l : ℤ) ^ 2 ∣ f.eval (p : ℤ)),
      Real.log p ≤ C * ((X : ℝ) * Real.log z / z + Real.sqrt X * Real.log X + 1)

def polynomial_prime_count_condition_1 : Prop := prime_value_estimate → prime_value_summability

open Classical in
noncomputable def set_dirichlet_series (S : ℕ → Prop) (s : ℝ) : ℝ :=
  ∑' p : ℕ, if p.Prime ∧ S p then Real.log p / (p : ℝ) ^ s else 0

def prime_value_series_condition : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ C : ℝ, ∀ z : ℕ, 2 ≤ z → ∃ C' : ℝ,
    ∀ s : ℝ, 1 < s → s ≤ 2 →
      set_dirichlet_series (fun p => ∃ l : ℕ, l.Prime ∧ z < l ∧ (l : ℤ) ^ 2 ∣ f.eval (p : ℤ)) s ≤
        C * (Real.log z / z) / (s - 1) + C'

def polynomial_prime_local_condition : Prop := prime_value_summability → uniform_polynomial_prime_condition → prime_value_series_condition

open Classical in
def prime_value_density_bound : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → integer_polynomial_prime_condition f → ∃ c₀ > (0 : ℝ),
    ∀ z : ℕ, c₀ * (Nat.totient (prime_power_product_up_to 2 z) : ℝ) ≤
      (((Finset.range (prime_power_product_up_to 2 z)).filter fun a : ℕ => a.Coprime (prime_power_product_up_to 2 z) ∧
        ∀ l : ℕ, l.Prime → l ≤ z → ¬ ((l : ℤ) ^ 2 ∣ f.eval (a : ℤ))).card : ℝ)

def polynomial_prime_asymptotic : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → integer_polynomial_prime_condition f → ∃ c₀ > (0 : ℝ),
    ∀ z : ℕ, ∃ C : ℝ, ∀ s : ℝ, 1 < s → s ≤ 2 →
      c₀ / (s - 1) - C ≤
        set_dirichlet_series (fun p => ∀ l : ℕ, l.Prime → l ≤ z → ¬ ((l : ℤ) ^ 2 ∣ f.eval (p : ℤ))) s

def polynomial_prime_global_condition : Prop := prime_value_density_bound → polynomial_prime_asymptotic

def polynomial_prime_uniformity_condition : Prop :=
  prime_value_series_condition → polynomial_prime_asymptotic → local_prime_polynomial_condition

theorem polynomial_prime_condition_of_bounds (hC : prime_value_count_bound)
    (hD : prime_value_upper_bound) (hL : prime_value_lower_bound) (hR : polynomial_prime_distribution_1)
    (hK : polynomial_prime_density_1) (hP : polynomial_prime_counting_condition) (hT : is_dedekind_bound)
    (hA : polynomial_prime_density_condition) : polynomial_prime_hypothesis_1 :=
  fun hM => hA hR hK (hL (hD (hC hM))) hP hT

theorem prime_polynomial_criterion_of_bounds (hC : prime_value_count_bound)
    (hD : prime_value_upper_bound) (hL : prime_value_lower_bound) (h_le_3895 : prime_value_estimate)
    (h_loc_4049 : polynomial_prime_count_condition_1) (hB : polynomial_prime_local_condition) (hS : prime_value_density_bound)
    (valuation_test_element : polynomial_prime_global_condition) (hF : polynomial_prime_uniformity_condition) :
    prime_polynomial_criterion_4 :=
  fun hM => hF (hB (h_loc_4049 h_le_3895) (hL (hD (hC hM)))) (valuation_test_element hS)

end Corollaries_1.four_term_relation
