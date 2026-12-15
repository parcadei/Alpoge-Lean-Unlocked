module

public import P.DedekindFieldBound_M82324

@[expose] public section

namespace Corollaries_1.WeierstrassArithmetic_3

open AbcStatement_1 IsDedekindDomain NumberField Real Module WeierstrassCurve

def log_height_radical_bound (A : ℕ → ℕ → ℕ) : Prop := ∀ d n : ℕ, EtaleSolution d (1 / (n + 1)) (A d n)

def natural_inequality_at_reciprocal_succ (K : ℕ → ℕ) : Prop := ∀ n : ℕ, NaturalInequalityAt_1 (1 / (n + 1)) (K n)

def combined_arithmetic_bound : ℕ := 80

def affine_weierstrass_degree_bound (A : ℕ → ℕ → ℕ) (d : ℕ) : ℕ := 43 * A d 3599 + 3800

def ackermann_intermediate_field_bound (A : ℕ → ℕ → ℕ) (d g : ℕ) : ℕ := 85 * g + affine_weierstrass_degree_bound A d * (g + 1)

def degree_weierstrass_height_bound (d H : ℕ) : ℕ := (2 * 27 ^ (d * H)) ^ d

def polynomial_complexity (d c : ℕ) : ℕ := d * (2 * c + 1) ^ (d + 1)

def degree_genus_bound (A : ℕ → ℕ → ℕ) (d g : ℕ) : ℕ :=
  degree_weierstrass_height_bound d (ackermann_intermediate_field_bound A d g)

def weierstrass_complexity_bound (A : ℕ → ℕ → ℕ) (d g : ℕ) : ℕ := polynomial_complexity d (degree_genus_bound A d g)

def scaled_thirteenth_power_bound (k : ℕ) : ℕ := 2 ^ 1800 * k ^ 13

def local_curve_threshold (K : ℕ → ℕ) : ℕ := scaled_thirteenth_power_bound (K 82) + 1

def arithmetic_bound_4 (A : ℕ → ℕ → ℕ) : ℕ := 3 ^ affine_weierstrass_degree_bound A 1

def uniform_conductor_bound (C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    3 ≤ p → ¬ mod_prime_surjectivity W p → arithmetic_height (jInv_1 W) ≤ 2 / (p + 1) * ht (jInv_1 W) + C

def j_height_bound_of_nonsurjective_mod_prime (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    13 ≤ p → ¬ mod_prime_surjectivity W p →
      ht (jInv_1 W) ≤ 85 * elliptic_curve_height W + B (finrank ℚ F) * (1 + log |(discr F : ℝ)|)

def integers_outside_primes (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) : Set F :=
  {j : F | ∃ (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 ∧ j = jInv_1 W ∧
    (∀ v ∉ S, condExp_1 v W ≤ 1) ∧ p.Prime ∧ 13 ≤ p ∧ ¬ mod_prime_surjectivity W p}

def genus_bound_outside_places (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))
    (g : ℕ) : Prop :=
  (discr F).natAbs ≤ 2 ^ g ∧ ∏ v ∈ S, Ideal.absNorm v.asIdeal ≤ 2 ^ g

def bounded_field_element_condition {F : Type} [Field F] (d c : ℕ) (x : F) : Prop :=
  ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ d ∧ (∀ i, (P.coeff i).natAbs ≤ c) ∧
    Polynomial.aeval x P = 0

def uniform_model_height_condition (H : ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (g : ℕ),
    genus_bound_outside_places F S g → ∀ j ∈ integers_outside_primes F S, ht j ≤ H (finrank ℚ F) g

def conductor_bound_condition (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (g : ℕ),
    genus_bound_outside_places F S g → ∀ j ∈ integers_outside_primes F S,
      bounded_field_element_condition (finrank ℚ F) (c (finrank ℚ F) g) j

def multiplicity_bound_condition_1 (m : ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (g : ℕ),
    genus_bound_outside_places F S g → (integers_outside_primes F S).encard ≤ m (finrank ℚ F) g

def weierstrass_threshold_condition (N₁ : ℕ) : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ), W.Δ ≠ 0 → IsCoprime W.Δ W.c₄ → N₁ ≤ weierstrass_conductor_1 W →
    p.Prime → 13 ≤ p → mod_prime_surjectivity (W.baseChange ℚ) p

def bounded_weierstrass_reduction (M : ℕ) : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ), W.Δ ≠ 0 → IsCoprime W.Δ W.c₄ → p.Prime → 13 ≤ p →
    ¬ mod_prime_surjectivity (W.baseChange ℚ) p → W.c₄.natAbs ^ 3 ≤ M ∧ W.Δ.natAbs ≤ M

def torsion_reduction_principle : Prop := uniform_conductor_bound combined_arithmetic_bound

def weierstrass_and_conductor_bounds_condition : Prop :=
  ∀ A : ℕ → ℕ → ℕ, log_height_radical_bound A → j_height_bound_of_nonsurjective_mod_prime (affine_weierstrass_degree_bound A) ∧
    uniform_model_height_condition (ackermann_intermediate_field_bound A) ∧
    conductor_bound_condition (degree_genus_bound A) ∧ multiplicity_bound_condition_1 (weierstrass_complexity_bound A)

def weierstrass_reduction_and_threshold_of_bound : Prop :=
  ∀ A : ℕ → ℕ → ℕ, log_height_radical_bound A →
    bounded_weierstrass_reduction (arithmetic_bound_4 A) ∧ weierstrass_threshold_condition (arithmetic_bound_4 A + 1)

def elliptic_prime_condition_2 : Prop :=
  ∀ K : ℕ → ℕ, natural_inequality_at_reciprocal_succ K → weierstrass_threshold_condition (local_curve_threshold K)

def computable_pair : Prop :=
  Computable scaled_thirteenth_power_bound ∧ ∀ A : ℕ → ℕ → ℕ, Computable₂ A → Computable (affine_weierstrass_degree_bound A) ∧
    Computable₂ (ackermann_intermediate_field_bound A) ∧ Computable₂ (degree_genus_bound A) ∧
    Computable₂ (weierstrass_complexity_bound A)

end Corollaries_1.WeierstrassArithmetic_3
