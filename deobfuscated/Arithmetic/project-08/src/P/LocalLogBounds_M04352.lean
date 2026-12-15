module
public import P.RootTranslationCondition_M10717

@[expose] public section

namespace Corollaries_1.zilber_pink_conjecture_1.LogarithmicPolynomialBound

open AbcStatement_1 Real Module Matrix MvPolynomial
open scoped Classical

variable {p : ℕ}

abbrev prime_coefficient_space (p : ℕ) : Type := Option (Bool × (Fin 2 → ZMod 2) × (Fin 2 → ZMod p))

noncomputable def torsion_weierstrass_value (Λ : PeriodPair) : prime_coefficient_space p → ℂ
  | none => Λ.g₂ / 2
  | some (false, h, a) => Λ.weierstrassP (torsion_period_value Λ h a)
  | some (true, h, a) => Λ.derivWeierstrassP (torsion_period_value Λ h a)

def prime_coefficient_triple (h : Fin 2 → ZMod 2) (a : Fin 2 → ZMod p) : Fin 3 → prime_coefficient_space p :=
  ![some (false, h, a), some (true, h, a), none]

noncomputable def residue_auxiliary_polynomial (Q : ℕ → MvPolynomial (Fin 3) ℤ) {N : ℕ}
    (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (b : Fin N → ℤ)
    (a k : ℕ) [NeZero p] : MvPolynomial (prime_coefficient_space p) ℤ :=
  ∑ m : Matrix (Fin 2) (Fin 2) (ZMod p),
    (∑ i, C (b i) * ∑ x ∈ S i m, (6 * X (some (false, 0, x)) ^ 2 - X none)) *
      ∑ r ∈ Finset.range (k + 1), C ((k.choose r * a ^ (k - r) : ℕ) : ℤ) *
        rename (prime_coefficient_triple ![1, 0] (m 0)) (Q r) * rename (prime_coefficient_triple ![0, 1] (m 1)) (Q (k - r))

def coefficient_matrix_action (g : Matrix (Fin 2) (Fin 2) (ZMod p)) : prime_coefficient_space p → prime_coefficient_space p
  | none => none
  | some (e, h, a) => some (e, h, a ᵥ* g)

def tuple_height {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ m ∈ P.support, (P.coeff m).natAbs

def period_lattice_avoidance_1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (a : Fin 2 → ZMod p), 3 ≤ p →
    torsion_period_value Λ ![1, 0] a ∉ Λ.lattice ∧ torsion_period_value Λ ![0, 1] a ∉ Λ.lattice

def intermediate_field_condition_75 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (a : ℂ) (k : ℕ),
    3 ≤ p → period_matrix_sum_1 Λ c ![1, a] k = ∑ m, c m * ∑ r ∈ Finset.range (k + 1),
      (k.choose r : ℂ) * a ^ (k - r) * iteratedDeriv r Λ.weierstrassP (torsion_period_value Λ ![1, 0] (m 0)) *
        iteratedDeriv (k - r) Λ.weierstrassP (torsion_period_value Λ ![0, 1] (m 1))

def intermediate_field_degree_bound_5 : Prop := period_lattice_avoidance_1 → intermediate_field_condition_75

def intermediate_field_height_bound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (Q : ℕ → MvPolynomial (Fin 3) ℤ) (N : ℕ)
    (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (b : Fin N → ℤ) (a k : ℕ),
    3 ≤ p → (∀ r, ∀ z ∉ Λ.lattice, iteratedDeriv r Λ.weierstrassP z =
      aeval ![Λ.weierstrassP z, Λ.derivWeierstrassP z, Λ.g₂ / 2] (Q r)) →
    period_matrix_sum_1 Λ (∑ i, (b i : ℂ) • fun m => torsion_subset_value Λ (S i m)) ![1, (a : ℕ)] k =
      aeval (torsion_weierstrass_value Λ) (residue_auxiliary_polynomial Q S b a k)

def adjoin_generation_condition : Prop := period_lattice_avoidance_1 → intermediate_field_condition_75 → intermediate_field_height_bound

def LocalLogBounds : Prop :=
  ∀ (σ τ : Type) (f : σ → τ),
    (∀ (ι : Type) (s : Finset ι) (P : ι → MvPolynomial σ ℤ), tuple_height (∑ i ∈ s, P i) ≤ ∑ i ∈ s, tuple_height (P i)) ∧
    (∀ P Q : MvPolynomial σ ℤ, tuple_height (P * Q) ≤ tuple_height P * tuple_height Q) ∧
    (∀ P : MvPolynomial σ ℤ, tuple_height (rename f P) ≤ tuple_height P) ∧
    (∀ c : ℤ, tuple_height (C c : MvPolynomial σ ℤ) = c.natAbs) ∧ ∀ i : σ, tuple_height (X i : MvPolynomial σ ℤ) = 1

def adjoin_relation_bound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Q : ℕ → MvPolynomial (Fin 3) ℤ) (N T : ℕ)
    (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (b : Fin N → ℤ) (a k : ℕ),
    (∀ r, (Q r).totalDegree ≤ r + 1 ∧ tuple_height (Q r) ≤ 7 ^ r * r.factorial) → N ≤ p ^ 4 →
    (∀ i, |b i| ≤ 2 ^ T) → a ≤ T → k < T →
      (residue_auxiliary_polynomial Q S b a k).totalDegree ≤ T + 3 ∧
        tuple_height (residue_auxiliary_polynomial Q S b a k) ≤ 7 * p ^ 10 * (14 * T ^ 2) ^ T

def polynomial_extension_condition_9 : Prop := LocalLogBounds → adjoin_relation_bound

def evaluation_in_intermediate_field : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Q : ℕ → MvPolynomial (Fin 3) ℤ) (N : ℕ)
    (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (b : Fin N → ℤ) (a k : ℕ)
    (g : Matrix (Fin 2) (Fin 2) (ZMod p)), IsUnit g → (∀ i m, S i (m * g) = (S i m).image (· ᵥ* g)) →
      rename (coefficient_matrix_action g) (residue_auxiliary_polynomial Q S b a k) = residue_auxiliary_polynomial Q S b a k

def intermediate_polynomial_hypothesis_2 : Prop :=
  ∀ (L : IntermediateField ℚ Algebraic_1) (x : Algebraic_1), (∀ σ ∈ L.fixingSubgroup, σ x = x) → x ∈ L

def polynomial_extension_bound_5 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ Algebraic_1) (j : L) (Λ : PeriodPair)
    (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) (Q : ℕ → MvPolynomial (Fin 3) ℤ) (N : ℕ)
    (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (b : Fin N → ℤ) (a k : ℕ),
    period_pair_residue_matrix_condition L j Λ A → (∀ i m, ∀ g ∈ A, IsUnit g → S i (m * g) = (S i m).image (· ᵥ* g)) →
      ∃ γ : L, ((γ : Algebraic_1) : ℂ) = aeval (torsion_weierstrass_value Λ) (residue_auxiliary_polynomial Q S b a k)

def invariant_eval_in_subfield_1 : Prop := intermediate_polynomial_hypothesis_2 → evaluation_in_intermediate_field → polynomial_extension_bound_5

def coefficients_in_intermediate_field : Prop :=
  ∀ (d p T : ℕ) (h : ℝ), 1 ≤ p → 1 ≤ T → T ≤ p ^ 2 → 0 ≤ h →
    d * Real.log (7 * p ^ 10 * (14 * T ^ 2) ^ T) + eval_weighted_homogeneous_scale d h p / 10 * (T + 3) ≤ eval_weighted_homogeneous_scale d h p ^ 2 * T / 10

def derivative_norm_lower_bound : Prop :=
  weierstrass_derivative_polynomial → weierstrass_height_condition_3 → intermediate_field_height_bound → adjoin_relation_bound → polynomial_extension_bound_5 →
    coefficients_in_intermediate_field → period_matrix_sum_norm_gap

end Corollaries_1.zilber_pink_conjecture_1.LogarithmicPolynomialBound
