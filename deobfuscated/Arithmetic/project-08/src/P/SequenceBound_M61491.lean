module
public import P.PairedIntegralsEqDiagonal_M70680

@[expose] public section

noncomputable section

namespace Corollaries_1.ArithmeticHeights_1

open NumberField IsDedekindDomain Module Real AbcStatement_1
open Corollaries_1.is_local_equation_pair Corollaries_1.DedekindExtensions_1

def local_factor_product_height_bound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a b c z : K), a ≠ b → a ≠ c → b ≠ c → z ≠ c →
    ht z ≤ ht (product_expansion_of_local_factors a b c z) + 4 * (1 + ht a + ht b + ht c)

def cross_ratio_injectivity_and_orbit_preservation : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K) (a b c : K),
    a ≠ b → a ≠ c → b ≠ c → Set.InjOn (product_expansion_of_local_factors a b c) {c}ᶜ ∧
      (∀ a' b' c' z, a' ≠ c → b' ≠ c → c' ≠ c → z ≠ c →
        product_expansion_of_local_factors (product_expansion_of_local_factors a b c a') (product_expansion_of_local_factors a b c b') (product_expansion_of_local_factors a b c c') (product_expansion_of_local_factors a b c z) =
          product_expansion_of_local_factors a' b' c' z) ∧
      (a ∈ S → b ∈ S → c ∈ S → automorphism_set_condition_2 σ S → automorphism_set_condition_2 σ (product_expansion_of_local_factors a b c '' (S \ {c}))) ∧
      ∀ B, bounded_galois_orbit σ S B → bounded_galois_orbit σ (product_expansion_of_local_factors a b c '' (S \ {c})) B

def ring_of_integers_lattice_condition : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (x : K), house x ≤ Height.mulHeight₁ x ∧
    ∃ D : ℕ, 0 < D ∧ IsIntegral ℤ ((D : K) * x) ∧ (D : ℝ) ≤ Height.mulHeight₁ x

def dedekind_extension_condition_88 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (P : MvPolynomial (Fin 2) ℤ) (a : ℕ) (L : ℝ) (z w : K),
    1 ≤ L → (∀ i, P.degreeOf i ≤ a) → (∀ μ, |(P.coeff μ : ℝ)| ≤ L) →
      ht (MvPolynomial.aeval ![z, w] P) ≤ a * (ht z + ht w) + log (((a : ℝ) + 1) ^ 2 * L)

def dedekind_extension_condition_45 : Prop :=
  ∀ a M : ℕ, 4 * M ≤ (a + 1) ^ 2 → ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K)
    (e : Fin M → K) (J : ℝ), finrank ℚ K = 2 → 0 ≤ J → (∀ i, ht (e i) ≤ J) →
      ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧ (∀ i, P.degreeOf i ≤ a) ∧
        (∀ i, MvPolynomial.aeval ![e i, σ (e i)] P = 0) ∧
        ∀ z : K, ht (MvPolynomial.aeval ![z, σ z] P) ≤ 12 * a * (ht z + J) + (4 * a + 1)

def dedekind_trace_condition : Prop := ring_of_integers_lattice_condition → dedekind_extension_condition_88 → dedekind_extension_condition_45

def dedekind_height_condition_22 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (x : K), finrank ℚ K = 2 → (∀ q : ℚ, x ≠ q) →
    log |(discr K : ℝ)| ≤ 8 * ht x + 2

def dedekind_height_condition_35 : Prop := ring_of_integers_lattice_condition → dedekind_height_condition_22

def sequence_bound (j : ℕ) : ℕ := 30 * 9 ^ (7 * j)

def dedekind_ideal_condition_62 : Prop :=
  ∀ (j : ℕ) (K : Type) [Field K] [NumberField K], finrank ℚ K = 2 →
    {z : K | ht z ≤ j}.encard ≤ sequence_bound j

def dedekind_valuation_condition_3 : Prop := ring_of_integers_lattice_condition → dedekind_ideal_condition_62

def translated_family_height_sum_bound (N k d t n C : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = d → ∀ e : Fin N → L, admissible_tuple e →
    ∃ G : MvPolynomial (Fin k) L, G ≠ 0 ∧ G.totalDegree ≤ n ∧ ∀ x : Fin k → L,
      (∀ i a, x i ≠ e a) → MvPolynomial.eval x G ≠ 0 →
        ∑ i, family_height (translate_family e (x i)) ≤ vector_pair_norm e x +
          1 / ((t : ℝ) + 1) * family_height (extended_coordinate_tuple e x) + (log |(discr L : ℝ)| / d + C)

def dedekind_field_condition_42 : Prop :=
  uniform_error_bound_2 degree_scale_bound_1 → ∀ N k d t : ℕ, ∃ n C : ℕ, translated_family_height_sum_bound N k d t n C

def dedekind_arithmetic_condition_73 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N k : ℕ) (e e' : Fin N → L) (x : Fin k → L),
    admissible_tuple e → admissible_tuple e' → (∀ i a, x i ≠ e a) →
      vector_pair_norm e x ≤ tuple_size e + tuple_size e' +
          ∑ i, (family_height (translate_family e (x i)) - exists_large_parameter_threshold e e' (x i)) ∧
        family_height (extended_coordinate_tuple e x) ≤ finite_tuple_height e + ∑ i, ht (x i)

def dedekind_height_condition_23 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N : ℕ) (e : Fin N → L), admissible_tuple e →
    tuple_size e ≤ (4 * N + 2) * finite_tuple_height e + 2 * N ^ 2

def dimension_bound_condition_1 (M d t R C : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (e e' : Fin M → K) (T : Set K), finrank ℚ K = d →
    admissible_tuple e → admissible_tuple e' → R < T.encard → ∃ x ∈ T, (∀ a, x ≠ e a) ∧
      exists_large_parameter_threshold e e' x ≤ 1 / ((t : ℝ) + 1) *
        (ht x + finite_tuple_height e + finite_tuple_height e' + log |(discr K : ℝ)|) + C

def intermediate_field_height_condition_12 : Prop :=
  dedekind_arithmetic_condition_73 → dedekind_height_condition_23 → ∀ M d t n C : ℕ,
    translated_family_height_sum_bound M ((4 * M + 3) * (t + 1)) d t n C →
      dimension_bound_condition_1 M d t (n + M) (4 * M ^ 2 + C)

def bounded_prime_ideal_condition (B M n R C : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K) (e : Fin M → K) (J : ℝ),
    finrank ℚ K = 2 → automorphism_set_condition_2 σ S → bounded_galois_orbit σ S B → admissible_tuple e → (∀ i, e i ∈ S) →
      1 ≤ J → (∀ i, ht (e i) ≤ J) →
        ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧ (∀ i, P.degreeOf i ≤ n) ∧
          {z ∈ S | MvPolynomial.aeval ![z, σ z] P ≠ 0 ∧ ¬ ((∀ i, z ≠ e i) ∧
            ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
              ht (product_expansion_of_local_factors (e a) (e b) (e c) z) ≤ (ht z + J) / 68 + C)}.encard ≤ R

def dedekind_height_condition_3 : Prop :=
  dedekind_extension_condition_45 → basis_comparison_height_inequality → dedekind_ideal_condition_1 → dedekind_height_condition_22 → ∀ B m t R C : ℕ,
    B < m ^ 2 → 10200 ≤ m → 136 * (2 * m ^ 2 + 10) ≤ t + 1 → dimension_bound_condition_1 (m ^ 2) 2 t R C →
      bounded_prime_ideal_condition B (m ^ 2) (2 * m) R (C + 10)

def extension_iteration_condition (B n N : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K), finrank ℚ K = 2 →
    automorphism_set_condition_2 σ S → bounded_galois_orbit σ S B → N < S.encard →
      ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧
        (∀ i, P.degreeOf i ≤ n) ∧
        {z ∈ product_expansion_of_local_factors a b c '' (S \ {c}) | MvPolynomial.aeval ![z, σ z] P ≠ 0}.encard ≤ N

def dedekind_size_bound (M R C : ℕ) : ℕ := R + M ^ 4 + sequence_bound (138 * C + 136) + M + 3

def intermediate_field_bound_condition_6 : Prop :=
  local_factor_product_height_bound → cross_ratio_injectivity_and_orbit_preservation → dedekind_ideal_condition_62 → ∀ B M n R C : ℕ,
    bounded_prime_ideal_condition B M n R C → extension_iteration_condition B n (dedekind_size_bound M R C)

end Corollaries_1.ArithmeticHeights_1
