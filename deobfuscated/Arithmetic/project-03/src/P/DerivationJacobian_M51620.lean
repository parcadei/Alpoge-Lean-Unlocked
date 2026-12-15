module
public import P.ExistsChartForParameterFiber_M91011
public import P.IntegerExponentCondition_M05909
public import P.LogParameterIntegrality_M95130

@[expose] public section

noncomputable section

namespace Corollaries_1

open NumberField Height IsDedekindDomain Real Module MvPolynomial AbcStatement_1

namespace dedekind_domain_field_condition_2

def field_tuple_condition_1 {K : Type} [Field K] {n : ℕ} (x : Fin n → K) : Prop :=
  ∀ s : Finset (Fin n), s.Nonempty → ∑ i ∈ s, x i ≠ 0

def tuple_height_1 {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F) : ℝ :=
  logHeight (Fin.cons (α := fun _ => F) 1 x) / finrank ℚ F

def coordinate_height_1 {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : ∃ i, v.valuation F (x i) ≠ 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def number_field_uniform_bound_2 (n d : ℕ) (κ A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin n → F, ∑ i, x i = 1 →
    field_tuple_condition_1 x → tuple_height_1 x ≤ κ * coordinate_height_1 x + A * (1 + log |(discr F : ℝ)|)

def linear_forms_condition {q : ℕ} (l : Fin q → Fin 3 → ℤ) : Prop :=
  (∀ i j, i ≠ j → crossProduct (l i) (l j) ≠ 0) ∧
    ∀ s : Finset (Fin q), s.card = 4 → ∀ y : Fin 3 → ℤ, (∀ i ∈ s, l i ⬝ᵥ y = 0) → y = 0

end dedekind_domain_field_condition_2

open dedekind_domain_field_condition_2

def jacobian_dedekind_height_condition : Prop := ∀ n d : ℕ, ∃ κ A : ℝ, number_field_uniform_bound_2 n d κ A

def dedekind_lattice_condition_1 : Prop :=
  ∀ (q : ℕ) (l : Fin q → Fin 3 → ℤ), 7 ≤ q → linear_forms_condition l →
    ∃ (G : MvPolynomial (Fin 3) ℤ) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
      ∀ x : Fin 3 → ℤ, Finset.univ.gcd x = 1 → (∀ i, integer_ideal_condition (l i ⬝ᵥ x)) → eval x G = 0

def ideal_factorization_condition_14 : Prop :=
  ∃ (G : MvPolynomial (Fin 3) ℤ) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
    ∀ a b c : ℤ, IsSquare (a ^ 2 + b ^ 2) → IsSquare (b ^ 2 + c ^ 2) → IsSquare (a ^ 2 + c ^ 2) →
      IsSquare (a ^ 2 + b ^ 2 + c ^ 2) → eval ![a ^ 2, b ^ 2, c ^ 2] G = 0

def prime_ideal_condition_18 : Prop :=
  ∃ (G : MvPolynomial (Fin 3) ℤ) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
    ∀ a b c : ℤ, (∀ i j : ℤ, |i| ≤ 1 → |j| ≤ 1 → IsSquare (c + i * a + j * b)) → eval ![a, b, c] G = 0

def dedekind_ideal_hypothesis : Prop := parameter_fiber_height_condition → jacobian_dedekind_height_condition

def number_field_prime_condition_72 : Prop := parameter_fiber_height_condition → dedekind_lattice_condition_1

def finite_place_hypothesis_2 : Prop := parameter_fiber_height_condition → ideal_factorization_condition_14

def local_degree_condition_1 : Prop := parameter_fiber_height_condition → prime_ideal_condition_18

namespace dedekind_domain_field_condition_2

def rational_mv_polynomial_ideal_condition {n : ℕ} (P : Ideal (MvPolynomial (Fin n) ℚ)) : Prop :=
  P.IsPrime ∧ (∑ i, X i - 1) ∈ P ∧ ∀ s : Finset (Fin n), s.Nonempty → ∑ i ∈ s, X i ∉ P

def is_ideal_point {K : Type} [Field K] [CharZero K] {n : ℕ} (P : Ideal (MvPolynomial (Fin n) ℚ))
    (x : Fin n → K) : Prop :=
  ∀ p ∈ P, aeval x p = 0

def tuple_height_le_coordinate_discriminant_bound {n : ℕ} (P : Ideal (MvPolynomial (Fin n) ℚ)) (H : MvPolynomial (Fin n) ℚ) (d : ℕ)
    (κ A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin n → F, is_ideal_point P x →
    field_tuple_condition_1 x → aeval x H ≠ 0 → tuple_height_1 x ≤ κ * coordinate_height_1 x + A * (1 + log |(discr F : ℝ)|)

def der_108 {K : Type} [Field K] [CharZero K] {r : ℕ} (aev_100 : Basis (Fin r) K (Derivation ℚ K K))
    (u : Fin r → K) : K :=
  (Matrix.of fun i j => aev_100 j (u i) / u i).det

def ideal_pair_realization {n : ℕ} (P : Ideal (MvPolynomial (Fin n) ℚ)) (Q : Pair) (E : Fin n → Q.K) (hM : Q.M = n) :
    Prop :=
  Q.x ∘ Fin.cast (congrArg (· + 1) hM).symm = Fin.cons (α := fun _ => Q.K) 1 E ∧
    RingHom.ker (aeval E : MvPolynomial (Fin n) ℚ →ₐ[ℚ] Q.K) = P ∧ ∀ j, Q.g j = ∏ i, X i

def dedekind_ideal_condition_26 : Prop :=
  ∀ (n : ℕ) (P : Ideal (MvPolynomial (Fin n) ℚ)), rational_mv_polynomial_ideal_condition P →
    ∃ (Q : Pair) (E : Fin n → Q.K) (hM : Q.M = n), ideal_pair_realization P Q E hM

def number_field_norm_condition_13 : Prop :=
  ∀ (n : ℕ) (P : Ideal (MvPolynomial (Fin n) ℚ)) (Q : Pair) (E : Fin n → Q.K) (hM : Q.M = n),
    rational_mv_polynomial_ideal_condition P → ideal_pair_realization P Q E hM → ∀ I : Fin Q.n → Fin n, Q.is_regular_differential 1 0 (Q.der_117 (E ∘ I))

def ideal_factorization_condition_27 : Prop :=
  ∀ (n : ℕ) (P : Ideal (MvPolynomial (Fin n) ℚ)) (Q : Pair) (E : Fin n → Q.K) (hM : Q.M = n),
    ideal_pair_realization P Q E hM → ∀ (F : Type) [Field F] [NumberField F] (x : Fin n → F), (∀ i, x i ≠ 0) →
      Q.projective_height_1 (Fin.cons (α := fun _ => F) 1 x ∘ Fin.cast (congrArg (· + 1) hM)) = coordinate_height_1 x

def ideal_class_condition_2 : Prop :=
  ∀ (n : ℕ) (P : Ideal (MvPolynomial (Fin n) ℚ)) (Q : Pair) (E : Fin n → Q.K) (hM : Q.M = n),
    ideal_pair_realization P Q E hM → ∀ (N : ℕ) (f : Fin N → Q.K) (U : Q.CoordinateSubalgebra f),
      ∃ H : MvPolynomial (Fin n) ℚ, H ∉ P ∧ ∀ (F : Type) [Field F] [NumberField F] (x : Fin n → F),
        is_ideal_point P x → aeval x H ≠ 0 → ∃ φ : U.A →ₐ[ℚ] F,
          ∀ i, φ ⟨Q.x (Fin.cast (congrArg (· + 1) hM).symm i), U.coordinate_mem_linear_filtration _⟩ = Fin.cons (α := fun _ => F) 1 x i

def fractional_ideal_condition_2 : Prop :=
  ∀ (n : ℕ) (P : Ideal (MvPolynomial (Fin n) ℚ)) (Q : Pair) (E : Fin n → Q.K) (hM : Q.M = n),
    rational_mv_polynomial_ideal_condition P → ideal_pair_realization P Q E hM →
    ∀ (e : ℕ) (G : MvPolynomial (Fin n) ℚ) (twisted_mul_iterate : (Fin Q.n → Fin n) → MvPolynomial (Fin n) ℚ),
      aeval E G ≠ 0 → (∀ I, aeval E (twisted_mul_iterate I) = Q.der_117 (E ∘ I) * aeval E G ^ e) →
      ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ (H : MvPolynomial (Fin n) ℚ) (C : ℝ), H ∉ P ∧
        ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin n → F, is_ideal_point P x →
          field_tuple_condition_1 x → aeval x H ≠ 0 →
            logHeight (fun I => aeval x (twisted_mul_iterate I)) / d ≤
              coordinate_height_1 x + ε * tuple_height_1 x + C * (1 + log |(discr F : ℝ)|)

def ideal_factorization_condition_35 : Prop :=
  parameter_fiber_height_condition → number_field_norm_condition_13 → ideal_factorization_condition_27 → ideal_class_condition_2 → fractional_ideal_condition_2

def number_field_degree_condition_21 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (s : Set K), s.Finite → IntermediateField.adjoin ℚ s = ⊤ →
    ∀ E : IntermediateField ℚ K, ¬ Algebra.IsAlgebraic E K → ∃ D : Derivation ℚ K K, D ≠ 0 ∧ ∀ y ∈ E, D y = 0

def ideal_norm_bound_10 : Prop :=
  ∀ (K : Type) [Field K] (n : ℕ) (w x : Fin n → K), (∀ m : ℕ, 1 ≤ m → ∑ j, w j ^ m * x j = 0) →
    ∀ c : K, c ≠ 0 → ∑ j, Set.indicator {j | w j = c} x j = 0

def ideal_norm_condition_10 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n r : ℕ) (x : Fin n → K) (aev_100 : Basis (Fin r) K (Derivation ℚ K K)),
    ∑ i, x i = 1 → field_tuple_condition_1 x → IntermediateField.adjoin ℚ (Set.range x) = ⊤ →
      Algebra.IsAlgebraic (IntermediateField.adjoin ℚ
        {y | ∃ I J : Fin r → Fin n, der_108 aev_100 (x ∘ J) ≠ 0 ∧ y = der_108 aev_100 (x ∘ I) / der_108 aev_100 (x ∘ J)}) K

def number_field_norm_hypothesis : Prop := number_field_degree_condition_21 → ideal_norm_bound_10 → ideal_norm_condition_10

def bounded_common_denominator : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (E : Fin n → K) (ι : Type) [Fintype ι] (f : ι → K),
    IntermediateField.adjoin ℚ (Set.range E) = ⊤ → ∃ (G : MvPolynomial (Fin n) ℚ) (twisted_mul_iterate : ι → MvPolynomial (Fin n) ℚ),
      aeval E G ≠ 0 ∧ ∀ i, aeval E (twisted_mul_iterate i) = f i * aeval E G

def prime_ideal_condition : Prop :=
  ∀ (n : ℕ) (P : Ideal (MvPolynomial (Fin n) ℚ)) (Q : Pair) (E : Fin n → Q.K) (hM : Q.M = n),
    ideal_pair_realization P Q E hM →
    ∀ (e : ℕ) (G : MvPolynomial (Fin n) ℚ) (twisted_mul_iterate : (Fin Q.n → Fin n) → MvPolynomial (Fin n) ℚ),
      aeval E G ≠ 0 → (∀ I, aeval E (twisted_mul_iterate I) = Q.der_117 (E ∘ I) * aeval E G ^ e) →
      Algebra.IsAlgebraic (IntermediateField.adjoin ℚ {y | ∃ I J : Fin Q.n → Fin n,
        Q.der_117 (E ∘ J) ≠ 0 ∧ y = Q.der_117 (E ∘ I) / Q.der_117 (E ∘ J)}) Q.K →
      ∀ j, ∃ (m w : ℕ) (A : Fin (m + 1) → MvPolynomial (Fin Q.n → Fin n) ℤ), (∀ t, (A t).IsHomogeneous w) ∧
        aeval (fun I => aeval E (twisted_mul_iterate I)) (A (Fin.last m)) ≠ 0 ∧
        ∑ t, aeval (fun I => aeval E (twisted_mul_iterate I)) (A t) * E j ^ (t : ℕ) = 0

def number_field_height_condition_10 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (e : ℕ) (a : Fin (e + 1) → F) (y : F), a (Fin.last e) ≠ 0 →
    ∑ t, a t * y ^ (t : ℕ) = 0 → logHeight₁ y ≤ logHeight a + finrank ℚ F * log 2

def arithmetic_finiteness_condition_2 : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (w : ℕ) (A : κ → MvPolynomial ι ℤ), (∀ t, (A t).IsHomogeneous w) →
    ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (z : ι → F),
      logHeight (fun t => aeval z (A t)) ≤ w * logHeight z + finrank ℚ F * C

def uniform_arithmetic_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (x : Fin n → F),
    logHeight (Fin.cons (α := fun _ => F) 1 x) ≤ ∑ j, logHeight₁ (x j)

def auxiliary_polynomial_outside_ideal : Prop :=
  ∀ (n d : ℕ) (P : Ideal (MvPolynomial (Fin n) ℚ)), rational_mv_polynomial_ideal_condition P →
    ∃ H : MvPolynomial (Fin n) ℚ, H ∉ P ∧ ∃ κ A : ℝ, tuple_height_le_coordinate_discriminant_bound P H d κ A

def number_field_approximation_statement : Prop :=
  dedekind_ideal_condition_26 → fractional_ideal_condition_2 → ideal_norm_condition_10 → bounded_common_denominator → prime_ideal_condition →
    number_field_height_condition_10 → arithmetic_finiteness_condition_2 → uniform_arithmetic_condition → auxiliary_polynomial_outside_ideal

def dedekind_localization_condition_3 : Prop :=
  auxiliary_polynomial_outside_ideal → ∀ (n d : ℕ) (P : Ideal (MvPolynomial (Fin n) ℚ)), rational_mv_polynomial_ideal_condition P →
    ∃ κ A : ℝ, tuple_height_le_coordinate_discriminant_bound P 1 d κ A

def prime_ideal_bound_4 : Prop :=
  (∀ (n d : ℕ) (P : Ideal (MvPolynomial (Fin n) ℚ)), rational_mv_polynomial_ideal_condition P → ∃ κ A : ℝ, tuple_height_le_coordinate_discriminant_bound P 1 d κ A) →
    jacobian_dedekind_height_condition

def arithmetic_valuation_condition_5 : Prop := jacobian_dedekind_height_condition → exists_uniform_growth_constants_1

def triple_linear_form_value {q : ℕ} (l : Fin q → Fin 3 → ℤ) (x : Fin 3 → ℤ) (t : Fin q × Fin q × Fin q) : ℤ :=
  (Matrix.of ![l t.1, l t.2.1, l t.2.2]).det * ∏ m ∈ Finset.univ \ {t.1, t.2.1, t.2.2}, l m ⬝ᵥ x

def ternary_form_height {q : ℕ} (l : Fin q → Fin 3 → ℤ) (x : Fin 3 → ℤ) : ℝ :=
  logHeight (fun t => (triple_linear_form_value l x t : ℚ))

def integer_vector_height_1 {ι : Type} [Fintype ι] (x : ι → ℤ) : ℝ := log (Finset.univ.sup fun k => (x k).natAbs : ℕ)

def dedekind_extension_condition_31 : Prop :=
  ∀ (q : ℕ) (l : Fin q → Fin 3 → ℤ), (∀ i, l i ≠ 0) → (∀ i j, i ≠ j → crossProduct (l i) (l j) ≠ 0) →
    ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin 3) ℤ) (e : ℕ) (C : ℝ), G ≠ 0 ∧ G.IsHomogeneous e ∧
      ∀ x : Fin 3 → ℤ, Finset.univ.gcd x = 1 → (∀ i, l i ⬝ᵥ x ≠ 0) → eval x G ≠ 0 →
        ternary_form_height l x ≤ log (naturalRadical_1 (∏ i, l i ⬝ᵥ x).natAbs) + ε * integer_vector_height_1 x + C

def number_field_ideal_condition_60 : Prop := parameter_fiber_height_condition → dedekind_extension_condition_31

def number_field_ideal_condition_64 : Prop :=
  ∀ (ι : Type) [Fintype ι] (v : ι → ℤ), v ≠ 0 →
    logHeight (fun t => (v t : ℚ)) = integer_vector_height_1 v - log ((Finset.univ.gcd v : ℤ) : ℝ)

def dedekind_height_condition_42 : Prop :=
  ∀ (q : ℕ) (l : Fin q → Fin 3 → ℤ), 3 ≤ q → linear_forms_condition l → ∃ C : ℝ, ∀ x : Fin 3 → ℤ,
    Finset.univ.gcd x = 1 → (∀ i, l i ⬝ᵥ x ≠ 0) → (∀ i, integer_ideal_condition (l i ⬝ᵥ x)) →
      log (naturalRadical_1 (∏ i, l i ⬝ᵥ x).natAbs) + log |((∏ i, l i ⬝ᵥ x : ℤ) : ℝ)| / 2 - C ≤
        log |((∏ i, l i ⬝ᵥ x : ℤ) : ℝ)| - log ((Finset.univ.gcd (triple_linear_form_value l x) : ℤ) : ℝ)

def number_field_height_bound_20 : Prop :=
  ∀ (q : ℕ) (l : Fin q → Fin 3 → ℤ), 3 ≤ q → linear_forms_condition l → ∃ C : ℝ, ∀ x : Fin 3 → ℤ,
    Finset.univ.gcd x = 1 → (∀ i, l i ⬝ᵥ x ≠ 0) →
      ((q : ℝ) / 2 - 3) * integer_vector_height_1 x - log |((∏ i, l i ⬝ᵥ x : ℤ) : ℝ)| / 2 - C ≤
        integer_vector_height_1 (triple_linear_form_value l x) - log |((∏ i, l i ⬝ᵥ x : ℤ) : ℝ)|

def number_field_integrality_hypothesis_1 : Prop :=
  dedekind_extension_condition_31 → number_field_ideal_condition_64 → dedekind_height_condition_42 → number_field_height_bound_20 → dedekind_lattice_condition_1

def ideal_height_condition_8 : Prop := dedekind_lattice_condition_1 → ideal_factorization_condition_14

def dedekind_global_hypothesis : Prop := dedekind_lattice_condition_1 → prime_ideal_condition_18

end dedekind_domain_field_condition_2

end Corollaries_1
