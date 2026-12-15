module
public import P.IntegerExponentCondition_M05909

@[expose] public section

namespace Corollaries_1.IntermediateFieldDerivations

open AbcStatement_1 MvPolynomial NumberField Height IsDedekindDomain Module

def rational_vector_condition_1 {m : ℕ} (x : Fin m → ℚ) : Prop :=
  ∑ i, x i = 1 ∧ ∀ T : Finset (Fin m), T.Nonempty → ∑ i ∈ T, x i ≠ 0

noncomputable def rational_tuple_height {m : ℕ} (y : Fin (m + 1) → ℚ) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 ℚ))
    (_ : ∃ b, v.valuation ℚ (∏ c, y c) < v.valuation ℚ (y b) ^ (m + 1)),
    Real.log (Ideal.absNorm v.asIdeal)

def rational_set_condition {m : ℕ} (s : Set (Fin m → ℚ)) : Prop :=
  ∃ κ c : ℝ, 0 ≤ κ ∧ ∀ x ∈ s, rational_vector_condition_1 x →
    logHeight (Fin.cons 1 x : Fin (m + 1) → ℚ) ≤
      κ * rational_tuple_height (Fin.cons 1 x : Fin (m + 1) → ℚ) + c

noncomputable def jacobian_minor {K : Type} [Field K] [CharZero K] {r m : ℕ}
    (D : Fin r → Derivation ℚ K K) (y : Fin m → K) (I : Fin r → Fin m) : K :=
  (Matrix.of fun i k => D k (y (I i)) / y (I i)).det

noncomputable def field_generated_by_family {K : Type} [Field K] [CharZero K] {ι : Type} (f : ι → K) :
    IntermediateField ℚ K :=
  IntermediateField.adjoin ℚ (Set.range fun p : ι × ι => f p.1 / f p.2)

def polynomial_ideal_specialization_condition {m : ℕ} (P : Ideal (MvPolynomial (Fin m) ℚ)) {K : Type} [Field K]
    [CharZero K] (ψ : MvPolynomial (Fin m) ℚ →ₐ[ℚ] K) : Prop :=
  RingHom.ker ψ = P ∧ ∀ z : K, ∃ a b, ψ b ≠ 0 ∧ z = ψ a / ψ b

def dedekind_domain_condition_20 : Prop :=
  ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (k : Type) [Field k] (WittCoordinateLift : Type)
    (ev : WittCoordinateLift → R →+* k) (B : Set WittCoordinateLift → Prop), B ∅ → (∀ s t, s ⊆ t → B t → B s) →
    (∀ s t, B s → B t → B (s ∪ t)) →
    (∀ P : Ideal R, P.IsPrime → ∃ G ∉ P, B {x | (∀ p ∈ P, ev x p = 0) ∧ ev x G ≠ 0}) →
    B Set.univ

def number_field_condition_16 : Prop :=
  ∀ (m : ℕ) (s t : Set (Fin m → ℚ)), rational_set_condition s → rational_set_condition t → rational_set_condition (s ∪ t)

def integral_basis_condition_16 : Prop :=
  ∀ (m : ℕ) (a : Fin (m + 1) → ℤ), 1 ≤ m → ∑ i, a i = 0 → integer_exponent_condition a →
    a 0 ≠ 0 ∧ rational_vector_condition_1 fun j => -(a j.succ : ℚ) / a 0

def log_abs_le_height_of_primitive_tuple : Prop :=
  ∀ (m : ℕ) (a : Fin (m + 1) → ℤ), a 0 ≠ 0 → Finset.univ.gcd a = 1 → ∀ i,
    Real.log |(a i : ℝ)| ≤ logHeight (Fin.cons 1 fun j => -(a j.succ : ℚ) / a 0 : Fin (m + 1) → ℚ)

def ideal_norm_condition_41 : Prop :=
  ∀ (m : ℕ) (a : Fin (m + 1) → ℤ), (∀ i, a i ≠ 0) →
    rational_tuple_height (Fin.cons 1 fun j => -(a j.succ : ℚ) / a 0 : Fin (m + 1) → ℚ) ≤
      Real.log (naturalRadical_1 (∏ i, a i).natAbs)

def field_specialization_of_prime_ideal : Prop :=
  ∀ (m : ℕ) (P : Ideal (MvPolynomial (Fin m) ℚ)), P.IsPrime →
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (ψ : MvPolynomial (Fin m) ℚ →ₐ[ℚ] K),
      polynomial_ideal_specialization_condition P ψ

def adjoin_specialized_variables_eq_top : Prop :=
  ∀ (m : ℕ) (P : Ideal (MvPolynomial (Fin m) ℚ)) (K : Type) [Field K] [CharZero K]
    (ψ : MvPolynomial (Fin m) ℚ →ₐ[ℚ] K), polynomial_ideal_specialization_condition P ψ →
    IntermediateField.adjoin ℚ (Set.range fun j => ψ (X j)) = ⊤

def rational_evaluation_lift_on_open : Prop :=
  ∀ (m : ℕ) (P : Ideal (MvPolynomial (Fin m) ℚ)) (K : Type) [Field K] [CharZero K]
    (ψ : MvPolynomial (Fin m) ℚ →ₐ[ℚ] K), polynomial_ideal_specialization_condition P ψ →
    ∀ A : Subalgebra ℚ K, A.FG → ∃ G ∉ P, ∀ x : Fin m → ℚ, (∀ p ∈ P, eval x p = 0) →
      eval x G ≠ 0 → ∃ φ : A →ₐ[ℚ] ℚ, ∀ p (hp : ψ p ∈ A), φ ⟨ψ p, hp⟩ = eval x p

def prime_ideal_condition_23 : Prop :=
  ∀ (m : ℕ) (P : Ideal (MvPolynomial (Fin m) ℚ)) (K : Type) [Field K] [CharZero K]
    (ψ : MvPolynomial (Fin m) ℚ →ₐ[ℚ] K), polynomial_ideal_specialization_condition P ψ →
    ∀ (ι : Type) [Fintype ι] (f : ι → K), ∃ (num : ι → MvPolynomial (Fin m) ℚ)
      (den : MvPolynomial (Fin m) ℚ), den ∉ P ∧ ∀ i, ψ (num i) = f i * ψ den

def fractional_ideal_condition_12 : Prop :=
  ∀ (Q : Pair) (y : Fin (Q.M + 1) → ℚ), (∀ j, Q.g j = ∏ c, X c) → (∀ j, Q.deg j = Q.M + 1) →
    Nonempty (Fin Q.r) → Q.projective_height_1 y = rational_tuple_height y

def ideal_factorization_condition_23 : Prop :=
  ∀ (Q : Pair), (∀ j, Q.g j = ∏ c, X c) → ∀ w : Fin Q.n → Fin (Q.M + 1),
    Q.is_regular_differential 1 0 (Q.der_117 fun i => Q.x (w i))

def ramification_condition_1 : Prop :=
  ∀ (m : ℕ) (P : Ideal (MvPolynomial (Fin m) ℚ)) (K : Type) [Field K] [CharZero K]
    (ψ : MvPolynomial (Fin m) ℚ →ₐ[ℚ] K), polynomial_ideal_specialization_condition P ψ → (∀ j, X j ∉ P) →
    ∀ (r : ℕ) (aev_100 : Basis (Fin r) K (Derivation ℚ K K))
      (num : (Fin r → Fin m) → MvPolynomial (Fin m) ℚ) (den : MvPolynomial (Fin m) ℚ),
      den ∉ P → (∀ I, ψ (num I) = jacobian_minor aev_100 (fun j => ψ (X j)) I * ψ den) →
      ∀ ε > (0 : ℝ), ∃ G ∉ P, ∃ C : ℝ, ∀ x : Fin m → ℚ, (∀ p ∈ P, eval x p = 0) →
        eval x G ≠ 0 → logHeight (fun I => eval x (num I)) ≤
          rational_tuple_height (Fin.cons 1 x : Fin (m + 1) → ℚ) +
            ε * logHeight (Fin.cons 1 x : Fin (m + 1) → ℚ) + C

def ramification_of_bombieri_lang_height : Prop := parameter_fiber_height_condition → ramification_condition_1

def dedekind_number_field_condition_14 : Prop :=
  adjoin_specialized_variables_eq_top → rational_evaluation_lift_on_open → fractional_ideal_condition_12 → ideal_factorization_condition_23 →
    ramification_of_bombieri_lang_height

def dedekind_arithmetic_condition_1 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (D : Derivation ℚ K K) (s : Set K), (∀ a ∈ s, D a = 0) →
    ∀ z ∈ IntermediateField.adjoin ℚ s, D z = 0

def finite_dimensional_derivations_of_finset_adjoin : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (s : Finset K),
    IntermediateField.adjoin ℚ (s : Set K) = ⊤ → FiniteDimensional K (Derivation ℚ K K)

def dedekind_ideal_condition_23 : Prop :=
  dedekind_arithmetic_condition_1 → finite_dimensional_derivations_of_finset_adjoin

def residue_degree_condition : Prop :=
  ∀ (K : Type) [Field K] (m r : ℕ) (M : Matrix (Fin m) (Fin r) K), LinearIndependent K M.transpose →
    ∃ I : Fin r → Fin m, (M.submatrix I id).det ≠ 0

def exists_logarithmic_derivation_basis : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (m r : ℕ) (aev_100 : Basis (Fin r) K (Derivation ℚ K K))
    (y : Fin m → K), IntermediateField.adjoin ℚ (Set.range y) = ⊤ → (∀ j, y j ≠ 0) →
    ∃ I : Fin r → Fin m, jacobian_minor aev_100 y I ≠ 0 ∧ ∃ del : Basis (Fin r) K (Derivation ℚ K K),
      ∀ k k', del k (y (I k')) = if k = k' then y (I k') else 0

def prime_ideal_bound_6 : Prop :=
  dedekind_arithmetic_condition_1 → residue_degree_condition → exists_logarithmic_derivation_basis

def discriminant_condition_9 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (m r : ℕ) (aev_100 : Basis (Fin r) K (Derivation ℚ K K))
    (y : Fin m → K) (I : Fin r → Fin m) (del : Fin r → Derivation ℚ K K), (∀ j, y j ≠ 0) →
    jacobian_minor aev_100 y I ≠ 0 → (∀ k k', del k (y (I k')) = if k = k' then y (I k') else 0) →
    ∀ k j, del k (y j) / y j = jacobian_minor aev_100 y (Function.update I k j) / jacobian_minor aev_100 y I

def different_ideal_condition : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (m r : ℕ) (y : Fin m → K) (I : Fin r → Fin m)
    (del : Basis (Fin r) K (Derivation ℚ K K)), (∀ j, y j ≠ 0) →
    (∀ k k', del k (y (I k')) = if k = k' then y (I k') else 0) → ∀ k k', ⁅del k, del k'⁆ = 0

def derivation_extends_to_fraction_field : Prop :=
  ∀ (E A L : Type) [Field E] [CommRing A] [IsDomain A] [Algebra E A] [Field L] [Algebra A L]
    [Algebra E L] [IsScalarTower E A L] [IsFractionRing A L] (D : Derivation E A A),
    ∃ D' : Derivation E L L, ∀ a, D' (algebraMap A L a) = algebraMap A L (D a)

def trace_pairing_condition : Prop :=
  ∀ (E F L : Type) [Field E] [Field F] [Field L] [CharZero F] [Algebra E F] [Algebra F L]
    [Algebra E L] [IsScalarTower E F L] [FiniteDimensional F L] (D : Derivation E F F),
    ∃ D' : Derivation E L L, ∀ a, D' (algebraMap F L a) = algebraMap F L (D a)

def exists_derivation_vanishing_on_subfield : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (s : Finset K),
    IntermediateField.adjoin ℚ (s : Set K) = ⊤ → ∀ E : IntermediateField ℚ K,
      ¬ Algebra.IsAlgebraic E K → ∃ D : Derivation ℚ K K, D ≠ 0 ∧ ∀ e ∈ E, D e = 0

def discriminant_condition_8 : Prop :=
  derivation_extends_to_fraction_field → trace_pairing_condition → exists_derivation_vanishing_on_subfield

def local_integrality_condition_6 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (m r : ℕ) (y : Fin m → K)
    (del : Fin r → Derivation ℚ K K), (∀ j, y j ≠ 0) → (∀ k k', ⁅del k, del k'⁆ = 0) →
    ∀ c c' : Fin r → K, (∀ k j, ∑ i, c i * del i (del k (y j) / y j) = 0) →
      (∀ k j, ∑ i, c' i * del i (del k (y j) / y j) = 0) →
      ∀ k j, ∑ i, (∑ i', c' i' * del i' (c i)) * del i (del k (y j) / y j) = 0

def prime_decomposition_condition_3 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (r : ℕ) (del : Fin r → Derivation ℚ K K)
    (W : Submodule K (Fin r → K)), W ≠ ⊥ →
    (∀ c ∈ W, ∀ c' ∈ W, (fun i => ∑ i', c' i' * del i' (c i)) ∈ W) →
    ∃ c ∈ W, (∃ k, c k = 1) ∧ ∀ i, ∑ i', c i' * del i' (c i) = 0

def ideal_class_condition_3 : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (m : ℕ) (w z : Fin m → K),
    (∀ t : ℕ, 1 ≤ t → ∑ j, w j ^ t * z j = 0) →
    ∀ v : K, v ≠ 0 → ∑ j ∈ Finset.univ.filter (fun j => w j = v), z j = 0

def zero_subsum_of_log_derivative_dependence : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (m r : ℕ) (y : Fin m → K)
    (del : Fin r → Derivation ℚ K K) (I : Fin r → Fin m), (∀ j, y j ≠ 0) →
    (∀ k k', ⁅del k, del k'⁆ = 0) →
    (∀ k k', del k (y (I k')) = if k = k' then y (I k') else 0) → ∑ j, y j = 1 →
    ∀ c : Fin r → K, c ≠ 0 → (∀ k j, ∑ i, c i * del i (del k (y j) / y j) = 0) →
      ∃ T : Finset (Fin m), T.Nonempty ∧ ∑ j ∈ T, y j = 0

def number_field_ramification_condition : Prop :=
  local_integrality_condition_6 → prime_decomposition_condition_3 → ideal_class_condition_3 → zero_subsum_of_log_derivative_dependence

def algebraic_over_jacobian_minor_field : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (m r : ℕ) (aev_100 : Basis (Fin r) K (Derivation ℚ K K))
    (y : Fin m → K), IntermediateField.adjoin ℚ (Set.range y) = ⊤ → ∑ j, y j = 1 →
    (∀ T : Finset (Fin m), T.Nonempty → ∑ j ∈ T, y j ≠ 0) →
    (∃ I, jacobian_minor aev_100 y I ≠ 0) ∧ Algebra.IsAlgebraic (field_generated_by_family (jacobian_minor aev_100 y)) K

def dedekind_degree_bound_5 : Prop :=
  exists_logarithmic_derivation_basis → discriminant_condition_9 → different_ideal_condition → exists_derivation_vanishing_on_subfield → zero_subsum_of_log_derivative_dependence →
    algebraic_over_jacobian_minor_field

def unit_group_condition : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (ι : Type) [Fintype ι] (f : ι → K) (i₀ : ι),
    f i₀ ≠ 0 → Algebra.IsAlgebraic (field_generated_by_family f) K → ∀ z : K,
      ∃ (e d : ℕ) (A : Fin (d + 1) → MvPolynomial ι ℚ), (∀ t, (A t).IsHomogeneous e) ∧
        ∑ t, aeval f (A t) * z ^ (t : ℕ) = 0 ∧ aeval f (A (Fin.last d)) ≠ 0

def norm_comparison_condition : Prop :=
  ∀ (d : ℕ) (c : Fin (d + 1) → ℚ) (z : ℚ), c (Fin.last d) ≠ 0 →
    ∑ t, c t * z ^ (t : ℕ) = 0 → logHeight₁ z ≤ logHeight c

def arithmetic_extension_condition_3 : Prop :=
  ∀ (m : ℕ) (x : Fin m → ℚ),
    logHeight (Fin.cons 1 x : Fin (m + 1) → ℚ) ≤ ∑ j, logHeight₁ (x j)

def integer_parameter_condition : Prop :=
  ∀ (m : ℕ) (P : Ideal (MvPolynomial (Fin m) ℚ)) (K : Type) [Field K] [CharZero K]
    (ψ : MvPolynomial (Fin m) ℚ →ₐ[ℚ] K), polynomial_ideal_specialization_condition P ψ →
    ∀ (ι : Type) [Fintype ι] (f : ι → K) (i₀ : ι), f i₀ ≠ 0 →
      Algebra.IsAlgebraic (field_generated_by_family f) K →
      ∀ (num : ι → MvPolynomial (Fin m) ℚ) (den : MvPolynomial (Fin m) ℚ), den ∉ P →
        (∀ i, ψ (num i) = f i * ψ den) → ∃ (e : ℕ) (C : ℝ), ∃ G ∉ P, ∀ x : Fin m → ℚ,
          (∀ p ∈ P, eval x p = 0) → eval x G ≠ 0 →
            logHeight (Fin.cons 1 x : Fin (m + 1) → ℚ) ≤
              e * logHeight (fun i => eval x (num i)) + C

def prime_sum_measure_criterion_1 : Prop := unit_group_condition → norm_comparison_condition → arithmetic_extension_condition_3 → integer_parameter_condition

def auxiliary_polynomial_outside_ideal : Prop :=
  ∀ (m : ℕ) (P : Ideal (MvPolynomial (Fin m) ℚ)), P.IsPrime →
    ∃ G ∉ P, rational_set_condition {x | (∀ p ∈ P, eval x p = 0) ∧ eval x G ≠ 0}

def number_field_approximation_statement : Prop := parameter_fiber_height_condition → auxiliary_polynomial_outside_ideal

def finite_prime_condition_15 : Prop :=
  field_specialization_of_prime_ideal → adjoin_specialized_variables_eq_top → finite_dimensional_derivations_of_finset_adjoin →
    algebraic_over_jacobian_minor_field → prime_ideal_condition_23 → ramification_of_bombieri_lang_height → integer_parameter_condition → number_field_approximation_statement

def arithmetic_discriminant_bound : Prop :=
  dedekind_domain_condition_20 → number_field_condition_16 → integral_basis_condition_16 → log_abs_le_height_of_primitive_tuple → ideal_norm_condition_41 →
    number_field_approximation_statement → polynomial_growth_hypothesis_4

end Corollaries_1.IntermediateFieldDerivations
