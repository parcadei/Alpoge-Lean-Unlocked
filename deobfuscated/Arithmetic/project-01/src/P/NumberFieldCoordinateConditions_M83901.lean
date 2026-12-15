import Mathlib
import P.ArithmeticAction_M22590
import P.PolynomialAtlasHypotheses_M98368

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.I

open Metric
open scoped MatrixGroups

noncomputable section

def complex_coordinate_locus (n : ℕ) : Set (Fin n → ℂ) := Set.univ.pi fun _ => matrix_point_compatibility

def modular_coordinate_family {n : ℕ} (γ : Fin n → SL(2, ℤ)) (P : FinitePadicDifferentialData n) : ℂ → Fin n → ℂ :=
  fun u => arithmeticAction_1 γ (P.β u)

def matrix_orbit_condition {n : ℕ} (C : FixedPairDecomposition n) (α : ℂ → Fin n → ℂ) : Prop :=
  ∃ (γ : Fin n → SL(2, ℤ)) (P : FinitePadicDifferentialData n), Over P C ∧ α = modular_coordinate_family γ P

def Num_100 {n : ℕ} (α0 : FinitePadicDifferentialData n) (α : ℂ → Fin n → ℂ) : Prop :=
  ∀ F : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ F (complex_coordinate_locus n) →
    ((∀ u ∈ matrix_point_compatibility, F (α u) = 0) ↔ ∀ u ∈ matrix_point_compatibility, F (α0.β u) = 0)

def modular_coordinate_condition_3 {n : ℕ} (α0 : FinitePadicDifferentialData n) (γ : Fin n → SL(2, ℤ)) : Prop :=
  ∀ α : ℂ → Fin n → ℂ, Num_100 α0 α → Num_100 α0 (fun u => arithmeticAction_1 γ (α u))

structure ResidueDerivationData (n : ℕ) where
  C : FixedPairDecomposition n
  α0 : FinitePadicDifferentialData n
  S0 : Finset (Fin n)
  over_object : Over α0 C
  initial_set_nonempty : S0.Nonempty
  initial_subset : S0 ⊆ C.S

def differential_specialization_condition : Prop :=
  ∀ (n : ℕ) (C : FixedPairDecomposition n) (α0 : FinitePadicDifferentialData n) (α α' : ℂ → Fin n → ℂ), matrix_orbit_condition C α → matrix_orbit_condition C α' →
    ¬ (α '' matrix_point_compatibility ∩ α' '' matrix_point_compatibility).Countable → (Num_100 α0 α ↔ Num_100 α0 α')

def polynomial_differential_condition_2 : Prop :=
  ∀ (n : ℕ) (C : FixedPairDecomposition n) (α : ℂ → Fin n → ℂ), matrix_orbit_condition C α → C.S.Nonempty →
    ∀ z : Fin n → ℂ, {u | u ∈ matrix_point_compatibility ∧ α u = z}.Countable

def polynomial_derivative_condition_6 : Prop :=
  ∀ (n : ℕ) (C : FixedPairDecomposition n) (α0 : FinitePadicDifferentialData n) (α : ℂ → Fin n → ℂ), C.S.Nonempty → matrix_orbit_condition C α →
    Num_100 α0 α → ∀ (ι : Type) [Countable ι] (A : ι → ℂ → Fin n → ℂ), (∀ m, matrix_orbit_condition C (A m)) →
      ∀ (W : Set (Fin n → ℂ)) (O : Set ℂ) (pick : ℂ → ι), W.Countable → O ⊆ matrix_point_compatibility →
        (∀ u ∈ O, α u ∉ W → ∃ v ∈ matrix_point_compatibility, A (pick u) v = α u) →
          {u | u ∈ O ∧ (α u ∈ W ∨ ¬ Num_100 α0 (A (pick u)))}.Countable

def differential_comparison_condition_2 : Prop :=
  ∀ (n : ℕ) (α0 : FinitePadicDifferentialData n) (γ : Fin n → SL(2, ℤ)) (α : ℂ → Fin n → ℂ),
    Num_100 α0 α → Num_100 α0 (fun u => arithmeticAction_1 γ (α u)) → modular_coordinate_condition_3 α0 γ

def derivative_growth_bound : Prop :=
  ∀ (n : ℕ) (α0 : FinitePadicDifferentialData n) (γ : Fin n → SL(2, ℤ)) (P : FinitePadicDifferentialData n),
    Num_100 α0 (modular_coordinate_family γ P) →
      Num_100 α0 (modular_coordinate_family (fun k => γ k * ModularGroup.T ^ (P.e k : ℤ)) P)

def two_mul_I_ne_zero : Prop :=
  ∀ (n : ℕ) (X : ResidueDerivationData n) (i : Fin n), i ∈ X.C.S →
    matrix_point_compatibility ⊆ closure (⋃ (α : ℂ → Fin n → ℂ) (_ : matrix_orbit_condition X.C α ∧ Num_100 X.α0 α), (fun u => α u i) '' matrix_point_compatibility)

def exists_integral_commutator_expansion (p r : Fin 3 → ℚ) : Fin 3 → ℚ :=
  ![p 0 * r 1 - p 1 * r 0, 2 * (p 0 * r 2 - p 2 * r 0), p 1 * r 2 - p 2 * r 1]

def quadratic_polynomial (p : Fin 3 → ℚ) : Polynomial ℚ :=
  Polynomial.C (p 0) + Polynomial.C (p 1) * Polynomial.X + Polynomial.C (p 2) * Polynomial.X ^ 2

def ternary_rational_polynomial {σ : Type} (p : Fin 3 → ℚ) (k : σ) : MvPolynomial σ ℂ :=
  MvPolynomial.C (p 0 : ℂ) + MvPolynomial.C (p 1 : ℂ) * MvPolynomial.X k +
    MvPolynomial.C (p 2 : ℂ) * MvPolynomial.X k ^ 2

def aev_100 {σ : Type} (ξ : σ → Fin 3 → ℚ) :
    Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ) :=
  MvPolynomial.mkDerivation ℂ fun k => ternary_rational_polynomial (ξ k) k

def combine_triples {σ : Type} (ξ coordinate_values : σ → Fin 3 → ℚ) : σ → Fin 3 → ℚ := fun k => exists_integral_commutator_expansion (ξ k) (coordinate_values k)

def differential_polynomial_set {n : ℕ} (α0 : FinitePadicDifferentialData n) (S0 : Finset (Fin n)) : Set (MvPolynomial S0 ℂ) :=
  {Q | ∀ u ∈ matrix_point_compatibility, MvPolynomial.eval (fun k : S0 => α0.β u k) Q = 0}

def rational_coordinate_triples {n : ℕ} (α0 : FinitePadicDifferentialData n) (S0 : Finset (Fin n)) : Set (S0 → Fin 3 → ℚ) :=
  {ξ | ∀ Q ∈ differential_polynomial_set α0 S0, aev_100 ξ Q ∈ differential_polynomial_set α0 S0}

def sq_le_sum_norm_pow_sq (a c : ℚ) : Fin 3 → ℚ := ![a ^ 2, -2 * a * c, c ^ 2]

def rational_differential_coordinates {n : ℕ} (γ : Fin n → SL(2, ℤ)) (P : FinitePadicDifferentialData n) (S0 : Finset (Fin n)) :
    S0 → Fin 3 → ℚ :=
  fun k => (P.e k : ℚ) • sq_le_sum_norm_pow_sq (γ k 0 0 : ℚ) (γ k 1 0 : ℚ)

def differential_polynomial_condition_9 : Prop :=
  ∀ (σ : Type) (ξ coordinate_values : σ → Fin 3 → ℚ), aev_100 (combine_triples ξ coordinate_values) = ⁅aev_100 ξ, aev_100 coordinate_values⁆

def rational_coordinate_triples_closed_under_combine : Prop :=
  ∀ (n : ℕ) (α0 : FinitePadicDifferentialData n) (S0 : Finset (Fin n)),
    0 ∈ rational_coordinate_triples α0 S0 ∧ (∀ ξ ∈ rational_coordinate_triples α0 S0, ∀ coordinate_values ∈ rational_coordinate_triples α0 S0, ξ + coordinate_values ∈ rational_coordinate_triples α0 S0) ∧
      (∀ q : ℚ, ∀ ξ ∈ rational_coordinate_triples α0 S0, q • ξ ∈ rational_coordinate_triples α0 S0) ∧
        ∀ ξ ∈ rational_coordinate_triples α0 S0, ∀ coordinate_values ∈ rational_coordinate_triples α0 S0, combine_triples ξ coordinate_values ∈ rational_coordinate_triples α0 S0

def differential_polynomial_condition_4 : Prop :=
  ∀ (n : ℕ) (X : ResidueDerivationData n) (γ : Fin n → SL(2, ℤ)) (P : FinitePadicDifferentialData n), Over P X.C →
    Num_100 X.α0 (modular_coordinate_family γ P) → rational_differential_coordinates γ P X.S0 ∈ rational_coordinate_triples X.α0 X.S0

def derivative_condition : Prop :=
  ∀ (n : ℕ) (X : ResidueDerivationData n) (i : Fin n) (hi : i ∈ X.S0),
    (∃ (γ : Fin n → SL(2, ℤ)) (P : FinitePadicDifferentialData n), Over P X.C ∧ Num_100 X.α0 (modular_coordinate_family γ P) ∧
      ∃ e : ℚ, 0 < e ∧ rational_differential_coordinates γ P X.S0 ⟨i, hi⟩ = ![e, 0, 0]) ∧
    (∃ (γ : Fin n → SL(2, ℤ)) (P : FinitePadicDifferentialData n), Over P X.C ∧ Num_100 X.α0 (modular_coordinate_family γ P) ∧
      ∃ e : ℚ, 0 < e ∧ rational_differential_coordinates γ P X.S0 ⟨i, hi⟩ = ![0, 0, e])

def residue_derivation_condition_1 {n : ℕ} (X : ResidueDerivationData n) : Prop :=
  ∀ (i : Fin n) (hi : i ∈ X.S0) (p : Fin 3 → ℚ), ∃ ξ ∈ rational_coordinate_triples X.α0 X.S0, ξ ⟨i, hi⟩ = p

def rational_triple_projection_surjectivity : Prop := ∀ (n : ℕ) (X : ResidueDerivationData n), residue_derivation_condition_1 X

def invariant_rational_triple_submodule_eq_top : Prop :=
  ∀ J : Submodule ℚ (Fin 3 → ℚ), (∀ r : Fin 3 → ℚ, ∀ p ∈ J, exists_integral_commutator_expansion r p ∈ J) → J ≠ ⊥ → J = ⊤

def independence_of_separating_triples : Prop :=
  ∀ (n : ℕ) (X : ResidueDerivationData n), residue_derivation_condition_1 X →
    (∀ (i : Fin n) (hi : i ∈ X.S0) (k : Fin n) (hk : k ∈ X.S0), i ≠ k →
      ∃ ξ ∈ rational_coordinate_triples X.α0 X.S0, ξ ⟨i, hi⟩ = 0 ∧ ξ ⟨k, hk⟩ ≠ 0) →
    Indep X.α0 X.S0

def differential_specialization_condition_1 : Prop :=
  ∀ (n : ℕ) (X : ResidueDerivationData n), residue_derivation_condition_1 X →
    ∀ (i : Fin n) (hi : i ∈ X.S0) (k : Fin n) (hk : k ∈ X.S0), i ≠ k →
      (∀ ξ ∈ rational_coordinate_triples X.α0 X.S0, ξ ⟨i, hi⟩ = 0 → ξ ⟨k, hk⟩ = 0) →
        ∃ θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ), (∀ p r, θ (exists_integral_commutator_expansion p r) = exists_integral_commutator_expansion (θ p) (θ r)) ∧
          ∀ ξ ∈ rational_coordinate_triples X.α0 X.S0, ξ ⟨k, hk⟩ = θ (ξ ⟨i, hi⟩)

def linear_form_mul_matrix (a c a' c' : ℚ) : Fin 3 → ℚ := ![a * a', -(a * c' + c * a'), c * c']

def complex_coordinate_transform_2 (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (p : Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun j => ∑ m : Fin 3, p m * ((θ (Pi.single m 1) j : ℚ) : ℂ)

def quadratic_eval (p : Fin 3 → ℂ) (w : ℂ) : ℂ := p 0 + p 1 * w + p 2 * w ^ 2

def subspace_weight (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (z w : ℂ) : ℂ :=
  quadratic_eval (complex_coordinate_transform_2 θ ![z ^ 2, -2 * z, 1]) w

def complex_factor (z : ℂ) : ℂ := ModularForm.discriminant (UpperHalfPlane.ofComplex z)

def projective_residue_value (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (z w : ℂ) : ℂ := subspace_weight θ z w ^ 6 * complex_factor z * complex_factor w

def push (g : SL(2, ℤ)) (p : Fin 3 → ℚ) : Fin 3 → ℚ :=
  ![p 0 * (g 0 0 : ℚ) ^ 2 - p 1 * (g 0 0 : ℚ) * (g 0 1 : ℚ) + p 2 * (g 0 1 : ℚ) ^ 2,
    -2 * p 0 * (g 0 0 : ℚ) * (g 1 0 : ℚ) + p 1 * ((g 0 0 : ℚ) * (g 1 1 : ℚ) + (g 0 1 : ℚ) * (g 1 0 : ℚ))
      - 2 * p 2 * (g 0 1 : ℚ) * (g 1 1 : ℚ),
    p 0 * (g 1 0 : ℚ) ^ 2 - p 1 * (g 1 0 : ℚ) * (g 1 1 : ℚ) + p 2 * (g 1 1 : ℚ) ^ 2]

def polynomial_differentiability_condition_3 : Prop :=
  ∀ (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) (lam mu a c a' c' : ℚ),
    (∀ p r, θ (exists_integral_commutator_expansion p r) = exists_integral_commutator_expansion (θ p) (θ r)) → 0 < lam → 0 < mu →
      θ ![1, 0, 0] = lam • sq_le_sum_norm_pow_sq a c → θ ![0, 0, 1] = mu • sq_le_sum_norm_pow_sq a' c' →
        lam * mu * (c * a' - a * c') ^ 2 = 1 ∧
          θ ![0, 1, 0] = (c * a' - a * c')⁻¹ • linear_form_mul_matrix a c a' c'

def differential_polynomial_relation : Prop :=
  ∀ (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) (lam mu a c a' c' : ℚ),
    (∀ p r, θ (exists_integral_commutator_expansion p r) = exists_integral_commutator_expansion (θ p) (θ r)) → 0 < lam → 0 < mu →
      θ ![1, 0, 0] = lam • sq_le_sum_norm_pow_sq a c → θ ![0, 0, 1] = mu • sq_le_sum_norm_pow_sq a' c' →
        ∀ z w : ℂ, subspace_weight θ z w =
          (lam : ℂ) * (((a' : ℂ) - (c' : ℂ) * w) / (((lam * (c * a' - a * c') : ℚ)) : ℂ) -
            z * ((a : ℂ) - (c : ℂ) * w)) ^ 2

def push_action_and_coordinate_equivariance : Prop :=
  (∀ (g : SL(2, ℤ)) (p r : Fin 3 → ℚ), push g (exists_integral_commutator_expansion p r) = exists_integral_commutator_expansion (push g p) (push g r)) ∧
    (∀ (g h : SL(2, ℤ)) (p : Fin 3 → ℚ), push (g * h) p = push g (push h p)) ∧
      (∀ p : Fin 3 → ℚ, push 1 p = p) ∧
        ∀ (n : ℕ) (γ' γ : Fin n → SL(2, ℤ)) (P : FinitePadicDifferentialData n) (S0 : Finset (Fin n)) (k : S0),
          push (γ' k) (rational_differential_coordinates γ P S0 k) = rational_differential_coordinates (γ' * γ) P S0 k

def intertwines_modular_push : Prop :=
  ∀ (n : ℕ) (X : ResidueDerivationData n) (i : Fin n) (hi : i ∈ X.S0) (k : Fin n) (hk : k ∈ X.S0), i ≠ k →
    ∀ θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ), (∀ p r, θ (exists_integral_commutator_expansion p r) = exists_integral_commutator_expansion (θ p) (θ r)) →
      (∀ ξ ∈ rational_coordinate_triples X.α0 X.S0, ξ ⟨k, hk⟩ = θ (ξ ⟨i, hi⟩)) →
        ∀ γ : Fin n → SL(2, ℤ), modular_coordinate_condition_3 X.α0 γ →
          ∀ p : Fin 3 → ℚ, θ (push (γ i) p) = push (γ k) (θ p)

def differential_relation_hypothesis : Prop :=
  ∀ (θ : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)) (g h : SL(2, ℤ)),
    (∀ p, θ (push g p) = push h (θ p)) →
      ∀ z ∈ matrix_point_compatibility, ∀ w ∈ matrix_point_compatibility, projective_residue_value θ (exists_polynomial_mobius_transform g z) (exists_polynomial_mobius_transform h w) = projective_residue_value θ z w

def projective_modification_condition : Prop :=
  ∀ (n : ℕ) (X : ResidueDerivationData n) (i : Fin n) (hi : i ∈ X.S0) (k : Fin n) (hk : k ∈ X.S0), i ≠ k →
    ∀ θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ), (∀ p r, θ (exists_integral_commutator_expansion p r) = exists_integral_commutator_expansion (θ p) (θ r)) →
      (∀ ξ ∈ rational_coordinate_triples X.α0 X.S0, ξ ⟨k, hk⟩ = θ (ξ ⟨i, hi⟩)) →
        ∀ u ∈ matrix_point_compatibility, projective_residue_value θ (X.α0.β u i) (X.α0.β u k) = 0

def holds_for_admissible_forms : Prop :=
  ∀ (n : ℕ) (C : FixedPairDecomposition n) (α0 : FinitePadicDifferentialData n) (S0 : Finset (Fin n)), Over α0 C → S0.Nonempty →
    S0 ⊆ C.S →
      Indep α0 S0 ∨ ∃ i ∈ S0, ∃ k ∈ S0, i ≠ k ∧
        ∃ g : Matrix (Fin 2) (Fin 2) ℤ, ∀ u ∈ matrix_point_compatibility, mobius_relation g (α0.β u k) (α0.β u i)

def differential_vanishing_condition : Prop := holds_for_admissible_forms

def differential_polynomial_property : Prop :=
  (differential_specialization_condition ∧ polynomial_differential_condition_2 ∧ polynomial_derivative_condition_6 ∧ differential_comparison_condition_2 ∧ derivative_growth_bound) ∧ two_mul_I_ne_zero ∧ (differential_polynomial_condition_9 ∧ rational_coordinate_triples_closed_under_combine ∧ differential_polynomial_condition_4 ∧ derivative_condition ∧ rational_triple_projection_surjectivity) ∧ (invariant_rational_triple_submodule_eq_top ∧ independence_of_separating_triples ∧ differential_specialization_condition_1) ∧
    (polynomial_differentiability_condition_3 ∧ differential_polynomial_relation ∧ push_action_and_coordinate_equivariance ∧ intertwines_modular_push ∧ differential_relation_hypothesis) ∧ projective_modification_condition ∧ differential_vanishing_condition

def polynomial_derivation_condition_5 : Prop := EllipticFunctionArithmetic.P.complex_sequence_estimate → EllipticFunctionArithmetic.P.continuous_derivative_bound_3 → EllipticFunctionArithmetic.P.height_condition_finitely_generated_subfield → EllipticFunctionArithmetic.P.exists_embedding_of_dvd_discr → differential_polynomial_property

theorem mobius_transform_eq_smul (g : SL(2, ℤ)) (τ : UpperHalfPlane) :
    exists_polynomial_mobius_transform g (τ : ℂ) = ((g • τ : UpperHalfPlane) : ℂ) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [exists_polynomial_mobius_transform]

theorem prime_power_window_beta {n : ℕ} (α0 : FinitePadicDifferentialData n) : Num_100 α0 α0.β := fun _ _ => Iff.rfl

theorem modular_coordinate_one {n : ℕ} (P : FinitePadicDifferentialData n) : modular_coordinate_family 1 P = P.β := by
  funext u k
  simp [modular_coordinate_family, arithmeticAction_1, exists_polynomial_mobius_transform]

theorem orbit_condition_of_over {n : ℕ} (C : FixedPairDecomposition n) (P : FinitePadicDifferentialData n) (h : Over P C) : matrix_orbit_condition C P.β :=
  ⟨1, P, h, (modular_coordinate_one P).symm⟩

theorem bracket_first_third : exists_integral_commutator_expansion ![1, 0, 0] ![0, 0, 1] = ![0, 2, 0] := by
  ext j; fin_cases j <;> simp [exists_integral_commutator_expansion]

theorem bracket_first_twice_second : exists_integral_commutator_expansion ![1, 0, 0] ![0, 2, 0] = ![2, 0, 0] := by
  ext j; fin_cases j <;> simp [exists_integral_commutator_expansion]

theorem polynomial_bracket_eq_wronskian (p r : Fin 3 → ℚ) :
    quadratic_polynomial (exists_integral_commutator_expansion p r) = quadratic_polynomial p * Polynomial.derivative (quadratic_polynomial r) -
      Polynomial.derivative (quadratic_polynomial p) * quadratic_polynomial r := by
  simp only [quadratic_polynomial, exists_integral_commutator_expansion, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
    Polynomial.derivative_X, Polynomial.derivative_X_pow, map_sub, map_mul, zero_mul, zero_add,
    mul_one, Nat.cast_ofNat, map_ofNat]
  ring

theorem refl_basis_coordinates :
    (∀ p r, (LinearEquiv.refl ℚ (Fin 3 → ℚ)) (exists_integral_commutator_expansion p r) =
      exists_integral_commutator_expansion ((LinearEquiv.refl ℚ (Fin 3 → ℚ)) p) ((LinearEquiv.refl ℚ (Fin 3 → ℚ)) r)) ∧
    (LinearEquiv.refl ℚ (Fin 3 → ℚ)) ![1, 0, 0] = (1 : ℚ) • sq_le_sum_norm_pow_sq 1 0 ∧
    (LinearEquiv.refl ℚ (Fin 3 → ℚ)) ![0, 0, 1] = (1 : ℚ) • sq_le_sum_norm_pow_sq 0 (-1) := by
  refine ⟨fun _ _ => rfl, ?_, ?_⟩ <;> (ext j; fin_cases j <;> simp [sq_le_sum_norm_pow_sq])

def unit_pair_decomposition : FixedPairDecomposition 1 where
  G := ∅
  S := Finset.univ
  c := fun _ => 0
  complex_polynomial_family_eq := fun _ _ => Polynomial.X - Polynomial.C Polynomial.X
  const := fun k hk => absurd (Finset.mem_univ k) hk
  integral_polynomial_identity_1 := fun _ _ _ _ => Polynomial.X_sub_C_ne_zero (Polynomial.X : Polynomial ℂ)
  integral_polynomial_compatibility := by
    intro i _ k _ x _
    have hik : i = k := Subsingleton.elim i k
    subst hik
    simp [Polynomial.evalEval]
  fibre := by
    intro i _ a
    apply Set.Subsingleton.finite
    intro x hx y hy
    funext j
    have hj : j = i := Subsingleton.elim j i
    subst hj
    rw [hx.2, hy.2]

def univariate_padic_differential_data : FinitePadicDifferentialData 1 where
  e := fun _ => 1
  φ := fun _ _ => Complex.I
  B := 1
  frame_residual := 1
  diff := fun _ => differentiableOn_const _
  bound := fun _ _ _ => by simp
  frame_residual_pos := one_pos
  residual_le_im := fun _ _ _ => by simp

theorem polynomial_over_base : Over univariate_padic_differential_data unit_pair_decomposition := by
  refine ⟨fun u _ => ?_, fun k hk => absurd (Finset.mem_univ k) hk, fun k _ => ?_⟩
  · intro F hF
    exact absurd hF (Finset.notMem_empty F)
  · rintro ⟨z, hz⟩
    have h1 := hz Complex.I (by simp [matrix_point_compatibility])
    have h2 := hz (2 * Complex.I) (by simp [matrix_point_compatibility])
    simp only [FinitePadicDifferentialData.β, univariate_padic_differential_data, Nat.cast_one, one_mul] at h1 h2
    apply Complex.I_ne_zero
    linear_combination h2 - h1

def residue_derivation_data_one : ResidueDerivationData 1 where
  C := unit_pair_decomposition
  α0 := univariate_padic_differential_data
  S0 := Finset.univ
  over_object := polynomial_over_base
  initial_set_nonempty := Finset.univ_nonempty
  initial_subset := fun x _ => Finset.mem_univ x

theorem nonempty_residue_derivation_data_one : Nonempty (ResidueDerivationData 1) := ⟨residue_derivation_data_one⟩

end

end EllipticFunctionArithmetic.I
