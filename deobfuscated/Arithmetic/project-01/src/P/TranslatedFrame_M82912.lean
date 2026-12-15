import P.FieldDegreeCondition_M83720
import P.ExistsNormalizedGenericPoint_M58505
import P.ChainOfInjectiveReindexing_M50399

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K is_dependent_over_set Matrix Eff_100 NumberField

section
variable {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (L : AddSubgroup (auxiliary_index_type (Fin g)))

def period_function_condition_1 (q : ℕ) (F : V (Fin g) → ℂ) : Prop := DifferentiablePointGerm Ω q F ∧ ∀ l ∈ L, trdeg_of_independent_coordinate_polynomials q (chain_of_injective_reindexing l) F = F

noncomputable def exists_torsion_scalar_translate (r : ℕ) (t : auxiliary_index_type (Fin g)) (a : V (Fin g)) : ℂ := trdeg_of_independent_coordinate_polynomials 1 (chain_of_injective_reindexing t) (EvenAutomorphicFunctionConditions Ω) ((r : ℝ) • a)

variable {L}

def TranslatedFrame (u : AddMonoid.End (auxiliary_index_type (Fin g) ⧸ L)) (n : ℕ) (a a' : auxiliary_index_type (Fin g)) : Prop :=
  u ((n : ℚ)⁻¹ • a : auxiliary_index_type (Fin g)) = ((n : ℚ)⁻¹ • a' : auxiliary_index_type (Fin g))

def galois_period_compatibility (σ : RingAut ℂ) (u : AddMonoid.End (auxiliary_index_type (Fin g) ⧸ L)) (F F' : V (Fin g) → ℂ) : Prop :=
  ∀ a, ∃ n ≠ 0, ∀ a', TranslatedFrame u n a a' → σ (F (chain_of_injective_reindexing a)) = F' (chain_of_injective_reindexing a')

end

structure ComplexTorusAction (g k : ℕ) (Γ : Subgroup (RingAut ℂ)) where
  Ω : Matrix (Fin g) (Fin g) ℂ
  lattice : AddSubgroup (auxiliary_index_type (Fin g))
  action : Γ →* AddMonoid.End (auxiliary_index_type (Fin g) ⧸ lattice)
  exi_130 : Adj_101 Ω
  ne_zero : k ≠ 0
  le : lattice ≤ NondegenerateAdjointRepresentation _
  exponent : ∀ l ∈ NondegenerateAdjointRepresentation _, k • l ∈ lattice
  pairing : ∀ (σ : Γ) a b, ∃ n ≠ 0, ∀ a' b', TranslatedFrame (action σ) n a a' → TranslatedFrame (action σ) n b b' →
    σ.1 (ex (auxiliary_polynomial_substitution_1 a b : ℚ)) = ex (auxiliary_polynomial_substitution_1 a' b' : ℚ)
  conjugate : ∀ σ : Γ, ∃ r ≠ 0, ∃ F ≠ 0, ∃ F', period_function_condition_1 Ω lattice (r ^ 2) F ∧ period_function_condition_1 Ω lattice (r ^ 2) F' ∧
    galois_period_compatibility σ.1 (action σ) F F'

namespace ComplexTorusAction
variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)} (X : ComplexTorusAction g k Γ)

def nor_100 : Set (auxiliary_index_type (Fin g) ⧸ X.lattice) := {y | ∀ σ, X.action σ y = y}

def valuation_subrings_agree_at (r : ℕ) : Prop := ∀ F, period_function_condition_1 X.Ω X.lattice (r ^ 2) F →
  (∀ a : auxiliary_index_type (Fin g), (a : auxiliary_index_type (Fin g) ⧸ X.lattice) ∈ X.nor_100 → F (chain_of_injective_reindexing a) = 0) → F = 0

structure LinearPeriodAction (p : auxiliary_index_type (Fin g) →ₗ[ℚ] auxiliary_index_type (Fin g)) (c : ℕ) : Prop where
  linear : ∃ N : Matrix (Fin g) (Fin g) ℂ, ∀ a, eve_101 X.Ω (chain_of_injective_reindexing (p a)) = N *ᵥ eve_101 X.Ω (chain_of_injective_reindexing a)
  adjoint : ∀ a b, auxiliary_polynomial_substitution_1 (p a) b = auxiliary_polynomial_substitution_1 a (p b)
  idempotent : ∀ a, p (p a) = p a
  proper : p ≠ LinearMap.id
  denominator : ∀ l ∈ X.lattice, c • p l ∈ X.lattice
  der_100 : ∀ σ a, ∃ a', X.action σ (p a) = p a'

end ComplexTorusAction

def fixed_torsion_bound_by_torus_action : Prop := ∃ D : ℕ → ℕ, Computable D ∧ ∀ (t : ℕ) (K : Equ_100) [NumberField K] (A : Abe_100 K),
  dim A + Module.finrank ℚ K ≤ t → ∃ (Γ : _) (X : ComplexTorusAction (8 * dim A) 1 Γ), Γ.index ≠ 0 ∧ Γ.index ≤ D t ∧
    {P : TranslatedThresholdFamily A | IsOfFinAddOrder P ∧ ∀ s : compatible_group_actions K, s • P = P}.encard ≤ X.nor_100.encard

def torus_action_transfer_to_top : Prop := ∀ g Γ (X : ComplexTorusAction g 1 Γ), Γ.index ≠ 0 →
  ∃ Y : ComplexTorusAction (g * Γ.index) 1 ⊤, X.nor_100.encard ≤ Y.nor_100.encard

def reduction_elimination_condition : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ g k r t Γ (X : ComplexTorusAction g k Γ), g + k + r ≤ t → r ≠ 0 →
  Even r → ¬ X.valuation_subrings_agree_at r → ∃ p, X.LinearPeriodAction p (H t).factorial ∧
    ∀ y ∈ X.nor_100, ∃ a, (H t).factorial • y = (p a : auxiliary_index_type (Fin g))

def number_field_condition_27 : Prop := ∀ g k c Γ (X : ComplexTorusAction g k Γ) p, c ≠ 0 → X.LinearPeriodAction p c →
  ∃ g' < g, ∃ Y : ComplexTorusAction g' (k * k * c) Γ,
    {y ∈ X.nor_100 | ∃ a, y = (p a : auxiliary_index_type (Fin g))}.encard ≤ Y.nor_100.encard

def number_field_descent_condition_19 : Prop := ∀ e C, NumberFieldPolynomials_2.degree_coefficient_bounds e C → ∃ r B : ℕ → ℕ,
  (Computable e → Computable₂ C → Computable r ∧ Computable B) ∧ ∀ t, r t ≠ 0 ∧ Even (r t) ∧
    ∀ g k (X : ComplexTorusAction g k ⊤), g + k ≤ t → X.valuation_subrings_agree_at (r t) → X.nor_100.encard ≤ B t

end NumberFieldEmbeddings_1
