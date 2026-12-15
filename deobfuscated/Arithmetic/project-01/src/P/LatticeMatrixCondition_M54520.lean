import P.ComplexUniformization_M01729
import P.PeriodMatrixRelation_M51755

namespace NumberFieldEmbeddings_1

open Matrix Eff_100 NumberField

def uniformization_principle (b n : ℕ) (P : ∀ {K : Equ_100} {A : Abe_100 K} {e g}, Com_100 A e g → Prop) : Prop :=
  ∀ (K : Equ_100) [NumberField K] (A : Abe_100 K) (e : Alg_100 →+* ℂ) (g : ℕ) (F : Com_100 A e g),
    Module.finrank ℚ K ≤ b → g ≤ b → Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n →
    (∀ (w : Pad_200 K) (E : TaggedMatrixPreservation w), n < E.p → iterated_derivative_bound A w) → P F

def lattice_matrix_condition {g : ℕ} (Λ : AddSubgroup (Fin g → ℂ)) (Ω : Matrix (Fin g) (Fin g) ℂ) (k : ℕ) : Prop := ComplexArithmetic.K.Adj_101 Ω ∧
  ∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧ (∀ z, N *ᵥ z ∈ Λ → z ∈ period_subgroup_locus Ω) ∧ ∀ z ∈ period_subgroup_locus Ω, k • N *ᵥ z ∈ Λ

def algebraic_size_condition : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (g h t : ℕ) (Λ : AddSubgroup (Fin g → ℂ))
  (W : Matrix (Fin h) (Fin h) ℂ) j Ω, 2 * h ≤ t → period_subgroup_matrix_condition Λ W → FlatGradedFrame (period_matrix_1 W) j →
  integral_matrix_compatibility_1 j (-J (Fin h) ℤ) t → lattice_matrix_condition Λ Ω t.factorial → period_matrix_relation_1 Ω W (H t).factorial

variable (β : ℕ → ℕ)

def lattice_matrix_height_condition : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, subgroup_bound_condition (β n) n fun {g} Λ =>
  ∃ (Ω : Matrix (Fin (8 * g)) _ ℂ) (j : _),
    period_subgroup_matrix_condition Λ Ω ∧ period_matrix_height_condition (H n) Ω ∧ FlatGradedFrame (period_matrix_1 Ω) j ∧ integral_matrix_compatibility_1 j (-J _ ℤ) (H n)

def arithmetic_matrix_condition_15 : Prop := ∃ H : ℕ → ℕ → ℕ, Computable₂ H ∧ ∀ n k, subgroup_bound_condition (β n) n fun Λ =>
  ∀ Ω, lattice_matrix_condition Λ Ω k.factorial → period_matrix_height_condition (H n k) Ω

def number_field_matrix_bound_13 : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, uniformization_principle (β n) n fun F =>
  complex_structure_condition F.complex (H n).factorial ∧ ∃ E, IsPolarizationOfExponent F.complex E (H n).factorial

def lattice_matrix_number_field_condition : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, uniformization_principle (β n) n fun F =>
  ∀ χ, equivariant_character_condition χ → ∃ E, IsPolarizationOfExponent F.complex E (H n).factorial ∧ ∀ s, integral_matrix_pair_condition (F.law s) (χ s) E E

def number_field_matrix_condition_1 : Prop := ∃ B : ℕ → ℕ → ℕ, Computable₂ B ∧ ∀ n k,
  ∃ S : ∀ g, Finset (Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℝ × Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ), (∀ g, (S g).card ≤ B n k) ∧
    uniformization_principle (β n) n fun {_ _ _ g} F => ∀ E, IsPolarizationOfExponent F.complex E k.factorial →
      ∃ x ∈ S g, ∃ a, IsUnit a ∧ matrix_correspondence F.complex x.1 a ∧ aᵀ * x.2 * a = E

def matrix_height_condition_8 : Prop := ∃ B : ℕ → ℕ, Computable B ∧ ∀ n, ∀ g ≤ β n, uniform_field_bound g (min (β n) n) n (B n)

end NumberFieldEmbeddings_1
