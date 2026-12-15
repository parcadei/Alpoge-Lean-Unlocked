import P.ProjectiveTorusEmbedding_M12102

namespace NumberFieldEmbeddings_1

open Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E e : Matrix κ κ ℤ} {N t k g : ℕ}

def integral_matrix_subring (j : Matrix κ κ ℝ) : Subring (Matrix κ κ ℤ) :=
  (Subring.centralizer {j}).comap (Int.castRingHom ℝ).mapMatrix

structure IsInvariantCoveringOn (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) : Prop where
  square : j * j = -1
  alternating : Eᵀ = -E
  positive : (jᵀ * E.map ((↑) : ℤ → ℝ)).PosDef
  matrix_sum_identity : IsUnit E.det

noncomputable def trace_mul_inverse_mul_transpose_mul (E T : Matrix κ κ ℤ) : ℤ := (T * (E⁻¹ * Tᵀ * E)).trace

def real_matrix_bound_condition (j : Matrix κ κ ℝ) (N : ℕ) : Prop := ∀ F : Fin (N + 1) → Matrix κ κ ℤ, (∀ i, IsInvariantCoveringOn j (F i)) →
  ∃ a b, a ≠ b ∧ ∃ U ∈ integral_matrix_subring j, Uᵀ * F a * U = F b

def integral_matrix_compatibility_1 (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) (t : ℕ) : Prop := ∀ T ∈ integral_matrix_subring j, ∃ n : ℕ, n ≠ 0 ∧
  n • T ∈ AddSubgroup.closure {S | S ∈ integral_matrix_subring j ∧ trace_mul_inverse_mul_transpose_mul E S ≤ t}

def integral_matrix_compatibility (j : Matrix κ κ ℝ) (e : Matrix κ κ ℤ) (k : ℕ) : Prop := ∃ G : Matrix κ κ ℤ, Gᵀ = -G ∧ G * e = G ∧
  (jᵀ * G.map ((↑) : ℤ → ℝ)).PosSemidef ∧ ∀ (x : κ → ℝ) (y : κ → ℤ), G.map (↑) *ᵥ x = (↑) ∘ y →
    ∃ z : κ → ℤ, k • e.map (↑) *ᵥ x = (↑) ∘ z

def SmallIntegerFamily : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (j : Matrix κ κ ℝ) E N,
  Fintype.card κ ≤ N → IsInvariantCoveringOn j E → real_matrix_bound_condition (blockDiagonal fun _ : Fin 4 => j) N → integral_matrix_compatibility_1 j E (H N)

def matrix_factorization_condition : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (j : Matrix κ κ ℝ) E t,
  Fintype.card κ ≤ t → IsInvariantCoveringOn j E → integral_matrix_compatibility_1 j E t → ∀ e ∈ integral_matrix_subring j, e * e = e →
    integral_matrix_compatibility j e (H t).factorial

abbrev period_matrix_1 (Ω : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g ⊕ Fin g) ℂ := fromCols Ω 1

def FlatGradedFrame (P : Matrix (Fin g) κ ℂ) (j : Matrix κ κ ℝ) : Prop :=
  P * j.map ((↑) : ℝ → ℂ) = Complex.I • P ∧ Function.Bijective fun x : κ → ℝ => P *ᵥ fun i => (x i : ℂ)

def lattice_rank_condition (Λ : AddSubgroup (Fin g → ℂ)) (k : ℕ) : Prop := ∃ Ω N : Matrix (Fin g) (Fin g) ℂ, ComplexArithmetic.K.Adj_101 Ω ∧
  N.det ≠ 0 ∧ (∀ z, N *ᵥ z ∈ Λ → z ∈ period_subgroup_locus Ω) ∧ ∀ z ∈ period_subgroup_locus Ω, k • N *ᵥ z ∈ Λ

open Eff_100 NumberField in
def abelian_model_condition (n : ℕ) (P : ∀ {g}, AddSubgroup (Fin g → ℂ) → Prop) : Prop :=
  ∀ (K : Equ_100) [NumberField K] (A : Abe_100 K) (σ : K →+* ℂ) (U : _) (t : Fin (dim A) → _) (u : _ →+ WittCoordinateLift A σ),
    Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n → dim A ≤ n → (∀ (w : Pad_200 K) (E : TaggedMatrixPreservation w), n < E.p → iterated_derivative_bound A w) →
    AbelianUniformizationCondition (U := U) t u → P u.ker

def period_subgroup_matrix_condition {h : ℕ} (Λ : AddSubgroup (Fin g → ℂ)) (Ω : Matrix (Fin h) (Fin h) ℂ) : Prop := ComplexArithmetic.K.Adj_101 Ω ∧
  ∃ (N : Matrix (Fin h) (Fin g) ℂ) (Q : Matrix (Fin g) (Fin h) ℂ), Q * N = 1 ∧
    (∀ z ∈ period_subgroup_locus Ω, Q *ᵥ z ∈ Λ) ∧ ∀ z, z ∈ Λ ↔ N *ᵥ z ∈ period_subgroup_locus Ω

def computable_block_diagonal_frame_bound : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, abelian_model_condition n fun {g} Λ =>
  ∃ Ω : Matrix (Fin (8 * g)) _ ℂ, period_subgroup_matrix_condition Λ Ω ∧
    ∀ j, FlatGradedFrame (period_matrix_1 Ω) j → real_matrix_bound_condition (blockDiagonal fun _ : Fin 4 => j) (H n)

def computable_factorial_lattice_rank_bound : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, abelian_model_condition n (lattice_rank_condition · (H n).factorial)

def computable_lattice_family_card_bound : Prop := ∃ B : ℕ → ℕ, Computable B ∧ ∀ n, ∃ S : ∀ g, Finset (AddSubgroup (Fin g → ℂ)),
  (∀ g, (S g).card ≤ B n) ∧ abelian_model_condition n fun {g} Λ => ∃ Λ' ∈ S g, lattice_relation Λ Λ'

end NumberFieldEmbeddings_1
