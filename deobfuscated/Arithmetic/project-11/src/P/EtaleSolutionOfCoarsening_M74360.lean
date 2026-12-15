import Mathlib

section

noncomputable section
namespace ExplicitBounds_1.LocalArithmetic_1
open Module

def hilbert_growth_and_card_bound {F ι κ : Type} [Field F] [Fintype κ] [DecidableEq κ] (w : AbsoluteValue F ℝ)
    (A : ι → κ → F) : ℝ :=
  ⨆ f : κ → ι, w (Matrix.of fun b a => A (f b) a).det

open Classical in
def etale_solution_of_coarsening {F : Type} [Field F] (w : AbsoluteValue F ℝ) (N : ℝ) : ℝ :=
  if IsNonarchimedean w then 1 else N

def bounded_independent_integer_vectors : Prop := ∀ (r : ℕ) (N : Seminorm ℝ (Fin r → ℝ)) (ε : ℝ), 0 < ε →
  (∀ x, N x = 0 → x = 0) → (∀ θ : Fin r → ℤ, θ ≠ 0 → ∃ x, N x ≤ 1 ∧ ε ≤ |∑ a, θ a * x a|) →
  ∃ e : Fin r → Fin r → ℤ, (Matrix.of e).det ≠ 0 ∧ ∀ b, N (fun a => e b a) ≤ 3 ^ r / ε

def exists_simultaneous_padic_basis_change : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (M : Nat.Primes → Matrix κ κ ℚ),
  (Set.range M).Finite → (∀ q, (M q).det ≠ 0) → ∃ B : Matrix κ κ ℚ, B.det ≠ 0 ∧
    ∀ (q : Nat.Primes) a b, padicNorm q ((M q * B) a b) ≤ 1 ∧ padicNorm q ((M q * B)⁻¹ a b) ≤ 1

def small_dual_vector_or_bounded_matrix : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ]
    (M : Nat.Primes → Matrix κ κ ℚ)
  (M' : Matrix κ κ ℚ) (ε : ℝ), (Set.range M).Finite → (∀ q, (M q).det ≠ 0) → M'.det ≠ 0 → 0 < ε →
  (∃ θ : κ → ℚ, θ ≠ 0 ∧ (∀ (q : Nat.Primes) a, padicNorm q (Matrix.vecMul θ (M q)⁻¹ a) ≤ 1) ∧
    ∀ a, |((Matrix.vecMul θ M'⁻¹ a : ℚ) : ℝ)| ≤ ε) ∨
  ∃ e : Matrix κ κ ℚ, e.det ≠ 0 ∧ (∀ (q : Nat.Primes) a b, padicNorm q ((M q * e) a b) ≤ 1) ∧
    ∀ a b, |(((M' * e) a b : ℚ) : ℝ)| ≤ 3 ^ Fintype.card κ / ε

section
variable {K ι : Type} [Field K] [CharZero K] [Fintype ι]
def reflected_polynomial_derivation_bound (f g : ι → K) (v : Derivation ℚ K K) : K := ∑ i, g i * (v (f i) / f i)
def alternating_log_derivation_pairing (f g : ι → K) (v h : Derivation ℚ K K) : K :=
  ∑ i, (h (g i) * (v (f i) / f i) - v (g i) * (h (f i) / f i))
def derivation_subspace_condition (W : Submodule K (Derivation ℚ K K)) : Prop := ∀ v ∈ W, ∀ h ∈ W, ⁅v, h⁆ ∈ W
end

def absolute_value_independence_condition : Prop := ∀ (K ι : Type) [Field K] [CharZero K] [Fintype ι] (f g : ι → K)
  (v h : Derivation ℚ K K), reflected_polynomial_derivation_bound f g v = 0 → reflected_polynomial_derivation_bound f g h = 0 → reflected_polynomial_derivation_bound f g ⁅v, h⁆ =
      alternating_log_derivation_pairing f g v h

def absolute_value_linear_condition : Prop := ∀ (K ι : Type) [Field K] [CharZero K] [Fintype ι]
    (W : Submodule K (Derivation ℚ K K))
  (f g : ι → K), derivation_subspace_condition W → (∃ i, g i = 1) → (∀ y : ι → K, ∃ v ∈ W, ∀ i, v (f i) / f i = y i) →
  (∀ v ∈ W, (∀ i, v (f i) / f i = 0 ∧ v (g i) = 0) → v = 0) →
  ∃ (r c : ℕ) (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ K K), r < Fintype.card ι ∧ c + 2 ≤
    2 * Fintype.card ι ∧ LinearIndependent K b ∧ Submodule.span K (Set.range b) = W ∧
    derivation_subspace_condition (Submodule.span K (Set.range fun a => b (.inl (.inl a)))) ∧
        (∀ x, reflected_polynomial_derivation_bound f g (b (.inl x)) = 0) ∧
    reflected_polynomial_derivation_bound f g (b (.inr ())) ≠ 0 ∧ (∀ a x, reflected_polynomial_derivation_bound f g ⁅b (.inl (.inl a)), b (.inl x)⁆ = 0) ∧
    (Matrix.of fun a a' => reflected_polynomial_derivation_bound f g ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det ≠ 0

def valued_independence_condition_1 : Prop := bounded_independent_integer_vectors → exists_simultaneous_padic_basis_change → small_dual_vector_or_bounded_matrix
def valued_independence_hypothesis : Prop := absolute_value_independence_condition → absolute_value_linear_condition

end ExplicitBounds_1.LocalArithmetic_1
