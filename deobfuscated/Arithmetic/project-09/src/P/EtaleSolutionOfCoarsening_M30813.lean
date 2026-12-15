module
public import Mathlib

@[expose] public section

noncomputable section
namespace w_arith.V.weighted_order_bound
open Module

def hilbert_growth_and_card_bound {F ι κ : Type} [Field F] [Fintype κ] [DecidableEq κ] (w : AbsoluteValue F ℝ) (A : ι → κ → F) : ℝ :=
  ⨆ f : κ → ι, w (Matrix.of fun b a => A (f b) a).det

open Classical in
def etale_solution_of_coarsening {F : Type} [Field F] (w : AbsoluteValue F ℝ) (N : ℝ) : ℝ := if IsNonarchimedean w then 1 else N

def determinant_product_lower_bounds : Prop := ∀ (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ],
  ∃ N : ℝ, ∀ (F : Type) [Field F] (w : AbsoluteValue F ℝ) (A : ι → κ ⊕ μ → F), 0 < hilbert_growth_and_card_bound w A →
    ∃ (P : Matrix κ κ F) (Q : Matrix κ μ F) (R : Matrix μ μ F) (c : Matrix μ ι F),
      (∀ α a, w ((Matrix.of A * Matrix.fromBlocks P Q 0 R) α a) ≤ 1) ∧ (∀ b α, w (c b α) ≤ etale_solution_of_coarsening w N) ∧
      c * (Matrix.of A * Matrix.fromBlocks P Q 0 R) = Matrix.fromCols 0 1 ∧
      1 ≤ hilbert_growth_and_card_bound w (fun α => A α ∘ .inl) * w P.det ∧ 1 ≤ hilbert_growth_and_card_bound w A * (w P.det * w R.det)

def absolute_independence_condition : Prop := ∀ (ι κ μ τ : Type) [Fintype ι] [Fintype κ] [Fintype μ] [Fintype τ] [DecidableEq κ]
  [DecidableEq μ], ∃ N : ℝ, ∀ (F : Type) [Field F] (w : AbsoluteValue F ℝ) (A : ι → κ ⊕ μ → F) (c : μ → τ → F)
    (l : τ → ι), 0 < hilbert_growth_and_card_bound w A → (∀ b t, w (c b t) ≤ 1) → (∀ b a, ∑ t, c b t * A (l t) (.inl a) = 0) →
    w (Matrix.of fun b a => ∑ t, c b t * A (l t) (.inr a)).det * hilbert_growth_and_card_bound w (fun α => A α ∘ .inl) ≤
      etale_solution_of_coarsening w N * hilbert_growth_and_card_bound w A

def absolute_independence_hypothesis : Prop := ∀ (ι κ μ τ : Type) [Fintype ι] [Fintype κ] [Fintype μ] [Fintype τ] [DecidableEq κ]
  [DecidableEq μ], ∃ N : ℝ, ∀ (F : Type) [Field F] (w : AbsoluteValue F ℝ) (A : ι → κ ⊕ μ → F) (c : τ → F)
    (l r : τ → ι), 0 < hilbert_growth_and_card_bound w A → (∀ t, w (c t) ≤ 1) →
    (∀ a x, ∑ t, c t * A (l t) (.inl a) * A (r t) x = 0 ∧ ∑ t, c t * A (l t) x * A (r t) (.inl a) = 0) →
    w (Matrix.of fun a b => ∑ t, c t * A (l t) (.inr a) * A (r t) (.inr b)).det * hilbert_growth_and_card_bound w (fun α => A α ∘ .inl) ^ 2 ≤
      etale_solution_of_coarsening w N * hilbert_growth_and_card_bound w A ^ 2

def absolute_independence_property : Prop := ∀ (ι ι' κ κ' μ : Type) [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]
  [DecidableEq κ] [DecidableEq κ'] [DecidableEq μ], ∃ N : ℝ, ∀ (F : Type) [Field F] (w : AbsoluteValue F ℝ)
    (A : ι → κ ⊕ μ → F) (A' : ι' → κ' ⊕ μ → F) (j : ι → ι') (m : κ → κ' → F), 0 < hilbert_growth_and_card_bound w A → 0 < hilbert_growth_and_card_bound w A' →
    (∀ α a', A' (j α) (.inl a') = ∑ a, A α (.inl a) * m a a') → (∀ α b, A' (j α) (.inr b) = A α (.inr b)) →
    hilbert_growth_and_card_bound w A * hilbert_growth_and_card_bound w (fun α => A' α ∘ .inl) ≤ etale_solution_of_coarsening w N * (hilbert_growth_and_card_bound w A' * hilbert_growth_and_card_bound w fun α => A α ∘ .inl)

def bounded_independent_integer_vectors : Prop := ∀ (r : ℕ) (N : Seminorm ℝ (Fin r → ℝ)) (ε : ℝ), 0 < ε → (∀ x, N x = 0 → x = 0) →
  (∀ θ : Fin r → ℤ, θ ≠ 0 → ∃ x, N x ≤ 1 ∧ ε ≤ |∑ a, θ a * x a|) →
  ∃ e : Fin r → Fin r → ℤ, (Matrix.of e).det ≠ 0 ∧ ∀ b, N (fun a => e b a) ≤ 3 ^ r / ε

def exists_simultaneous_padic_basis_change : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (M : Nat.Primes → Matrix κ κ ℚ),
  (Set.range M).Finite → (∀ q, (M q).det ≠ 0) → ∃ B : Matrix κ κ ℚ, B.det ≠ 0 ∧
    ∀ (q : Nat.Primes) a b, padicNorm q ((M q * B) a b) ≤ 1 ∧ padicNorm q ((M q * B)⁻¹ a b) ≤ 1

def small_dual_vector_or_bounded_matrix : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (M : Nat.Primes → Matrix κ κ ℚ)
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

def absolute_value_independence_condition : Prop := ∀ (K ι : Type) [Field K] [CharZero K] [Fintype ι] (f g : ι → K) (v h : Derivation ℚ K K),
  reflected_polynomial_derivation_bound f g v = 0 → reflected_polynomial_derivation_bound f g h = 0 → reflected_polynomial_derivation_bound f g ⁅v, h⁆ = alternating_log_derivation_pairing f g v h

def absolute_value_linear_condition : Prop := ∀ (K ι : Type) [Field K] [CharZero K] [Fintype ι] (W : Submodule K (Derivation ℚ K K))
  (f g : ι → K), derivation_subspace_condition W → (∃ i, g i = 1) → (∀ y : ι → K, ∃ v ∈ W, ∀ i, v (f i) / f i = y i) →
  (∀ v ∈ W, (∀ i, v (f i) / f i = 0 ∧ v (g i) = 0) → v = 0) →
  ∃ (r c : ℕ) (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ K K), r < Fintype.card ι ∧ c + 2 ≤ 2 * Fintype.card ι ∧
    LinearIndependent K b ∧ Submodule.span K (Set.range b) = W ∧
    derivation_subspace_condition (Submodule.span K (Set.range fun a => b (.inl (.inl a)))) ∧ (∀ x, reflected_polynomial_derivation_bound f g (b (.inl x)) = 0) ∧
    reflected_polynomial_derivation_bound f g (b (.inr ())) ≠ 0 ∧ (∀ a x, reflected_polynomial_derivation_bound f g ⁅b (.inl (.inl a)), b (.inl x)⁆ = 0) ∧
    (Matrix.of fun a a' => reflected_polynomial_derivation_bound f g ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det ≠ 0

def polynomial_solution_condition_1 : Prop := determinant_product_lower_bounds → absolute_independence_condition ∧ absolute_independence_hypothesis ∧ absolute_independence_property
def valued_independence_condition_1 : Prop := bounded_independent_integer_vectors → exists_simultaneous_padic_basis_change → small_dual_vector_or_bounded_matrix
def valued_independence_hypothesis : Prop := absolute_value_independence_condition → absolute_value_linear_condition

end w_arith.V.weighted_order_bound
