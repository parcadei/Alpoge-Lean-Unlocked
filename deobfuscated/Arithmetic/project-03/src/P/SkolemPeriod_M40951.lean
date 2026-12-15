module
public import P.RecSeq_M00990
public import P.ArithmeticIntegralityProperty_M26121

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField Polynomial

def recurrence_polynomial (N : ℕ) (c : Fin N → ℤ) : ℤ[X] :=
  X ^ N - ∑ i : Fin N, C (c i) * X ^ (Fin.rev i : ℕ)

def satisfies_linear_recurrence {R : Type*} [CommRing R] (N : ℕ) (c : Fin N → ℤ) (s : ℕ → R) : Prop :=
  ∀ k, s (k + N) = ∑ i : Fin N, (c i : R) * s (k + (Fin.rev i : ℕ))

def expPolySum_1 {F : Type*} [Field F] {n : ℕ} (α : Fin n → F) (P : Fin n → F[X]) (k : ℕ) : F :=
  ∑ i, (P i).eval (k : F) * α i ^ k

def positivity_bound {K : Type*} [Field K] (R : ℝ) (x : K) : Prop :=
  IsIntegral ℤ x ∧ ∀ σ : K →+* ℂ, ‖σ x‖ ≤ R

def ZerosPeriodicFrom_1 (f : ℕ → ℤ) (L B : ℕ) : Prop :=
  ∀ k k', B < k → B < k' → k % L = k' % L → (f k = 0 ↔ f k' = 0)

def skolemPeriod_1 (N : ℕ) : ℕ := (torsionBound_1 N.factorial).factorial

def recurrence_length_bound (N M : ℕ) : ℕ := N.factorial * (N ^ N * (M + 1) ^ N) ^ N

def auxiliary_dimension (N M L R : ℕ) : ℕ := N ^ 2 * (M + 1) ^ L * (2 * L) ^ N * R

def recurrence_height_bound (N M : ℕ) : ℕ :=
  auxiliary_dimension N M (skolemPeriod_1 N) (recurrence_length_bound N M)

def skolem_factorial_range_sum (A : ℕ → ℕ → ℕ → ℕ) (N : ℕ) : ℕ :=
  ∑ n ∈ Finset.range (N + 1), ∑ d ∈ Finset.range (N.factorial + 1), A n N d

def auxiliary_size_bound_3 (C : ℕ → ℕ → ℕ) (N : ℕ) : ℕ :=
  ∑ n ∈ Finset.range (N + 1), ∑ d ∈ Finset.range (N.factorial + 1), C n d

def skolem_bound_2 (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (N M : ℕ) : ℕ :=
  skolem_factorial_range_sum A N * (1 + skolemPeriod_1 N * (M + 1) + N * recurrence_height_bound N M +
    auxiliary_size_bound_3 C N * (M + 2)) + recurrence_height_bound N M + 1

def combined_parameter_bound_1 (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (N M : ℕ) : ℕ :=
  ∑ N' ∈ Finset.range (N + 1), skolemPeriod_1 N' * (skolem_bound_2 A C N' M + 1) + N

def combined_degree_bound_of_two_parameters (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (N M : ℕ) : ℕ :=
  combined_parameter_bound_1 A C N M + skolemPeriod_1 N

end w_arith.Roth_1.Subspace_1
