module
public import P.MatrixOrbitCondition_M22951

@[expose] public section

namespace Corollaries_1.zilber_pink_conjecture_1

open AbcStatement_1 Real Module Matrix
open scoped Classical

def explicit_weierstrass_prime_bounds : Prop := weierstrass_bound_at (10 ^ 700) 120 ∧ weierstrass_conductor_bound (10 ^ 700) 120

variable {p : ℕ}

noncomputable def scaled_period_vector (Λ : PeriodPair) (a : Fin 2 → ZMod p) : ℂ :=
  ((a 0).val * Λ.ω₁ + (a 1).val * Λ.ω₂) / p

noncomputable def period_matrix_sum [NeZero p] (Λ : PeriodPair) (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (z : Fin 2 → ℂ) : ℂ :=
  ∑ m, c m * ∏ i, Λ.weierstrassP (z i + scaled_period_vector Λ (m i))

noncomputable def period_matrix_sum_1 [NeZero p] (Λ : PeriodPair) (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (v : Fin 2 → ℂ) (k : ℕ) : ℂ :=
  iteratedDeriv k (fun t : ℂ => period_matrix_sum Λ c (![Λ.ω₁ / 2, Λ.ω₂ / 2] + t • v)) 0

def WeightedLatticeBasis (Λ : PeriodPair) : Prop := ‖Λ.ω₁‖ ≤ ‖Λ.ω₂‖ ∧ |(Λ.ω₂ / Λ.ω₁).re| ≤ 1 / 2

def period_pair_condition_2 (Λ : PeriodPair) : Prop :=
  ∀ α : ℂ, (∀ ω ∈ Λ.lattice, α * ω ∈ Λ.lattice) → ∃ n : ℤ, α = n

def reduction_elimination_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (A : AddSubgroup (Matrix (Fin 2) (Fin 2) (ZMod p)))
    (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (T : ℕ), 3 ≤ p → period_pair_condition_2 Λ → c ≠ 0 →
    (∀ a ∈ A, ∀ m, c (m + a) = c m) → 1 ≤ T → (∀ v, ∀ k < 10 * T, period_matrix_sum_1 Λ c v k = 0) →
      Nat.card A * T ^ 2 ≤ (300 * p ^ 2) ^ 2 ∨ ∃ ν : Fin 2 → ℤ, IsCoprime (ν 0) (ν 1) ∧
        max (ν 0).natAbs (ν 1).natAbs ^ 2 *
          {v | ∃ a ∈ A, v = (fun i => (ν i : ZMod p)) ᵥ* a}.ncard * T ≤ 300 * p ^ 2

def exists_int_relation_period_matrix_sums : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (N T : ℕ) (l : ℝ)
    (c : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ), 3 ≤ p → 10 ^ 8 ≤ l → WeightedLatticeBasis Λ →
    ‖Λ.ω₂ / Λ.ω₁‖ ≤ l → ‖Λ.ω₁‖⁻¹ ≤ exp (l / 100) → (p : ℝ) ≤ exp (l / 100) → l ^ 15 ≤ T → T ≤ p ^ 2 →
    N ≤ p ^ 4 → T ^ 2 ≤ 10 ^ 13 * N → (∀ i m, c i (m + 1) = c i m) → (∀ i m, ‖c i m‖ ≤ exp l) →
    (∀ b : Fin N → ℤ, (∀ i, |b i| ≤ 2 ^ T) → ∀ a ≤ T, ∀ k < T,
      period_matrix_sum_1 Λ (∑ i, (b i : ℂ) • c i) ![1, (a : ℕ)] k = 0 ∨
        exp (-(l ^ 2 * T / 10)) ≤ ‖period_matrix_sum_1 Λ (∑ i, (b i : ℂ) • c i) ![1, (a : ℕ)] k‖) →
      ∃ b : Fin N → ℤ, b ≠ 0 ∧ ∀ v, ∀ k < T, period_matrix_sum_1 Λ (∑ i, (b i : ℂ) • c i) v k = 0

abbrev Algebraic_1 : Type := algebraicClosure ℚ ℂ

noncomputable def torsion_period_value (Λ : PeriodPair) (h : Fin 2 → ZMod 2) (a : Fin 2 → ZMod p) : ℂ :=
  scaled_period_vector Λ h + scaled_period_vector Λ a

def period_pair_residue_matrix_condition (L : IntermediateField ℚ Algebraic_1) (j : L) (Λ : PeriodPair)
    (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) : Prop :=
  Λ.g₂ ^ 3 - 27 * Λ.g₃ ^ 2 = 6 ^ 12 ∧ ((j : Algebraic_1) : ℂ) * 108 ^ 3 = Λ.g₂ ^ 3 ∧
  (∃ u v : L, ((u : Algebraic_1) : ℂ) = Λ.g₂ ∧ ((v : Algebraic_1) : ℂ) = Λ.g₃) ∧
  ∃ x y : (Fin 2 → ZMod 2) → (Fin 2 → ZMod p) → Algebraic_1,
    (∀ h a, (x h a : ℂ) = Λ.weierstrassP (torsion_period_value Λ h a) ∧
      (y h a : ℂ) = Λ.derivWeierstrassP (torsion_period_value Λ h a)) ∧
    ∀ σ ∈ L.fixingSubgroup, ∃ g ∈ A, IsUnit g ∧ ∀ h a,
      σ (x h a) = x h (a ᵥ* g) ∧ σ (y h a) = y h (a ᵥ* g)

def residue_matrix_fiber (ν : Fin 2 → ZMod p) : Set (Matrix (Fin 2) (Fin 2) (ZMod p)) := {a | ∃ t : ZMod p, ν ᵥ* a = t • ν}

def matrix_orbit (J : Matrix (Fin 2) (Fin 2) (ZMod p)) : Set (Matrix (Fin 2) (Fin 2) (ZMod p)) :=
  {a | ∃ s t : ZMod p, a = s • 1 + t • J}

def matrix_subset_condition (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) : Prop :=
  (∃ ν, ν ≠ 0 ∧ A = residue_matrix_fiber ν) ∨ ∃ J, zmod_two_by_two_matrix_condition J ∧ A = matrix_orbit J

noncomputable def eval_weighted_homogeneous_scale (d : ℕ) (h : ℝ) (p : ℕ) : ℝ := 10 ^ 8 + 10 ^ 4 * d * (h + log p + 1)

def prime_le_weighted_scale_pow : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ Algebraic_1) [NumberField L] (j : L) (Λ : PeriodPair)
    (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))), WeightedLatticeBasis Λ → period_pair_condition_2 Λ →
    matrix_subset_condition A → period_pair_residue_matrix_condition L j Λ A → (p : ℝ) ≤ eval_weighted_homogeneous_scale (finrank ℚ L) (ht j) p ^ 30

end Corollaries_1.zilber_pink_conjecture_1
