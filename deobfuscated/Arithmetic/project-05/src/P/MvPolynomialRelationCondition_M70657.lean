module
public import P.InvariantSiegelFamily_M34407

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.Pol_100
open MvPolynomial

def alg_size_arithmetic_closure : Prop := ∀ {τ K : Type} [Field K] (y : τ → K) (g : ℕ) (a : K),
  (Alg_102 g y a → Alg_102 g y (-a) ∧ Alg_102 (2 * g) y a⁻¹) ∧ (∀ i, Alg_102 1 y (y i)) ∧
    ∀ m : ℤ, m.natAbs ≤ 2 ^ g → Alg_102 (g + 1) y (m : K)

def exists_bounded_monic_relation_after_scaling : Prop := ∀ (E : FinitelyIndexedField) (g : ℕ) (a : E.K), Alg_102 g E.y a →
  ∃ (c : MvPolynomial E.τ ℤ) (W : Polynomial (MvPolynomial E.τ ℤ)), Bounded_1 g c ∧ aeval E.y c ≠ 0 ∧ W.Monic ∧
    height_polynomial_bound (g * g) W ∧ W.eval₂ (aeval E.y).toRingHom (aeval E.y c * a) = 0

def polynomial_specialization_condition_50 : Prop := ∀ {τ ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (MvPolynomial τ ℤ)) (s : ℕ),
  (∀ i j, Bounded_1 s (M i j)) → height_polynomial_bound ((Fintype.card ι + s + 1) ^ 2) M.charpoly

def mv_polynomial_relation_condition_2 : Prop := ∀ {τ K : Type} [Field K] (y : τ → K) (n : ℕ) (V W : Polynomial (MvPolynomial τ ℤ))
  (α β : K), V.Monic → W.Monic → height_polynomial_bound n V → height_polynomial_bound n W → V.eval₂ (aeval y).toRingHom α = 0 →
    W.eval₂ (aeval y).toRingHom β = 0 → ∃ (N : ℕ) (S P : Matrix (Fin N) (Fin N) (MvPolynomial τ ℤ)), N ≤ n ^ 2 ∧
      (∀ i j, Bounded_1 (2 * n) (S i j) ∧ Bounded_1 (2 * n) (P i j)) ∧
      S.charpoly.eval₂ (aeval y).toRingHom (α + β) = 0 ∧ P.charpoly.eval₂ (aeval y).toRingHom (α * β) = 0

def alg_of_size_of_scaled_root : Prop := ∀ {τ K : Type} [Field K] (y : τ → K) (s : ℕ) (c : MvPolynomial τ ℤ)
  (W : Polynomial (MvPolynomial τ ℤ)) (x : K), Bounded_1 s c → aeval y c ≠ 0 → W.Monic → height_polynomial_bound s W →
    W.eval₂ (aeval y).toRingHom (aeval y c * x) = 0 → Alg_102 ((s + 2) ^ 2) y x

def matrix_polynomial_estimate_2 : Prop :=
  alg_size_arithmetic_closure → exists_bounded_monic_relation_after_scaling → polynomial_specialization_condition_50 → mv_polynomial_relation_condition_2 → alg_of_size_of_scaled_root → integral_subfield_condition_of_lift

end w_arith.V.EffectiveForm_1.Pol_100
