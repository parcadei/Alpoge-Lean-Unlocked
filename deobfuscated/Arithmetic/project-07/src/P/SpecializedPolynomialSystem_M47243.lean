module
public import P.LocalCoordinateWeight_M31874
public import Mathlib.RingTheory.KrullDimension.Basic

@[expose] public section

noncomputable section
namespace w_arith.PolynomialMeasure_10.CoreHypotheses
open MvPolynomial w_arith.V.EffectiveForm_1 Corollaries_1.DifferentialMatrixModel w_arith.PolynomialMeasure_10.Fra_100

def is_integral_solution {m : ℕ} (I : Set (MvPolynomial (Fin m) ℚ)) (x : Fin m → ℤ) : Prop :=
  ∃ p : Fin m → Polynomial ℚ, (∃ i, 0 < (p i).natDegree) ∧ (∀ i, (p i).eval 0 = x i) ∧
    ∀ F ∈ I, aeval p F = 0

def nat_sequence_growth_condition (V : ℕ → ℕ) : Prop := ∀ n m : ℕ, m ≤ n → ∀ X ≥ (1 : ℝ), ∀ (I : Set (MvPolynomial (Fin m) ℚ))
  (T : Finset (Fin m → ℤ)), (∀ F ∈ I, F.totalDegree ≤ n) →
    ringKrullDim (MvPolynomial (Fin m) ℚ ⧸ Ideal.span I) ≤ 1 →
    (∀ x ∈ T, (∀ i, |(x i : ℝ)| ≤ X) ∧ (∀ F ∈ I, aeval (fun i => (x i : ℚ)) F = 0) ∧ ¬ is_integral_solution I x) →
      (T.card : ℝ) ≤ V n * X ^ (1 / (n + 1) : ℝ)

variable {Z : Type} {r s : ℕ}

def specialized_polynomial_system (ρ : Fin s → MvPolynomial (Z ⊕ (Fin r ⊕ Fin s)) ℤ) (z : Z → ℚ) (H : MvPolynomial (Fin r) ℚ) :
    Set (MvPolynomial (Fin (r + s)) ℚ) :=
  insert (rename (fun a => finSumFinEquiv (.inl a)) H)
    (Set.range fun i => rename finSumFinEquiv (aeval (Sum.elim (fun j => C (z j)) X) (ρ i)))

def rational_family_bound (G : ℕ → ℕ) (g : ℕ) (z : Z → ℚ) [Fintype Z] (m : ℕ) (X : ℝ) : ℝ :=
  (1 / (g + 1) : ℝ) * (∑ j, Height.logHeight₁ (z j) + m * Real.log X) + G (g + 1)

def multivariate_degree_condition : Prop := ∀ (G V : ℕ → ℕ), linear_ideal_degree_growth_condition G → nat_sequence_growth_condition V → ∀ (g r s : ℕ) (Z : Type) [Fintype Z]
  (ρ : Fin s → MvPolynomial (Z ⊕ (Fin r ⊕ Fin s)) ℤ) (z : Z → ℚ) (X : ℝ) (T : Finset (Fin r ⊕ Fin s → ℤ)),
    Fintype.card (Z ⊕ (Fin r ⊕ Fin s)) ≤ g → (∀ i, Bounded_1 g (ρ i)) → 1 ≤ X →
    (∀ x ∈ T, ∀ l, |(x l : ℝ)| ≤ X) → (∀ x ∈ T, ∃ v, polynomial_direction_condition_2 ρ z (fun l => (x l : ℚ)) v) →
    (∀ x ∈ T, ∀ v, polynomial_direction_condition_2 ρ z (fun l => (x l : ℚ)) v → ∃ (I : Fin r → Fin r ⊕ Fin s)
      (b : Nat.Primes → Fin r → Fin r ⊕ Fin s), coordinate_minor (fun l => (x l : ℚ)) v I ≠ 0 ∧
        (∀ q, coordinate_minor (fun l => (x l : ℚ)) v (b q) ≠ 0) ∧
        rational_family_bound G g z (r + s) X < local_coordinate_weight z (fun l => (x l : ℚ)) v I b) →
    (∀ H : MvPolynomial (Fin r) ℚ, H ≠ 0 → H.totalDegree ≤ G g →
      ringKrullDim (MvPolynomial (Fin (r + s)) ℚ ⧸ Ideal.span (specialized_polynomial_system ρ z H)) ≤ 1 ∧
      ∀ x ∈ T, eval (fun a => (x (.inl a) : ℚ)) H = 0 →
        ¬ is_integral_solution (specialized_polynomial_system ρ z H) fun m => x (finSumFinEquiv.symm m)) →
      (T.card : ℝ) ≤ V (G g + g) * X ^ (1 / (G g + g + 1) : ℝ)

def polynomial_krull_dimension_bound : Prop := padic_norm_polynomial_condition → multivariate_degree_condition

end w_arith.PolynomialMeasure_10.CoreHypotheses
