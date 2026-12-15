import P.ExistsMonicDivisionDegreeBound_M40876

noncomputable section
namespace ExplicitBounds_1.ArithmeticCoordinates
open w_arith w_arith.D
open NumberField Polynomial

def binary_nat_function_condition_1 (cS : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N m a : ℕ) (F : Type) [Field F] [NumberField F], 2 ≤ N → 3 ≤ a * (N - 1) →
      (m = a * N ∨ m + 1 = a * N) →
    ∀ f : F[X], Squarefree f → f.natDegree = m →
      ∃ (G : (OrthogonalTripotentDecomposition F)[X]) (α β : F) (lam : OrthogonalTripotentDecomposition F), Data_1 a N G α β lam ∧
        bivariate_coefficient_height G + AbcStatement_1.ht α + AbcStatement_1.ht β + hP_1 lam ≤ cS N m * (1 + hU_1 f) ∧
        ∀ s t : F, s ^ N = f.eval t → G.eval₂ (MvPolynomial.eval ![1, t]) s = 0

def scaled_observable_family_condition (scaled_observable_family : ℕ → ℕ) : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F] [NumberField F], 4 ≤ N → ∀ G : MvPolynomial (Fin 3) F, Smooth_1 N G →
    ∃ (G' : (OrthogonalTripotentDecomposition F)[X]) (α β : F) (lam : OrthogonalTripotentDecomposition F), Data_1 1 N G' α β lam ∧
      bivariate_coefficient_height G' + AbcStatement_1.ht α + AbcStatement_1.ht β + hP_1 lam ≤ scaled_observable_family N * (1 + hP_1 G) ∧
      ∀ P : Fin 3 → F, P ≠ 0 → MvPolynomial.eval P G = 0 → ∀ i j, P i ≠ 0 →
        AbcStatement_1.ht (P j / P i) ≤ scaled_observable_family N * (1 + hP_1 G) ∨
        ∃ s t : F, G'.eval₂ (MvPolynomial.eval ![1, t]) s = 0 ∧ AbcStatement_1.ht (P j / P i) ≤
            scaled_observable_family N * (1 + hP_1 G + AbcStatement_1.ht t)

end ExplicitBounds_1.ArithmeticCoordinates
