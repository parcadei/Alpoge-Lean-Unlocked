module
public import P.LocalizationRelationOfWeightedSumEqZer_M43082

@[expose] public section

namespace w_arith.V.Bounded_1

open AbcStatement_1 MvPolynomial

def polynomial_field_condition_13 : Prop :=
  ∀ (P : Pair) (A : Subalgebra ℚ P.K), A.FG →
    ∃ g : MvPolynomial (Fin (P.M + 1)) ℚ, aeval P.x g ≠ 0 ∧ A ≤ P.localization_relation_of_weighted_sum_eq_zero g

def polynomial_field_condition_14 : Prop :=
  ∀ (P : Pair) (g h : MvPolynomial (Fin (P.M + 1)) ℚ), aeval P.x (g * h) ≠ 0 → P.localization_relation_of_weighted_sum_eq_zero g ≤ P.localization_relation_of_weighted_sum_eq_zero (g * h)

def polynomial_extension_condition_4 : Prop :=
  ∀ (P : Pair) (g : MvPolynomial (Fin (P.M + 1)) ℚ) (F : Type) [Field F] [CharZero F] (φ ψ : P.localization_relation_of_weighted_sum_eq_zero g →ₐ[ℚ] F),
    (∀ i, φ ⟨P.x i, P.coordinate_mem_localization g i⟩ = ψ ⟨P.x i, P.coordinate_mem_localization g i⟩) → φ = ψ

def polynomial_descent_condition_22 : Prop :=
  ∀ (P : Pair) (m k : ℕ) {N : ℕ} (f : Fin N → P.K) (U V : P.CoordinateSubalgebra f), U.A ≤ V.A →
    ∀ (d : ℕ) (ε : ℝ) (err : ℝ → ℝ), P.coordinate_approximation_condition_1 m k U d ε err → P.coordinate_approximation_condition_1 m k V d ε err

def polynomial_extension_condition_46 : Prop :=
  ∀ (P : Pair) (r : Fin P.n → P.K), AlgebraicIndependent ℚ r →
    Algebra.IsAlgebraic (IntermediateField.adjoin ℚ (Set.range r)) P.K

def intermediate_polynomial_condition_40 : Prop :=
  ∀ (P : Pair) {N : ℕ} (f : Fin (N + 1) → P.K), f 0 ≠ 0 →
    Algebra.IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun i : Fin N => f i.succ / f 0)) P.K →
    ∃ (g : MvPolynomial (Fin (P.M + 1)) ℚ) (D : ℕ) (a : Fin (P.M + 1) → Fin (D + 1) → MvPolynomial (Fin N) ℚ),
      aeval P.x g ≠ 0 ∧ (∀ i, f i ∈ P.localization_relation_of_weighted_sum_eq_zero g) ∧ (f 0)⁻¹ ∈ P.localization_relation_of_weighted_sum_eq_zero g ∧
      (∀ i e, (a i e).totalDegree ≤ D) ∧
      (∀ i, (aeval (fun j : Fin N => f j.succ / f 0) (a i (Fin.last D)))⁻¹ ∈ P.localization_relation_of_weighted_sum_eq_zero g) ∧
      (∀ i, aeval (fun j : Fin N => f j.succ / f 0) (a i (Fin.last D)) ≠ 0) ∧
      ∀ i, ∑ e : Fin (D + 1), aeval (fun j : Fin N => f j.succ / f 0) (a i e) * P.x i ^ (e : ℕ) = 0

end w_arith.V.Bounded_1
