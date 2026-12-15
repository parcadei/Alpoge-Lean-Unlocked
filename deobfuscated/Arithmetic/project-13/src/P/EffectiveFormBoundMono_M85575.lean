import P.InvariantSiegelFamily_M82205
import P.ExistsValuationAdaptedCoordinates_M61759

section

noncomputable section
namespace w_arith.V.EffectiveForm_1.Pol_100
open MvPolynomial

namespace mv_polynomial_relation_condition_2

theorem bounded_add_2 {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded_1 g P)
    (hQ : Bounded_1 g Q) :
    Bounded_1 (g + 1) (P + Q) := by
  refine ⟨(totalDegree_add P Q).trans (max_le (hP.1.trans (Nat.le_succ g))
      (hQ.1.trans (Nat.le_succ g))), ?_⟩
  have h := w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height_add_le P Q
  have h' : w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height P + w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height Q ≤ 2 ^ (g + 1) := by
    have := Nat.add_le_add hP.2 hQ.2
    rw [pow_succ]
    unfold w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height
    omega
  exact h.trans h'

theorem mv_polynomial_mul_bounded_add {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded_1 g P)
    (hQ : Bounded_1 g' Q) :
    Bounded_1 (g + g') (P * Q) := by
  refine ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1), ?_⟩
  refine (w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height_mul_le P Q).trans ?_
  rw [pow_add]
  exact Nat.mul_le_mul hP.2 hQ.2

theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded_1 g P) :
    Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

end mv_polynomial_relation_condition_2

end w_arith.V.EffectiveForm_1.Pol_100
