import P.Core_M92971
import P.WeightedDegreeSequenceCondition_M01073
import P.EventuallyReduceMulSpanPow_M70710
set_option autoImplicit false
open IntermediateField E291425 PolynomialExtensions_1 WeierstrassCoordinates_1 IntegralPolynomials.EffectiveForm_1 MvPolynomial
open Fintype (card)
open scoped Classical
noncomputable section
namespace FieldCoordinates_2
namespace Mie_100
variable {σ κ ι : Type} {e g : ℕ}
theorem polynomial_growth_le_envelope {P : MvPolynomial σ ℤ} (l : e ≤ g) (h : Bounded_1 e P) : Bounded_1 g P := ArithmeticPolynomials_5.B.Z.bounded_mv_polynomial_mono h l
theorem polynomial_sum_bound {s : Finset ι} {f : ι → MvPolynomial σ ℤ} (h : ∀ a ∈ s, Bounded_1 e (f a)) : Bounded_1 (e + s.card) (∑ a ∈ s, f a) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨by simp, by simp⟩
  | cons a s m ih =>
    rw [Finset.sum_cons, Finset.card_cons, ← add_assoc]
    exact (ArithmeticPolynomials_5.block_diagonal_adjoint σ σ (e + s.card) (e + s.card) _ _).2.2.2.2.2.1 (polynomial_growth_le_envelope le_self_add (h a (by simp))) (ih fun b k => h b (by simp [k]))
theorem ultrametric_theta_torsion_criterion [Fintype σ] {Q : MvPolynomial σ Alg_100} (h : Q.totalDegree ≤ e) : Q.support.card ≤ (e + 1) ^ card σ :=
  (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ => Finset.range (e + 1)) (fun m : σ →₀ ℕ => (m : σ → ℕ))
    (fun m k => Finset.mem_coe.2 <| Fintype.mem_piFinset.2 fun i =>
    Finset.mem_range.2 (Nat.lt_succ_of_le ((monomial_le_degreeOf i k).trans ((degreeOf_le_totalDegree Q i).trans h))))
    DFunLike.coe_injective.injOn).trans_eq (by simp)
theorem bounded_rename_monomial_mul_var (m : σ →₀ ℕ) (h : (m.sum fun _ e => e) ≤ e) (v : σ → κ) (c : κ) : Bounded_1 (e + 1) (rename v (monomial m 1) * X c) :=
  ArithmeticPolynomials_5.B.Z.matrix_bound_mul_1 (ArithmeticPolynomials_5.B.Z.bounded_mv_polynomial_rename ⟨(totalDegree_monomial m one_ne_zero).trans_le h, by simp [support_monomial, Nat.one_le_two_pow]⟩ v) (ArithmeticPolynomials_5.B.Z.variable_degree_and_coeff_sum_le c)
end Mie_100
open Mie_100
end FieldCoordinates_2
