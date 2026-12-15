import Mathlib
import P.EtaleSolution_M71087

noncomputable section
namespace w_arith.D
open NumberField Polynomial

abbrev OrthogonalTripotentDecomposition (F : Type) [Field F] := MvPolynomial (Fin 2) F

section Defs
variable {F : Type} [Field F]

end Defs

section number_field_zeta_condition
variable {F : Type} [Field F] [NumberField F]
def hP_1 {σ : Type} (P : MvPolynomial σ F) : ℝ := ∑ m ∈ P.support, AbcStatement_1.ht (P.coeff m)
end number_field_zeta_condition

end w_arith.D

end

noncomputable section
namespace w_arith.D
open Polynomial

section Weight
variable {K : Type} [Field K]

def polynomial_order_condition_1 (a : ℕ) (n : ℤ) (u : (OrthogonalTripotentDecomposition K)[X]) : Prop :=
  ∀ i : ℕ, (u.coeff i).IsWeightedHomogeneous (fun _ => (1 : ℤ)) (n - a * i)

namespace polynomial_order_condition_1
variable {a : ℕ}

private theorem valuation_base_change_of_order_one (m : ℤ) (p : OrthogonalTripotentDecomposition K) :
    p ∈ MvPolynomial.weightedHomogeneousSubmodule K (fun _ => (1 : ℤ)) m ↔
      p.IsWeightedHomogeneous (fun _ => (1 : ℤ)) m :=
  MvPolynomial.mem_weightedHomogeneousSubmodule K _ m p

theorem exists_bounded_local_ideal_expansion (n : ℤ) : polynomial_order_condition_1 a n (0 : (OrthogonalTripotentDecomposition K)[X]) := by
  intro i d hd
  simp at hd

theorem mul {n m : ℤ} {u v : (OrthogonalTripotentDecomposition K)[X]} (hu : polynomial_order_condition_1 a n u) (wed_100 : polynomial_order_condition_1 a m v) :
    polynomial_order_condition_1 a (n + m) (u * v) := by
  intro k
  rw [coeff_mul, ← valuation_base_change_of_order_one]
  refine Submodule.sum_mem _ fun x hx => ?_
  have hxk : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have he : n + m - a * (k : ℤ) = (n - a * (x.1 : ℤ)) + (m - a * (x.2 : ℤ)) := by
    rw [← hxk]; push_cast; ring
  rw [valuation_base_change_of_order_one, he]
  exact (hu x.1).mul (wed_100 x.2)

end polynomial_order_condition_1

end Weight

end w_arith.D

end
