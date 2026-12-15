import P.IntegerLogSizeInfinitePlaceLaws_M20832

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField
open w_arith.E.finsupp_integer_weight_compatibility (packing_parameter_bound_1 exists_integral_lift_of_integer)

namespace PolynomialSolutions

theorem lift_le_mul_sq {ι : Type} (n k : ℕ) (τ : ι → ℝ) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) (l : ι) :
    exists_integral_lift_of_integer n k τ l ≤ (n + 1) * k ^ 2 := by
  unfold exists_integral_lift_of_integer packing_parameter_bound_1
  rw [Nat.ceil_le]
  have h := (hτ l).2
  push_cast
  nlinarith [(hτ l).1, show (0 : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 by positivity]

theorem weight_le_constant_mul_degree {ι : Type} (w : ι → ℕ) (C : ℕ) (hw : ∀ l, w l ≤ C) (a : ι →₀ ℕ) :
    Finsupp.weight w a ≤ C * a.sum fun _ e => e := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [smul_eq_mul, mul_comm C]
  exact Nat.mul_le_mul_left _ (hw l)

end PolynomialSolutions

open PolynomialSolutions in
theorem number_field_weight_estimate : section_condition := by
  intro F _ _ ι κ n k τ ρ R _ σ hτ exists_weighted_homogeneous_monic_relation i
  have hsub := support_map_subset σ (ρ i)
  refine ⟨?_, fun a ha => ?_, ?_⟩
  · exact Finset.sup_le fun a ha => (le_totalDegree (hsub ha)).trans (exists_weighted_homogeneous_monic_relation i)
  · exact Finset.le_sup (f := fun a => Finsupp.weight (exists_integral_lift_of_integer n k τ) a) (hsub ha)
  · refine Finset.sup_le fun a ha => ?_
    calc Finsupp.weight (exists_integral_lift_of_integer n k τ) a ≤ (n + 1) * k ^ 2 * a.sum fun _ e => e :=
          weight_le_constant_mul_degree _ _ (lift_le_mul_sq n k τ hτ) a
      _ ≤ (n + 1) * k ^ 2 * k := Nat.mul_le_mul_left _ ((le_totalDegree ha).trans (exists_weighted_homogeneous_monic_relation i))
      _ = (n + 1) * k ^ 3 := by ring

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
