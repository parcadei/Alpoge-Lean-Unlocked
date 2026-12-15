import P.MvPolynomialSystemCondition_M49028

noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

namespace CoefficientEstimates

theorem witt_support_constant_coeff_map (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι ι' : Type} (n : ℕ) (f : ι → ι')
    (l : ι) :
    rename_polynomial_variables K n f ((exists_universal_support_polynomial p (fun _ : ι => n) K l).coeff 0) = (exists_universal_support_polynomial p (fun _ : ι' => n) K (f l)).coeff 0 := by
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk]
  split_ifs with h
  · exact rename_X _ _
  · exact map_zero _

end CoefficientEstimates

theorem prime_field_condition_holds : polynomial_system_degree_condition := by
  intro p _ K _ ι ι' n f l
  rw [disjoint_average_norm_dist_bounds, disjoint_average_norm_dist_bounds, aeval_X, aeval_X, map_pow, CoefficientEstimates.witt_support_constant_coeff_map]

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition
