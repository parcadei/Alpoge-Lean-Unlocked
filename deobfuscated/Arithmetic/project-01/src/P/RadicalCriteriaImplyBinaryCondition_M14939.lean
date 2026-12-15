import P.RadicalModuleHypotheses_M20782
import P.AlgebraicIndependentOfAdjoinEqTop_M81446

namespace ProjectiveVarieties_1

theorem radical_criteria_imply_binary_condition : RadicalIdealCriteria → binary_polynomial_value_condition_1 := by
  intro _ N n k E _ _ _ _ P x D p h hx li f hf
  exact multivariate_polynomial_condition_29.prime_specialization_of_uniformizer P x D (fun K _ _ y a b => (h K (algebraMap k K) y ⟨a, b⟩).imp fun w q v m => q.2.ge m) hx li f hf

end ProjectiveVarieties_1
