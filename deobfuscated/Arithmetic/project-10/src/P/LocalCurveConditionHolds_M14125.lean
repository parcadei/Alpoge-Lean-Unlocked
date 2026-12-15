module

public import P.PadicCurveRelation_M58766

@[expose] public section

namespace Corollaries_1.ConductorCount_1

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private theorem is_model_of_variable_change_iff (W : WeierstrassCurve ℤ_[p]) (C : VariableChange ℚ_[p])
    (E : WeierstrassCurve ℚ_[p]) : IsModelOf_1 W (C • E) ↔ IsModelOf_1 W E := by
  constructor
  · rintro ⟨D, hD⟩
    exact ⟨D * C, by rw [mul_smul, hD]⟩
  · rintro ⟨D, hD⟩
    exact ⟨D * C⁻¹, by rw [mul_smul, inv_smul_smul, hD]⟩

private theorem ogg_values_variable_change (C : VariableChange ℚ_[p]) (E : WeierstrassCurve ℚ_[p]) :
    oggValues_1 (C • E) = oggValues_1 E := by
  ext f
  simp only [oggValues_1, Set.mem_ofPred_eq, is_model_of_variable_change_iff]

private theorem base_change_variable_change (C : VariableChange ℚ) (E : WeierstrassCurve ℚ) :
    (C • E).baseChange ℚ_[p] = C.baseChange ℚ_[p] • E.baseChange ℚ_[p] :=
  (map_variableChange E C _).symm

theorem local_curve_condition_holds : curve_prime_local_condition_1 := by
  intro C E
  unfold conductor_1 conductorExponent_1
  refine finprod_congr fun p => ?_
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  rw [base_change_variable_change, ogg_values_variable_change]

end Corollaries_1.ConductorCount_1
