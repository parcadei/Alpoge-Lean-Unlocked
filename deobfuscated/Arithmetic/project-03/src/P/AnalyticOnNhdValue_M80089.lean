import P.ConeEstimateOfSmulClosed_M05413
import P.ExistsChartForParameterFiber_M88256
import P.CoordinatePowerConditionHolds_M71874
import P.ExistsCommonNumberField_M13733

namespace ArithmeticAnalysis

theorem System.analytic_on_nhd_value {σ ι S : Type} [Fintype σ] [Fintype ι] [Fintype S] {B : ℕ} (X : System σ ι S B) (s : S) :
    AnalyticOnNhd ℂ (X.value s) X.domain := fun ξ hξ =>
  analyticAt_pi_iff.2 fun i => (X.exists_bound_on_forms s i).choose_spec.1.analytic_on_nhd_value X.isOpen ξ hξ

theorem exists_homogeneous_relation_on_cone_1 : exists_homogeneous_relation_on_cone := by
  intro σ ι S κ _ _ _ _ B X y f hy hf
  obtain ⟨C, hC⟩ := System.exists_lipschitz_remainder X.analytic_on_nhd_value hf
  obtain ⟨G, h₁, h₂, h₃⟩ := analytic_cone_condition (τ := Option σ) (E := ℂ × (σ → ℂ)) (by simp [add_comm])
    (r := polynomial_size_majorant B) (by
      rintro _ ⟨_, ⟨s, ξ, hξ, c, hc, rfl⟩, rfl⟩ d hd
      exact ⟨_, ⟨s, ξ, hξ, d * c, mul_ne_zero hd hc, rfl⟩, by funext o; simp [mul_assoc]⟩)
    (System.exists_siegel_combination_matrix X.analytic_on_nhd_value hy hf) (System.dominates_on_closure X.analytic_on_nhd_value hf) hC
    (System.eva_109 X.analytic_on_nhd_value) fun L => by
      obtain ⟨P, h₁, h₂, h₃⟩ := coordinate_power_condition_holds σ ι S B X (L ∘ₗ LinearMap.funLeft ℂ ℂ fun o : Option κ => o.elim f y)
      exact ⟨P, h₁, h₂, by rintro _ ⟨p, hp, rfl⟩; exact h₃ p hp⟩
  exact ⟨G, h₁, h₂, fun p hp => h₃ _ ⟨p, hp, rfl⟩⟩

theorem finite_number_field_principle : cone_coordinate_log_height_comparison := finite_field_data_of_polynomial exists_homogeneous_relation_on_cone_1

end ArithmeticAnalysis
