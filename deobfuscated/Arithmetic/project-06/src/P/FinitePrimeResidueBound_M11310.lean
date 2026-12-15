import P.PrimePowerEvaluation_M69035
import P.PrimeIndexCountEqCard_M04007

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.CMFieldProperties_1.PrimeWeights_6
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.Pri_101 Ari_102.Pri_101.prime_power_bound_condition Ari_102.Pri_101.PolynomialElimination_2 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform prime_measure_space_2)

theorem finite_prime_residue_bound : prime_measure_bound_9 := by
  intro ι _ _ dep p _ _ W n ζ ξ κ l E d P ok h_loc_11894 D m h s σ k V y a int_109 hM hC h_linIndep_45 hA hN hΔ ha hY
  cases a with
  | t v T θ =>
    obtain ⟨i, hi⟩ := ha.1
    have hT : (exists_field_extension_of_integral dep T).Nonempty := ⟨⟨(i, 0), (h_linIndep_45 i).1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
    refine .inl ⟨y v, T, characteristic_weight_submodule ξ E (fun j => (WittVector.frobenius)^[dep j - 1] (y v j)) T, θ * P.N, hT,
      hY v T θ rfl hT, ?_, rfl⟩
    exact hM dep p W n ζ ξ κ l E d P s σ hC ⟨⟨(i, 0), (h_linIndep_45 i).1⟩⟩ hA hN hΔ _ T θ
  | c ω γ =>
    obtain ⟨i, hi⟩ := ha.2.1
    refine .inr (.inr ⟨ω, γ * P.N, ha.1, ⟨⟨(i, 0), (h_linIndep_45 i).1⟩, hi⟩, ?_, rfl⟩)
    rw [G.map_weierstrass_point, (int_109 dep p W n ζ ξ κ l E hC d.eventually_norm_sub_fderiv_le_second_variable σ s).2.2.2 ω γ]
    exact G.PrimeResidueFields.eval_weighted_constraint d ⟨⟨(i, 0), (h_linIndep_45 i).1⟩⟩ hA hN hΔ ω γ

end w_arith.AllDegreesForm_1.CMFieldProperties_1.PrimeWeights_6
