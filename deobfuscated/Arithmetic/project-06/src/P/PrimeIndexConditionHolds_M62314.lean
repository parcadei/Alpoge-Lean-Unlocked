import P.PrimePowerEvaluation_M69035

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.CMFieldProperties_1.PrimeWeights_6
open Ari_102 Ari_102.Pri_101 Ari_102.Pri_101.prime_power_bound_condition Ari_102.Pri_101.PolynomialElimination_2 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

theorem prime_index_condition_holds_1 : prime_measure_condition_31 := by
  intro ι _ _ dep p _ Ω κ X P D m hch ok h_loc_11894
  obtain ⟨π, e, χ, hd, h_le_5128, hl⟩ := hch p dep
  obtain ⟨ϱ, ν, hν, trace_bound_of_entry_bounds⟩ := hl _ D m.a.T m.a.rep fun I β => m.mat_100 h_loc_11894 I β
  have hΔ : 0 < P.Δ := pos_of_mul_pos_right (by linarith [ok.exi_138]) ok.ε_pos.le
  have lie_103 : 0 < P.N := pos_of_mul_pos_right (by linarith [ok.discriminant_eq]) ok.ε_pos.le
  have hN : P.N ≤ p := by linarith [ok.five_mul_le_radius]
  obtain ⟨μ, hμ⟩ := PolynomialSupport_4.exists_aeval_of_commute (K := padic_matrix_set_transform p) ν fun β β' =>
    PolynomialSupport_4.commute_of_mem_cutoffs m.a.rep (hν.coordinate_mem_first_power β) (hν.coordinate_mem_first_power β')
  obtain ⟨b, hb⟩ := PolynomialSupport_4.exists_filtered_section_pair (π P.N) {a | weighted_span_value p 1 a < P.N} (hd.surj P.N hN)
    ((hd.ker P.N hN).trans (congrArg (MvPolynomial.restrictSupport _) (Set.ext fun a => (not_lt (b := P.N)).symm)))
  exact ⟨⟨π, e, ϱ, μ, hd, (funext hμ).symm ▸ hν, b, hb⟩, χ, h_le_5128, trace_bound_of_entry_bounds⟩

end w_arith.AllDegreesForm_1.CMFieldProperties_1.PrimeWeights_6
