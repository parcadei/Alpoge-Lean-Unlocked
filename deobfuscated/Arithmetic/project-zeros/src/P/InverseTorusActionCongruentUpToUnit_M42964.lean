module
public import P.ExistsMultipleOfEigenvalueMem_M18644
public import P.PolynomialExpressionBoundMapOfMonomial_M92575
public import P.DistLeOfRareResidueError_M98863

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeMassNormalization

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone

variable {p m : ℕ} [Fact p.Prime] {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} (X : EquivariantPrimeFamily m Ω κ)

theorem tor_zero (D : ℕ) (s : (padic_matrix_set_transform p)ˣ) : (X.sq_box_card_le_pow 0).tor p D s = 1 := by
  apply Units.ext
  rw [Sig_100.tor_fst, Units.val_one]
  unfold EquivariantPrimeFamily.sq_box_card_le_pow
  rw [loc_108 (X.linear_fraction_generators_structure 0) ((PrimeCharacteristicSequences.discretized_weight_measurable p D).map fun i => (s : padic_matrix_set_transform p) ^ i)]
  have hf : ((fun a => (s : padic_matrix_set_transform p) ^ dis_103 p D a) ∘ polynomial_expression_bound_map_of_monomials 0) = 1 := by
    funext x
    have hl : Ari_102.Pri_101.polynomial_expression_bound_map_of_monomials 0 x = 0 := by
      unfold Ari_102.Pri_101.polynomial_expression_bound_map_of_monomials
      exact Finsupp.sum_zero_index
    have h_loc_6853 : Ari_102.Pri_101.dis_103 p D 0 = 0 := by
      unfold Ari_102.Pri_101.dis_103
      simp
    simp only [Function.comp_apply, hl, h_loc_6853, Pi.one_apply, zpow_zero]
  rw [hf, local_transfer_one]

theorem inverse_torus_action_congruent_up_to_unit {k : ℕ →₀ ℤ} {ι : Type} {y : ℕ → ι → Ω.F} (h : signed_level_condition (X.sq_box_card_le_pow k) p y) (t : ι → (padic_matrix_set_transform p)ˣ) :
    con_103 p (fun D i => unit_action_hom ((X.sq_box_card_le_pow (-k)).tor p D (t i))⁻¹ • y D i)
      fun D i => unit_action_hom ((X.sq_box_card_le_pow k).tor p D (t i)) • y D i := by
  have h_loc_22746 : ∀ k' : ℕ →₀ ℤ, ∀ D i, (X.sq_box_card_le_pow k').com_120 (((X.sq_box_card_le_pow (-k)).tor p D (t i))⁻¹).1 := fun k' D i => by
    have hc : (X.sq_box_card_le_pow k').com_120 ((X.sq_box_card_le_pow (-k)).tor p D (t i)).1 := by
      rw [Sig_100.tor_fst]
      exact X.finite_family_matrix_compatible k' (-k) _
    exact hc.exi_104
  have integral_linear_independence := h.exists_adjoin_coeffs_of_valuation_cover (u := fun D i => ((X.sq_box_card_le_pow (-k)).tor p D (t i))⁻¹) (h_loc_22746 k)
  have hzk' := (EquivariantPrimeFamily.signed_level_condition_neg_index h).exists_adjoin_coeffs_of_valuation_cover (u := fun D i => ((X.sq_box_card_le_pow (-k)).tor p D (t i))⁻¹) (h_loc_22746 (-k))
  have S := EquivariantPrimeFamily.torsion_unit_action_mul integral_linear_independence hzk' t
  refine (con_103.ideal_morphism_transport fun D i => ?_).trans (S.trans (con_103.ideal_morphism_transport fun D i => ?_))
  · rw [add_neg_cancel, tor_zero X D (t i), map_one, one_smul]
  · rw [← mul_smul, ← map_mul, mul_inv_cancel_right]

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeMassNormalization
