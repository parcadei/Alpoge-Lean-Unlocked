module
public import P.ExistsSeparatingIntegralElement_M17597

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic IntermediateField Module Polynomial

namespace ResidueFieldSpecialization

variable {k L analytic_growth_bound_of_local_estimates ArithmeticCompatibility : Type} [Field k] [Field L] [Algebra k L] [Field analytic_growth_bound_of_local_estimates] [Field ArithmeticCompatibility] [Algebra analytic_growth_bound_of_local_estimates ArithmeticCompatibility]
  {R : ResidueFieldSpecialization k L analytic_growth_bound_of_local_estimates ArithmeticCompatibility}
variable [IsAlgClosed k] [Mie_100 k L] [IsAlgClosed analytic_growth_bound_of_local_estimates] [Mie_100 analytic_growth_bound_of_local_estimates ArithmeticCompatibility]

omit [IsAlgClosed k] [Mie_100 k L] in
theorem SeparatingIntegralElement.valuation_rat_func_derivation_eq_one {x z : L} (hx : R.SeparatingIntegralElement x) (hz : z ∈ R.W)
    (hs : valuation_tuple_condition analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 z)) : R.induced_real_valuation (rat_func_derivation k x z) = 1 := by
  refine residue_ne_zero_iff_valuation_one.1 ?_
  rw [hx.residue_map_derivation z hz]
  exact (parameter_iff_derivation_ne_zero hx.residue_valuation_bound).1 hs

theorem SeparatingIntegralElement.separating_integral_of_residue {x z : L} (hx : R.SeparatingIntegralElement x) (hz : z ∈ R.W)
    (hs : valuation_tuple_condition analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 z)) : R.SeparatingIntegralElement z := by
  have hw := hx.valuation_rat_func_derivation_eq_one hz hs
  have hw0 : rat_func_derivation k x z ≠ 0 := fun h => by simp [h] at hw
  have hzs : valuation_tuple_condition k z := (parameter_iff_derivation_ne_zero hx.isSeparating).2 hw0
  have hquot : ∀ f, rat_func_derivation k z f = rat_func_derivation k x f / rat_func_derivation k x z := fun f => by
    rw [rat_func_derivation_chain_rule hx.isSeparating hzs f, mul_div_cancel_left₀ _ hw0]
  refine ⟨hz, hzs, hs, fun f hf => ?_, fun f hf => ?_⟩
  · rw [hquot]
    exact (residue_factorization_div (hx.derivation_mem f hf) hw).1
  · rw [hquot, (residue_factorization_div (hx.derivation_mem f hf) hw).2, hx.residue_map_derivation f hf, hx.residue_map_derivation z hz,
      rat_func_derivation_chain_rule hx.residue_valuation_bound hs (R.exists_surjective_residue_map_1 f),
      mul_div_cancel_left₀ _ ((parameter_iff_derivation_ne_zero hx.residue_valuation_bound).1 hs)]

theorem PointTransferHypotheses.separating_integral_of_factorization [CharZero k] (h : R.PointTransferHypotheses) {z : L}
    (hs : valuation_tuple_condition analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 z)) : R.SeparatingIntegralElement z := by
  obtain ⟨x, hx⟩ := h.exists_separating_integral_element
  have hz : z ∈ R.W := by
    by_contra hz
    rw [residue_eq_zero_of_not_mem hz] at hs
    exact hs.1 isAlgebraic_zero
  exact hx.separating_integral_of_residue hz hs

theorem ResidueFieldGeneration.exists_separating_integral_element [CharZero k] {K : Type} [Field K] [Algebra K L] (h : R.ResidueFieldGeneration K) :
    ∃ z : K, R.SeparatingIntegralElement (algebraMap K L z) := by
  obtain ⟨x0, hx0⟩ := h.exists_dedekind_data
  have hg : R.PointTransferHypotheses := ⟨⟨_, hx0⟩, h.integral_basis_comparison⟩
  obtain ⟨x, hx⟩ := hg.exists_separating_integral_element
  obtain ⟨f, hf⟩ : ∃ f : K, rat_func_derivation analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 x) (R.exists_surjective_residue_map_1 (algebraMap K L f)) ≠ 0 := by
    by_contra szp_100
    push Not at szp_100
    have exists_det_difference_representation : ∀ b ∈ adjoin analytic_growth_bound_of_local_estimates (Set.range fun f : K => R.exists_surjective_residue_map_1 (algebraMap K L f)),
        rat_func_derivation analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 x) b = 0 := by
      intro b hb
      induction hb using IntermediateField.adjoin_induction with
      | mem b hb =>
        obtain ⟨f, rfl⟩ := hb
        exact szp_100 f
      | algebraMap a => exact (rat_func_derivation analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 x)).map_algebraMap a
      | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
      | inv a _ ha => rw [Derivation.leibniz_inv, ha, smul_zero]
      | mul a b _ _ ha hb => rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
    have h1 := exists_det_difference_representation (R.exists_surjective_residue_map_1 x) (by rw [h.adjoin_eq_top_of_consecutive_orders]; exact IntermediateField.mem_top)
    rw [rat_func_derivation_self_1 hx.residue_valuation_bound] at h1
    exact one_ne_zero h1
  exact ⟨f, hg.separating_integral_of_factorization ((parameter_iff_derivation_ne_zero hx.residue_valuation_bound).2 hf)⟩

end ResidueFieldSpecialization

end w_arith.scalar_extension_condition_1
