import P.BoundedAdjointLattice_M66795

namespace ExplicitBounds_1.determinant_system_condition

theorem admissible_exponent_rule_bound (T : w_arith.FiniteVariableData) (Q : ℕ) (J : ℝ) (q : ℕ)
    (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ) (hT : T.AdmissibleHeightParameters) (blo_104 : 0 < J)
    (hV : w_arith.E.AdmissibleExponentData T Q J q y e) (r : w_arith.WeightedFiniteSupport T.ι T.V) (hr : r ∈ T.rules)
    (f : w_arith.Pad_200 T.ι T.V) (hf : f ∈ r.pl) :
    0 ≤ w_arith.derivation_finset_prod (y r.z f.ϖ) / J ∧ w_arith.derivation_finset_prod (y r.z f.ϖ) / J ≤ 1 := by
  have mul_map_div_of_fixed : 0 ≤ w_arith.derivation_finset_prod (y r.z f.ϖ) := Real.log_nonneg (le_max_left _ _)
  have h_loc_5752 := ((hV.height_data_reindex r hr).1 f hf).2.2
  have hτ := (hT.tau f.ϖ).2
  have hk : (0 : ℝ) ≤ 1 / T.k := by positivity
  refine ⟨div_nonneg mul_map_div_of_fixed blo_104.le, (div_le_one blo_104).2 ?_⟩
  nlinarith

end ExplicitBounds_1.determinant_system_condition
