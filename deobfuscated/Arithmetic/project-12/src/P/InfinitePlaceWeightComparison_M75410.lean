module

public import P.EventualCoordinateSeparation_M87171
import P.NonemptyLimitModelReindex_M66659

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace Ari_102.number_field_zeta_condition

namespace ValuedEquivariantCone
variable {R : UltrafilterScale} {a b c : ℕ → ℕ} (W : ValuedEquivariantCone R a b c)
theorem infinite_place_weight_comparison (hn : 0 < R.n) {u : ℕ → ℕ} (h : (PadicComplexValuation.inf u).AffineRelationSystem R) {w w' : ℕ → ℝ}
    (hw : R.max_valuation_eq_pow_mul_max_valuation w) (hw' : R.max_valuation_eq_pow_mul_max_valuation w')
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ w' i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) :
    W.toEquivariantCone.SiegelGeneratorStep (.inf u) Set.univ w w' := by
  intro σ _ _ Z z α γ x eva_108 int_109 hα hγ _ hx
  subst hα hγ
  let y : Fin 2 → Fin R.n → ℝ≥0 := ![fun j => x (α, j), fun j => x (γ, j)]
  rw [PadicComplexValuation.encard_ge_of_short_vector, one_smul]
  refine dist_le_zero.1 (W.toEquivariantCone.exists_invariant_siegel_families h _ _ 0
    √(∑ b, ∑ j : Fin R.n, ∑ j' : Fin R.n, (y b j : ℝ) * y b j' * ((min (j : ℕ) j' + 1) * W.κ)) fun m => ?_)
  obtain ⟨C, -, -, hC⟩ := UltrafilterScale.exists_residue_family_realization int_109.1 fun k : Fin m × Fin 2 => UltrafilterValuationData.valuation_coordinate_condition_scale_weight_pair hw hw' h2 k.2
  have finite_index_condition_3 : R.prime_residue_bounds (Sum.elim Z C) _ := hC (fun β _ v => v β) z int_109
  have h_loc_2387 := UltrafilterValuationData.prime_residue_bounds_update_add finite_index_condition_3 (Sum.inl_injective.ne eva_108) (by
    filter_upwards [h2, UltrafilterValuationData.eventually_log_nonneg] with i h₁ h₂
    change z γ i + Real.log (R.J i) ≤ z α i
    linarith [Real.log_natCast_nonneg (u i)])
  have pro_100 := EquivariantCone.Inv_100.invariant_siegel_family_of_specialization finite_index_condition_3
  have normalized_inverse_invariant_family := EquivariantCone.Inv_100.invariant_siegel_family_of_specialization h_loc_2387
  have clean := @W.valuation_sequence_of_positive_depth R a b c hn _ h (h.2.2 u rfl)
  refine ⟨_, inferInstance, _, _, UltrafilterValuationData.ext m x, UltrafilterValuationData.ext m x, UltrafilterValuationData.nonempty_limit_model_reindex σ y, UltrafilterValuationData.nonempty_limit_model_reindex σ y, normalized_inverse_invariant_family, pro_100,
    clean _ _ h_loc_2387 fun _ => trivial, clean _ _ finite_index_condition_3 fun _ => trivial, ?_, UltrafilterValuationData.invariant_kernel_ext _ pro_100 x,
    UltrafilterValuationData.invariant_cone_update _ pro_100 normalized_inverse_invariant_family y, fun l => ?_, fun l l' e => ?_, fun l => dist_le_zero.2 ?_⟩
  · rw [UltrafilterValuationData.invariant_kernel_ext _ normalized_inverse_invariant_family, Function.update_comp_eq_of_injective _ Sum.inl_injective]
    rfl
  · refine Real.le_sqrt_of_sq_le (le_of_eq ?_)
    rw [MetricConeWithPairing.norm_sq_eq_step_sum, UltrafilterValuationData.pairing_coordinate_blocks _ normalized_inverse_invariant_family, ite_eq_left rfl]
  · exact (UltrafilterValuationData.pairing_coordinate_blocks _ normalized_inverse_invariant_family y l l').trans (ite_eq_right e)
  · refine UltrafilterValuationData.weight_sum_congr W hn h (UltrafilterValuationData.distinct_coordinate_log_bound eva_108 h1 h2 l) finite_index_condition_3 ?_ (fun j => ?_) fun j => ?_
    · simpa [UltrafilterValuationData.ext, UltrafilterValuationData.nonempty_limit_model_reindex, y] using hx
    · simp [UltrafilterValuationData.ext, UltrafilterValuationData.nonempty_limit_model_reindex, y]
    · simp [UltrafilterValuationData.ext, UltrafilterValuationData.nonempty_limit_model_reindex, y]
theorem eventually_log_weight_bound (hn : 0 < R.n) {𝔭 : PadicComplexValuation} (h : 𝔭.AffineRelationSystem R) (hd : 0 < 𝔭.depth R) {w w' : ℕ → ℝ} (hw : R.max_valuation_eq_pow_mul_max_valuation w)
    (hw' : R.max_valuation_eq_pow_mul_max_valuation w') (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (𝔭.u i) + Real.log (R.J i) ≤ w' i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (𝔭.u i) + 5 * Real.log (R.J i) ≤ w i) :
    W.toEquivariantCone.SiegelGeneratorStep 𝔭 Set.univ w w' := by
  cases 𝔭 with
  | fin u => exact W.finite_place_weight_comparison hn h hd hw hw' h1 h2
  | inf u => exact W.infinite_place_weight_comparison hn h hw hw' h1 h2
end ValuedEquivariantCone

end Ari_102.number_field_zeta_condition
