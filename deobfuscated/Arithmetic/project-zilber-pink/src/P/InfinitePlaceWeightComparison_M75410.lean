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
  intro σ _ _ Z z α γ a eva_108 int_109 h_loc_6159 h_loc_20654 _ hI
  subst h_loc_6159 h_loc_20654
  change W.ν _ (W.K (Function.update Z α (Z α + (1 : prime_measure_index_1) • Z γ)) a) = _
  rw [one_smul]
  let y : Fin 2 → Fin R.n → ℝ≥0 := ![fun j => a (α, j), fun j => a (γ, j)]
  refine dist_le_zero.1 (EquivariantCone.exists_invariant_siegel_families W.toEquivariantCone h _ _ 0 (Real.sqrt (∑ b, ∑ j : Fin R.n,
    ∑ j' : Fin R.n, (y b j : ℝ) * y b j' * ((min (j : ℕ) j' + 1) * W.κ))) fun m => ?_)
  obtain ⟨X, -, -, hX⟩ := UltrafilterScale.exists_residue_family_realization (τ := Fin m × Fin 2) int_109.1
    (w := fun k => UltrafilterValuationData.scale_weight_pair R (z γ) k.2) fun k => UltrafilterValuationData.valuation_coordinate_condition_scale_weight_pair hw hw' h2 k.2
  have hV : R.prime_residue_bounds (Sum.elim Z X) _ := hX (fun δ _ x => x δ) z int_109
  have hV' := UltrafilterValuationData.prime_residue_bounds_update_add hV (Sum.inl_injective.ne eva_108) (by
    filter_upwards [h2, h.1, UltrafilterValuationData.eventually_log_nonneg] with i hi hu blo_104
    have : 0 ≤ Real.log (u i) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ (PadicComplexValuation.inf u).u i))
    change z γ i + _ ≤ z α i
    linarith)
  have hF := EquivariantCone.Inv_100.invariant_siegel_family_of_specialization hV
  have hF' := EquivariantCone.Inv_100.invariant_siegel_family_of_specialization hV'
  refine ⟨_, inferInstance, _, _, UltrafilterValuationData.ext m a, UltrafilterValuationData.ext m a, UltrafilterValuationData.nonempty_limit_model_reindex σ y,
    UltrafilterValuationData.nonempty_limit_model_reindex σ y, hF', hF, valuation_sequence_of_positive_depth W hn h (h.2.2 u rfl) _ _ hV' fun _ => Set.mem_univ _,
    valuation_sequence_of_positive_depth W hn h (h.2.2 u rfl) _ _ hV fun _ => Set.mem_univ _, ?_,
        UltrafilterValuationData.invariant_kernel_ext W.toEquivariantCone hF a,
    fun l => UltrafilterValuationData.invariant_cone_update W.toEquivariantCone hF hF' y l, fun l => ?_, fun l l' hl => ?_, fun l => ?_⟩
  · rw [UltrafilterValuationData.invariant_kernel_ext W.toEquivariantCone hF' a, Function.update_comp_eq_of_injective _ Sum.inl_injective]
    rfl
  · refine (le_abs_self _).trans (Real.abs_le_sqrt (le_of_eq ?_))
    rw [MetricConeWithPairing.norm_sq_eq_step_sum, UltrafilterValuationData.pairing_coordinate_blocks W.toEquivariantCone hF', ite_eq_left_iff]
    exact fun e => absurd rfl e
  · exact (UltrafilterValuationData.pairing_coordinate_blocks W.toEquivariantCone hF' y l l').trans (ite_eq_right_iff.2 fun e => absurd e hl)
  · rw [UltrafilterValuationData.weight_sum_congr W hn h (UltrafilterValuationData.distinct_coordinate_log_bound eva_108 h1 h2 l) hV
      (by simpa [y, UltrafilterValuationData.ext, UltrafilterValuationData.nonempty_limit_model_reindex] using hI) (fun j => by simp [y, UltrafilterValuationData.ext,
          UltrafilterValuationData.nonempty_limit_model_reindex])
      fun j => by simp [y, UltrafilterValuationData.ext, UltrafilterValuationData.nonempty_limit_model_reindex]]
    exact (dist_self _).le
theorem eventually_log_weight_bound (hn : 0 < R.n) {𝔭 : PadicComplexValuation} (h : 𝔭.AffineRelationSystem R) (hd : 0 < 𝔭.depth R) {w w' : ℕ →
    ℝ} (hw : R.max_valuation_eq_pow_mul_max_valuation w)
    (hw' : R.max_valuation_eq_pow_mul_max_valuation w') (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (𝔭.u i) + Real.log (R.J i) ≤ w' i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (𝔭.u i) + 5 * Real.log (R.J i) ≤ w i) :
    W.toEquivariantCone.SiegelGeneratorStep 𝔭 Set.univ w w' := by
  cases 𝔭 with
  | fin u => exact W.finite_place_weight_comparison hn h hd hw hw' h1 h2
  | inf u => exact W.infinite_place_weight_comparison hn h hw hw' h1 h2
end ValuedEquivariantCone

end Ari_102.number_field_zeta_condition
