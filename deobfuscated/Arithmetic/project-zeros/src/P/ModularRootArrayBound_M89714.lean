module
public import P.AdjointInvariantProjector_M93831
public import P.InvariantSiegelFamily_M68732
public import P.FinsetSumCharacterCongr_M94857
public import P.SumCharacterMap_M52599
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.PrimePowerLiftConditionReindex_M74183

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.WeightResidueSets

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Ari_102.PrimeLocalAnalysis.FiniteMeasureModels

theorem modular_root_array_bound {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {τ : Type} [Fintype τ] [DecidableEq τ] {q : τ → ℕ}
    [∀ α, NeZero (q α)] (N : ℕ) {a : τ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.InvariantPairApproximation sc (q α) (a α))
    (X : characteristic_locus → ∀ k : τ × Fin N, ZMod (q k.1)) (hX : siegel_uniformization_1 X) :
    (Inv_100.wei_100 fun _ : Fin N => Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100).Y (fun o i α => X o (α, i)) =
      w.invariant_pair_value N J (fun k ω => X ω k) := by
  obtain ⟨hU, hI⟩ := (joint_iff_marginals_and_independence (E := fun k ω => X ω k)).mp hX
  have hx : ∀ k : τ × Fin N, mem_polar_cone_1 ((J k.1).toEquivariantApproximation.toInv_100.Y fun ω => X ω k) ∧
      bou_100 (fun ω => X ω k) ((J k.1).toEquivariantApproximation.toInv_100.Y fun ω => X ω k) := fun k =>
    ⟨mem_polar_cone_of_eq_zero w.A.prod ((J k.1).toEquivariantApproximation.toInv_100.mean _ (hU k)), (J k.1).toEquivariantApproximation.toInv_100.fix _ (hU k)⟩
  obtain ⟨K, hK, hmem, -⟩ := exists_pairing_cone_subset_polar hI hx
  have hp := hK.sum_character_prod_type hmem
  have hc := hK.character_sum_comm (s := Finset.univ) (t := Finset.univ)
    (u := fun (α : τ) (i : Fin N) => (J α).toEquivariantApproximation.toInv_100.Y fun ω => X ω (α, i))
    (fun α _ i _ => hmem (α, i))
  exact (hp.trans hc).symm

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.WeightResidueSets

end
