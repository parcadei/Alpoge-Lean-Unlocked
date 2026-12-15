module

public import P.SmulFinsetSumCharacter_M60441
public import P.SquareCornerBounds_M08298
import P.SumCharacterFiberwise_M95385
import P.AlgebraicIndependentOfAdjoinEqTop_M62551
import P.PrimePowerLiftConditionReindex_M74183
import P.FinsetSumCharacterCongr_M81169

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.ResidueWeights_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

theorem scaled_box_family_bound (w : com_125.FlatUltrafilterModel) {σ : Type} [Fintype σ] [DecidableEq σ] (r : ℕ) (hr : 1 ≤ r) {q' : ℕ} [NeZero q']
    (F : σ → Fin (r + 1) → Inv_100 w (ZMod q')) :
    SquareCornerBounds (Inv_100.smul (10 * r : ℝ≥0)⁻¹ (exi_108 (complex_period_condition.scale_box_equiv_1 fun _ : σ × Fin (r + 1) => q')
        (FiniteIndexData.uniform_fibers_of_equiv (complex_period_condition.scale_box_equiv_1 fun _ : σ × Fin (r + 1) => q'))
        (Inv_100.wei_100 fun φ => Inv_100.smul (10 * r : ℝ≥0) (Inv_100.wei_100 fun β : Unit × Fin (r + 1) => F φ β.2))))
      (Inv_100.wei_100 fun α : σ × Fin (r + 1) => F α.1 α.2) 0 := by
  classical
  intro X hX
  have hc : (10 * r : ℝ≥0) ≠ 0 :=
    mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (by omega))
  have h_mem_1709 := (joint_iff_marginals_and_independence (E := fun α o => X o α)).1 hX
  have hN : ∀ α : σ × Fin (r + 1), mem_polar_cone_1 ((F α.1 α.2).Y fun o => X o α) ∧
      bou_100 (fun o => X o α) ((F α.1 α.2).Y fun o => X o α) := fun α =>
    ⟨mem_polar_cone_of_eq_zero w.A.prod ((F α.1 α.2).mean _ (h_mem_1709.1 α)), (F α.1 α.2).fix _ (h_mem_1709.1 α)⟩
  obtain ⟨K, hK, h_le_6180, -⟩ := exists_pairing_cone_subset_polar h_mem_1709.2 hN
  show dist ((10 * r : ℝ≥0)⁻¹ • prime_power_fiber_scaling_finset_sum Finset.univ fun φ : σ => (10 * r : ℝ≥0) •
      prime_power_fiber_scaling_finset_sum Finset.univ fun β : Unit × Fin (r + 1) => (F φ β.2).Y fun o => X o (φ, β.2))
    (prime_power_fiber_scaling_finset_sum Finset.univ fun α : σ × Fin (r + 1) => (F α.1 α.2).Y fun o => X o α) ≤ 0
  have e1 : (prime_power_fiber_scaling_finset_sum Finset.univ fun φ : σ => (10 * r : ℝ≥0) •
      prime_power_fiber_scaling_finset_sum Finset.univ fun β : Unit × Fin (r + 1) => (F φ β.2).Y fun o => X o (φ, β.2)) =
      (10 * r : ℝ≥0) • prime_power_fiber_scaling_finset_sum Finset.univ fun φ : σ =>
        prime_power_fiber_scaling_finset_sum Finset.univ fun β : Unit × Fin (r + 1) => (F φ β.2).Y fun o => X o (φ, β.2) :=
    (PrimeAverages.smul_finset_sum_character _ _ _).symm
  have hs := ExtendedRiemannHypothesis_1.siegel_family_valued_extension_condition.LogarithmicEstimates_2.sum_character_fiberwise hK (σ := fun _ : σ => Unit × Fin (r + 1))
    (fun k => (F k.1 k.2.2).Y fun o => X o (k.1, k.2.2)) (fun k => h_le_6180 (k.1, k.2.2))
  let e : (Σ _ : σ, Unit × Fin (r + 1)) ≃ σ × Fin (r + 1) :=
    { toFun := fun k => (k.1, k.2.2)
      invFun := fun a => ⟨a.1, ((), a.2)⟩
      left_inv := fun ⟨_, ⟨⟨⟩, _⟩⟩ => rfl
      right_inv := fun _ => rfl }
  have e2 : (prime_power_fiber_scaling_finset_sum Finset.univ fun α : σ × Fin (r + 1) => (F α.1 α.2).Y fun o => X o α) =
      prime_power_fiber_scaling_finset_sum Finset.univ fun k : (Σ _ : σ, Unit × Fin (r + 1)) => (F k.1 k.2.2).Y fun o => X o (k.1, k.2.2) := by
    rw [← Finset.map_univ_equiv e, PrimeAverages.sum_character_map hK e.toEmbedding (fun i _ => h_le_6180 _)]
    rfl
  rw [e1, smul_smul, inv_mul_cancel₀ hc, one_smul, e2, hs, dist_self]

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.ResidueWeights_1
