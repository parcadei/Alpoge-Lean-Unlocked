module

public import P.InvariantSiegelFamily_M68732
import P.AlgebraicIndependentOfAdjoinEqTop_M62551
import P.PrimePowerLiftConditionReindex_M74183
import P.FinsetSumCharacterCongr_M81169

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteSubsets

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1

variable {w : com_125.FlatUltrafilterModel}

theorem weighted_product_coordinatewise {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    {Γ : ι → Type} [∀ i, Fintype (Γ i)] (F : ∀ i, Inv_100 w (Γ i)) (X : characteristic_locus → ∀ i, Γ i) (hX : siegel_uniformization_1 X) :
    (Inv_100.wei_100 fun k : κ => F (e.symm k)).Y (fun o => Equiv.piCongrLeft' Γ e (X o)) = (Inv_100.wei_100 F).Y X := by
  classical
  show Inv_100.evaluate_siegel_family (fun k : κ => F (e.symm k)) (fun o => Equiv.piCongrLeft' Γ e (X o)) = Inv_100.evaluate_siegel_family F X
  unfold Inv_100.evaluate_siegel_family
  have h_mem_1709 := (joint_iff_marginals_and_independence (E := fun α o => X o α)).1 hX
  have hN : ∀ α, mem_polar_cone_1 ((F α).Y fun o => X o α) ∧ bou_100 (fun o => X o α) ((F α).Y fun o => X o α) := fun α =>
    ⟨mem_polar_cone_of_eq_zero w.A.prod ((F α).mean _ (h_mem_1709.1 α)), (F α).fix _ (h_mem_1709.1 α)⟩
  obtain ⟨K, hK, h_le_6180, -⟩ := exists_pairing_cone_subset_polar h_mem_1709.2 hN
  conv_rhs => rw [← Finset.map_univ_equiv e.symm]
  rw [PrimeAverages.sum_character_map hK e.symm.toEmbedding (fun i _ => h_le_6180 _)]
  rfl

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteSubsets
