module

public import P.PadicCoefficientPrecompEquiv_M65327
public import P.FinsetSumMem_M44888
public import P.UniformizationCoord_M01095

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel} {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']

theorem weighted_product_coordinatewise {Γ : σ → Type} [∀ α, Fintype (Γ α)] (d : σ' ≃ σ) (F : ∀ α, Inv_100 w (Γ α))
    (Z : characteristic_locus → ∀ α, Γ α) (int_109 : siegel_uniformization_1 Z) :
    (Inv_100.wei_100 F).Y Z = (Inv_100.wei_100 fun a => F (d a)).Y fun o a => Z o (d a) := by
  obtain ⟨hU, hI⟩ := (joint_iff_marginals_and_independence (E := fun α o => Z o α)).mp int_109
  obtain ⟨K, hK, hmem, -⟩ := exists_pairing_cone_subset_polar hI (x := fun α => (F α).Y fun o => Z o α)
    fun α => ⟨mem_polar_cone_of_eq_zero w.A.prod ((F α).mean _ (hU α)), (F α).fix _ (hU α)⟩
  show prime_power_fiber_scaling_finset_sum Finset.univ (fun α => (F α).Y fun o => Z o α) =
    prime_power_fiber_scaling_finset_sum Finset.univ fun a => (F (d a)).Y fun o => Z o (d a)
  have h := metric_cone_finite_family_bound hK (fun α => (F α).Y fun o => Z o α) hmem d Finset.univ
    fun i _ j _ hij => d.injective hij
  rw [Finset.image_univ_of_surjective d.surjective] at h
  exact h.symm

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate
