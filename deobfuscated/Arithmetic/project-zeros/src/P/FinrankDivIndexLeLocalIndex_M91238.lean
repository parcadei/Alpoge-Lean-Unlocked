import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.EncardGeOfShortVector_M51919
import P.ValuationNormAlgebraMap_M63087
import P.CompletionMapNormUnit_M98006
import P.LocalSubgroupEventuallyLeNormGroup_M23518
import P.LocalNormGroupIndex_M26493
import P.NormOneTmul_M56309

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace submodule_group_condition_8

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem finrank_div_index_le_local_index (hcyc : IsCyclic Gal(M/K)) (p : Ideal (𝓞 K)) (hp : p.IsMaximal) :
    (∃ κ : ℕ, ∀ k, κ ≤ k → Module.finrank K M / ideal_index_1 K M p ≤ localIndex_1 K M p k) ∧
      (¬ ideal_galois_condition K M p → ∀ k, Module.finrank K M / ideal_index_1 K M p ≤ localIndex_1 K M p k) := by
  refine ⟨?_, fun hunr k => Local_1.degree_div_index_le_local_index p hp hunr k⟩
  let v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
    ⟨p, hp.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hp
      (NumberField.RingOfIntegers.not_isField K)⟩
  obtain ⟨κ, hκ⟩ := Local_1.local_subgroup_eventually_le_norm_group (K := K) (M := M) (v := v) hcyc
  refine ⟨κ, fun k hk => ?_⟩
  have hH : ∀ y : Mˣ, Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K)
      (Units.map (Algebra.norm K : M →* K) y) ∈ Local_1.local_norm_subgroup K M v := by
    intro y
    let f : M →* TensorProduct K (v.adicCompletion K) M :=
      (Algebra.TensorProduct.includeRight (R := K) (A := v.adicCompletion K) (B := M)).toMonoidHom
    apply Subgroup.subset_closure
    refine ⟨Units.map f y, ?_⟩
    have hf : ((Units.map f y : (TensorProduct K (v.adicCompletion K) M)ˣ) : TensorProduct K (v.adicCompletion K) M) =
        TensorProduct.tmul K (1 : v.adicCompletion K) (y : M) := rfl
    rw [hf, Local_1.norm_one_tmul]
    rfl
  have h1 := (Local_1.completion_map_norm_unit (M := M) v k (Local_1.local_norm_subgroup K M v) hH).1
  rw [sup_eq_right.mpr (hκ k hk), Local_1.local_norm_group_index hcyc] at h1
  exact h1

end submodule_group_condition_8

end two_operator_vanishing_principle

end Deduction_1
