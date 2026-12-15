import P.NormalLevelSubgroup_M70914
import P.SupportPartialDegreeAdd_M13587
import P.ExistsDualCoordinates_M32480

namespace w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion

open Module TensorProduct
open scoped NNReal Classical

theorem submodule_valuation_condition : valued_extension_of_common_scaled_family := by
  intro k V V' _ _ _ _ _ U'
  refine ⟨fun I U s hs h => ?_, fun U => ?_⟩
  · obtain ⟨r, u, q, -, hq, -, bracket_quadratic_form_le, rfl⟩ := arithmetic_elimination k V V' ⊤ U' s hs
    obtain ⟨g, -, hg⟩ := exists_dual_coordinates hq
    refine Submodule.sum_mem _ fun l _ => tmul_mem_box ((Submodule.mem_iInf _).2 fun p => ?_) (bracket_quadratic_form_le l)
    have := box_induction (p := fun s => TensorProduct.rid k V ((g l).lTensor V s) ∈ U p)
      (fun u hu q _ => by simpa using (U p).smul_mem _ hu) (fun s t h1 h2 => by simpa using add_mem h1 h2) (h p)
    simpa [hg] using this
  · have e := LinearEquiv.ofInjective (TensorProduct.mapIncl U U')
      (Module.Flat.tensorProduct_mapIncl_injective_of_right U U')
    rw [show LinearMap.range (TensorProduct.mapIncl U U') = box U U' from TensorProduct.range_mapIncl U U'] at e
    exact ⟨by rw [← e.finrank_eq, finrank_tensorProduct], fun _ _ => Module.Finite.equiv e⟩

end w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion
