import P.DisjointAverageNormDistBounds_M26994
import P.ExistsFiniteFiberOffExceptionalSet_M85140
import P.FgAdjoinAndIsTranscendenceBasis_M40265

namespace w_arith.IntermediateFieldIndependence_2.SubmoduleSystem

open Module uniform_ideal_estimate
open scoped Classical NNReal

theorem valuation_extension_property_holds_1 : weight_cutout_valuation_extension_condition := by
  intro Ω V _ _ _ b A r e li hA h a
  refine IsLeast.csInf_eq ⟨⟨r, a, e, hA, fun i => Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ i), rfl⟩, ?_⟩
  rintro s ⟨m, c, q, hq, hc, he⟩
  choose x h1 h2 using fun i => h _ (hq i)
  refine Finset.sup_le fun j _ => ?_
  rw [Fintype.linearIndependent_iffₛ.1 li a (fun j => ∑ i, c i * x i j) (by
    simp only [he, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by rw [← Finset.smul_sum, ← h2]) j]
  exact b.map_sum_le fun i _ => by rw [map_mul]; exact (mul_le_of_le_one_right' (h1 i j)).trans (hc i)

end w_arith.IntermediateFieldIndependence_2.SubmoduleSystem
