import P.DisjointAverageNormDistBounds_M26994
import P.ExistsFiniteFiberOffExceptionalSet_M85140
import P.FgAdjoinAndIsTranscendenceBasis_M40265

namespace w_arith.IntermediateFieldIndependence_2.SubmoduleSystem

open Module uniform_ideal_estimate
open scoped Classical NNReal

theorem valuation_linear_independence_criterion : valuation_dimension_bound := by
  intro GradedFractionGenerators K nm cn L Ω F _ _ _ _ _ _ t ht hg C b n hn
  have cl := GradedFractionGenerators.has_100
  obtain ⟨S, M, hM, -⟩ := (nm L Ω F t ht hg C).1 b
  have z0 := fun i => (K.vertex L Ω F t ht C.X b S M hM.pre i).2.2
  have e := fun n hn q hq => (cn L Ω F t ht C.X b S M hM.pre n hn q hq).2
  refine ⟨?_, fun n' hn' q hq q' hq' => ?_⟩
  · obtain ⟨r, q, hq, hon⟩ := hM.dim (fun i => (C.X.D (M.z i) ^ n)⁻¹) (C.X.R n 0)
      (fun h => inv_ne_zero (zpow_ne_zero n (z0 S.pos.some)) (congrFun h _)) (cl.field_algebra_condition_18 _ _ _)
    refine ⟨r, q, hq, fun a => ?_⟩
    rw [← hon a, witt_homogeneous_certificate.ν, e n hn _ (hq ▸ Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨j, rfl⟩))]
    simp only [AnalyticLocalSection.complex_differentiable_iff_antilinear_zero, div_eq_mul_inv]
  · have m : q * q' ∈ C.X.R (n + n') 0 := (mem_place_ring_iff cl).2 fun P =>
      P.place_order_antitone (le_of_eq (by simp; ring)) (P.place_bound_const_mul cl.intermediate_field_polynomial_condition_holds_6 ((mem_place_ring_iff cl).1 hq P) ((mem_place_ring_iff cl).1 hq' P))
    refine ⟨m, ?_⟩
    rw [witt_homogeneous_certificate.ν, witt_homogeneous_certificate.ν, witt_homogeneous_certificate.ν, e _ (by omega) _ m, e n hn q hq, e n' hn' q' hq']
    refine Finset.sup_le fun i hi => ?_
    rw [AnalyticLocalSection.complex_differentiable_iff_antilinear_zero, zpow_add₀ (z0 i), mul_div_mul_comm, map_mul]
    exact mul_le_mul' (Finset.le_sup (f := fun i => M.complex_differentiable_iff_antilinear_zero C.X n i q) hi)
      (Finset.le_sup (f := fun i => M.complex_differentiable_iff_antilinear_zero C.X n' i q') hi)

end w_arith.IntermediateFieldIndependence_2.SubmoduleSystem
