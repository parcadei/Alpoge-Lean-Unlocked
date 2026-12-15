import P.DisjointAverageNormDistBounds_M26994
import P.ExistsFiniteFiberOffExceptionalSet_M85140
import P.FgAdjoinAndIsTranscendenceBasis_M40265
import P.ValuationIndependence_M59196

namespace w_arith.IntermediateFieldIndependence_2.SubmoduleSystem

open Module uniform_ideal_estimate
open scoped Classical NNReal

open h_arg_6966 in
theorem valuation_rank_of_independence_and_basis : local_independence_criterion := by
  intro GradedFractionGenerators K nm cn wr weighted_projectors_mul_inverse L Ω F _ _ _ _ _ _ t ht hg C n hn r e li he
  have m := GradedFractionGenerators.valuation_group_data.mean L Ω t ht
  have le : ∀ f : F, uniform_extension_property fun b : AbsoluteValueExtensionPoint L t => ∀ w, IntegralValuationPresentation b.1 w C.X.x → w f ≤ 1 := fun f =>
    (eq_or_ne f 0).elim (fun h => ⟨1, one_ne_zero, by simp [h]⟩) fun h =>
      mono (weighted_projectors_mul_inverse L Ω F t ht hg C f h) fun b hb w hw => (hb w hw).le
  have inv := Matrix.nonsing_inv_mul _ (wr Ω F C.X r e li).isUnit
  generalize (Matrix.of fun i j : Fin r => C.X.D^[i] (e j))⁻¹ = A at inv
  refine mono (m.both _ _ (nm L Ω F t ht hg C).2.2 (m.both _ _ (all m Finset.univ _ fun j _ => le (e j))
    (all m Finset.univ _ fun x : Fin r × Fin r => fun _ => le (A x.1 x.2)))) fun b ⟨⟨S, M, hM, hG⟩, h1, h2⟩ a => ?_
  have := S.pos
  rw [witt_homogeneous_certificate.ν, (cn L Ω F t ht C.X b S M hM.pre n hn _ (Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (he j))).2, 
    ← Finset.sup_const (Finset.univ_nonempty (α := S.ι)) (Finset.univ.sup fun j => b.1 (a j))]
  refine Finset.sup_congr rfl fun i _ => ?_
  have eq_of_power_products_eq := (K.local_finite_submodule_condition L Ω F t ht C.X b).1
  have d1 : ∀ f, M.v i (C.X.D f) ≤ M.v i f := by simpa [C.X.hD] using (eq_of_power_products_eq _ _ (hG i)).2
  obtain ⟨z0, d2⟩ := eq_of_power_products_eq _ _ (K.vertex L Ω F t ht C.X b S M hM.pre i).2.1
  have d3 : M.v i (C.X.D (M.z i)) = 1 := ((d1 _).trans (hM.frame i).1).antisymm (by
    simpa [C.X.hD, (hG i).valuation_eq_one_of_presentation, inv_le_one₀ (pos_iff_ne_zero.2 ((map_ne_zero (M.v i)).2 z0))] using d2 C.X.x)
  rw [AnalyticLocalSection.complex_differentiable_iff_antilinear_zero, map_div₀, map_zpow₀, d3, one_zpow, div_one]
  refine le_antisymm ((M.v i).map_sum_le fun j hj => ?_) (Finset.sup_le fun j _ => ?_)
  · rw [(hG i).valuation_smul_1]
    exact (mul_le_of_le_one_right' (h1 j hj _ (hG i))).trans (Finset.le_sup (f := fun j => b.1 (a j)) hj)
  · have analytic_complexity_bound : ∀ l : ℕ, M.v i (∑ j, C.X.D^[l] (e j) * algebraMap Ω F (a j)) ≤ M.v i (∑ j, a j • e j) := fun l => by
      induction l with
      | zero => simp [Algebra.smul_def, mul_comm]
      | succ l ih => simpa [Function.iterate_succ_apply', mul_comm, -Function.iterate_succ] using (d1 _).trans ih
    have e1 := congrFun (Matrix.mulVec_mulVec (fun j => algebraMap Ω F (a j)) A
      (Matrix.of fun i j : Fin r => C.X.D^[i] (e j))) j
    rw [inv, Matrix.one_mulVec] at e1
    rw [← hM.ext i, ← e1, Matrix.mulVec, dotProduct]
    refine (M.v i).map_sum_le fun l _ => ?_
    rw [map_mul]
    exact (mul_le_of_le_one_left' (h2 (j, l) (Finset.mem_univ _) _ (hG i))).trans (analytic_complexity_bound l)

end w_arith.IntermediateFieldIndependence_2.SubmoduleSystem
