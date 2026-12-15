import P.DisjointAverageNormDistBounds_M26994
import P.ExistsFiniteFiberOffExceptionalSet_M85140
import P.FgAdjoinAndIsTranscendenceBasis_M40265
import P.ValuationLinearIndependence_M38775

namespace w_arith.IntermediateFieldIndependence_2.SubmoduleSystem

open Module uniform_ideal_estimate
open scoped Classical NNReal

theorem valued_independence_criterion : valuation_independence_bound_2 := by
  intro GradedFractionGenerators K pow_100 cn cont_diff_at_smul_fderiv_apply rr
  have cl := GradedFractionGenerators.has_100
  have definable_of_prime_presentations : DifferentialExactness := by
    intro L Ω F _ _ _ _ _ _ t ht hg X b S M hM
    have g := K.exists_finite_bihomogeneous_relations L Ω F t ht X b S M hM.pre
    refine ⟨K.local_finite_submodule L Ω F t ht X b S M hM.pre, fun β => (g β).1, fun β => (g β).2,
      fun n hn q hq => (cn L Ω F t ht X b S M hM.pre n (by omega) q hq).2,
      fun n E hE => ⟨cont_diff_at_smul_fderiv_apply L Ω F t ht X b S M hM.pre n E hE, fun h y hy => ?_⟩⟩
    obtain ⟨q, hq, h⟩ := (pow_100 L Ω F t ht X b S M hM.pre (fun i => (X.D (M.z i) ^ n)⁻¹) (X.R n E) _
      (fun h => inv_ne_zero (zpow_ne_zero n (K.vertex L Ω F t ht X b S M hM.pre S.pos.some).2.2) (congrFun h _))
      (cl.field_algebra_condition_18 _ _ _) (h_arg_8775.fin cl S n _) fun q hq wed_100 => by
        simp only [← div_eq_mul_inv] at wed_100 ⊢
        exact cont_diff_at_smul_fderiv_apply L Ω F t ht X b S M hM.pre n E hE q hq wed_100).2 h y hy
    simp only [← div_eq_mul_inv] at h
    exact ⟨q, hq, fun i => (h i).1, funext fun i => (h i).2⟩
  refine ⟨definable_of_prime_presentations, ?_⟩
  intro L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB n hn y hy
  have p0 : M.push 0 = 0 := funext M.eventual_estimate_of_galois_measure
  have d0 : ∀ i, ((0 : ∀ i, CartierDivisor L (S.K i)) i).finrank_adjoin_le_card_of_galois_labels = 0 := fun i => by simp [CartierDivisor.finrank_adjoin_le_card_of_galois_labels]
  have e1 := (rr L S n 0 {i | S.d i = 0} (by simp) (fun i hi => ⟨hi, (hB.1 i).2 hi, (d0 i).ge⟩)
    (fun β hβ h => ((hB.2 β hβ).1 h).ne') fun i hi => by
      rw [d0, add_zero]
      exact mul_pos (by omega) ((hB.1 i).1.lt_of_ne' hi)).2
  simp only [d0, mul_zero, add_zero, ← Finset.mul_sum, K.degree L Ω F t ht X b S M hM.pre] at e1
  have g2 : (2 : ℤ) ≤ prime_matrix_condition_of_siegel_geometry Ω F := by exact_mod_cast hg
  have e2 : (n • X.K + 0).finrank_adjoin_le_card_of_galois_labels = n * (2 * prime_matrix_condition_of_siegel_geometry Ω F - 2) := by rw [add_zero, CartierDivisor.integral_relation_over_fraction_field, cl.algebraic_extension_condition_2]
  have spe_100 := cl.field_algebra_condition_16 Ω F (n • X.K + 0) (by nlinarith)
  obtain ⟨q, hq, h1, h2⟩ := ((definable_of_prime_presentations L Ω F t ht hg X b S M hM).2.2.2.2 n 0 (by simp)).2 (by
    rw [p0, Frame.R]
    zify
    linarith) y (p0 ▸ hy)
  exact ⟨q, hq, (finite_places_bound hM definable_of_prime_presentations ht hg (by omega) hq 1).2 h1, h2⟩

end w_arith.IntermediateFieldIndependence_2.SubmoduleSystem
