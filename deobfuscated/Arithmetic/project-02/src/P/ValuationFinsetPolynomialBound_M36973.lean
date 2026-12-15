import P.NormalLevelSubgroup_M70914
import P.SupportPartialDegreeAdd_M13587

namespace w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion

open Module TensorProduct
open scoped NNReal Classical

theorem valuation_finset_polynomial_bound : polynomial_normalization_condition_1 := by
  intro hm hF hL L Ω F _ _ _ _ _ _ t ht hg X b S M hM a a' i v
  have hz : X.D (M.z v) ≠ 0 := (hm.vertex L Ω F t ht X b S M hM.pre v).2.2
  set w := (X.D (M.z v))⁻¹ with hw
  have hw0 : w ≠ 0 := inv_ne_zero hz
  have e : ∀ (n : ℤ) q, q / X.D (M.z v) ^ n = w ^ n * q := fun n q => by rw [hw, inv_zpow, div_eq_inv_mul]
  have aev_100 : ∀ f, M.v v ((w • X.D) f) ≤ M.v v f :=
    hM.aev_100 v ((w • X.D).restrictScalars ℤ) (fun c => by simp) (by simp [hw, hz])
  have dependence_of_maximal_independent : ∀ (j : ℕ) f, M.v v ((w • X.D)^[j] f) ≤ M.v v f := fun j f => by
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact Function.iterate_succ_apply' _ j f ▸ (aev_100 _).trans ih
  refine ⟨fun s hs wed_100 => ?_, fun I _ q q' hq hq' wed_100 => mem_cone_ideal_iff_1.2 fun j hj => ?_⟩
  · have hs' : (w ^ a) ⊗ₜ[Ω] (w ^ a') * s ∈ sums_1 Ω {f | M.v v f ≤ 1} {f | M.v v f ≤ 1} :=
      tmul_mul_mem_sums (fun f hf => e a f ▸ hf) (fun f hf => e a' f ▸ hf) hs
    rw [AnalyticLocalSection.complex_differentiable_iff_antilinear_zero, e, zpow_add₀ hw0, zpow_add₀ hw0, zpow_natCast, ← (hL Ω F X.D w _ _ i s wed_100).2]
    refine tensor_sums_induction (p := fun s => M.v v (exists_congruent_lift_of_small_coordinates (w • X.D) i s) ≤ 1) (fun f hf q hq => ?_) (by simp)
      (fun s t hs ht => ?_) (fun s hs => ?_) hs'
    · rw [tensor_iterate_apply, map_mul]
      exact mul_le_one' hf ((dependence_of_maximal_independent i q).trans hq)
    · rw [map_add]
      exact (Valuation.map_add _ _ _).trans (max_le hs ht)
    · rwa [map_neg, Valuation.map_neg]
  · have h_loc_17022 : ∀ (j : ℕ) f, M.v v f ≤ 1 → M.red v ((w • X.D)^[j] f) = (S.X v).D^[j] (M.red v f) := fun j f hf => by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih,
          ← (hF L Ω F t ht hg X b S M hM).1 v _ ((dependence_of_maximal_independent j f).trans hf), AnalyticLocalSection.cusp_norm_bounds, e, zpow_one]
        rfl
    have h0 := mem_cone_ideal_iff_1.1 (hL Ω F X.D w (w ^ a) (w ^ a') i _ wed_100).1 j hj
    simp only [Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, map_sum, tensor_iterate_apply, ← e] at h0
    have h1 := congrArg (M.red v) h0
    rw [hM.toCompatibleValuationReductions.red_zero, (hM.toCompatibleValuationReductions.residue_sum_smul_2 _ _ fun l _ => ?_).1] at h1
    · rw [map_sum, ← h1]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [tensor_iterate_apply, hM.reduce_prime_pow_mul _ _ _ (hq l) ((dependence_of_maximal_independent j _).trans (hq' l)), h_loc_17022 j _ (hq' l)]
      rfl
    · rw [map_mul]
      exact mul_le_one' (hq l) ((dependence_of_maximal_independent j _).trans (hq' l))

end w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion
