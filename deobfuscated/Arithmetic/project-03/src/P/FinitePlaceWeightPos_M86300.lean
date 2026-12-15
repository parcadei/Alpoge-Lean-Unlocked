module
public import P.DerivationEmbeddingInvariance_M08333

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1.SubmoduleEstimates
open NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem finite_place_weight_pos (v : FinitePlace K) : 0 < finite_place_weight v := by
  have h0 : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact v.maximalIdeal.ne_bot
  unfold finite_place_weight
  exact_mod_cast Nat.pos_of_ne_zero h0

theorem local_ideal_log_estimate {n R : ℕ} (L : Fin R → Fin n → K)
    (T : Finset (FinitePlace K)) (h_loc_6440 : InfinitePlace K → Fin n → Fin R)
    (arithmetic_parameter_bound_3 : FinitePlace K → Fin n → Fin R) (a : FinitePlace K → Fin n → ℕ)
    (b : InfinitePlace K → Fin n → ℝ) :
    Real.exp (adelic_theta_height (DerivationEmbeddingInvariance.relations_of_local_forms L T h_loc_6440 arithmetic_parameter_bound_3) a b) =
      (∏ w, (∏ i, Real.exp (b w i)) ^ w.mult) * ∏ v ∈ T, ∏ i, finite_place_weight v ^ (-(a v i : ℤ)) := by
  show Real.exp ((∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i) -
    ∑ v ∈ T, ∑ i, (a v i : ℝ) * Real.log (finite_place_weight v)) = _
  rw [Real.exp_sub, Real.exp_sum, Real.exp_sum, div_eq_mul_inv, ← Finset.prod_inv_distrib]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [Real.exp_nat_mul, Real.exp_sum]
  · refine Finset.prod_congr rfl fun v _ => ?_
    rw [Real.exp_sum, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Real.exp_nat_mul, Real.exp_log (finite_place_weight_pos v), zpow_neg, zpow_natCast]

end w_arith.Roth_1.Subspace_1.SubmoduleEstimates
