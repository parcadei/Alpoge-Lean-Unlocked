module
public import P.FiniteSupportFinitePlaceOrder_M46181

@[expose] public section

noncomputable section

namespace w_arith.IntegralWeierstrassModels_2

open NumberField IsDedekindDomain Real

private theorem finite_place_eq_norm_rpow_order {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : x ≠ 0) :
    FinitePlace.mk v x = (Ideal.absNorm v.asIdeal : ℝ) ^ (-finite_place_order v x) := by
  have com_102 : v.valuation F x ≠ 0 := by simpa using hx
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', finite_place_order, neg_neg,
    WithZeroMulInt.toNNReal_neg_apply _ com_102]
  push_cast
  congr 1
  obtain ⟨k, hk⟩ : ∃ k : ℤ, WithZero.exp k = v.valuation F x := ⟨_, WithZero.exp_log com_102⟩
  revert com_102
  rw [← hk]
  intro com_102
  rfl

theorem finite_place_pos_log_eq_order_formula : dedekind_ideal_condition_43 := by
  intro F _ _ v x hx
  have hN : 0 ≤ log_residue_norm v := by
    unfold log_residue_norm
    exact Real.log_nonneg (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v).le)
  rw [finite_place_eq_norm_rpow_order v hx, Real.posLog, Real.log_zpow, max_mul_of_nonneg _ _ hN,
    zero_mul]
  push_cast
  rfl

end w_arith.IntegralWeierstrassModels_2
