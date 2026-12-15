module

public import P.DedekindFieldBound_M82324

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real

variable {F : Type} [Field F] [NumberField F]

private theorem finite_place_order_zero (v : HeightOneSpectrum (𝓞 F)) : finite_place_order v (0 : F) = 0 := by
  simp [finite_place_order]

private theorem log_abs_norm_pos_1 (v : HeightOneSpectrum (𝓞 F)) :
    0 < log (Ideal.absNorm v.asIdeal : ℝ) :=
  log_pos (mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)

private theorem norm_embedding_eq_abs_norm_neg_order (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : x ≠ 0) :
    ‖FinitePlace.embedding v x‖ = (Ideal.absNorm v.asIdeal : ℝ) ^ (-finite_place_order v x) := by
  obtain ⟨a, ha⟩ : ∃ a, v.valuation F x = WithZero.exp a :=
    ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff _).mpr hx)).symm⟩
  rw [FinitePlace.norm_embedding', ha, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  simp only [finite_place_order, ha, WithZero.log_exp, neg_neg]
  rfl

private theorem log_norm_eq_neg_order_mul_log_norm (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : x ≠ 0) :
    log ‖FinitePlace.embedding v x‖ = -((finite_place_order v x : ℝ) * log (Ideal.absNorm v.asIdeal)) := by
  rw [norm_embedding_eq_abs_norm_neg_order v hx, log_zpow]
  push_cast
  ring

private theorem log_max_norm_finite_place (v : HeightOneSpectrum (𝓞 F)) (x : F) :
    log⁺ ‖FinitePlace.embedding v x‖ =
      max (-(finite_place_order v x : ℝ)) 0 * log (Ideal.absNorm v.asIdeal) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [finite_place_order_zero]
  rw [posLog, log_norm_eq_neg_order_mul_log_norm v hx, max_mul_of_nonneg _ _ (log_abs_norm_pos_1 v).le, zero_mul,
    max_comm, neg_mul]

private theorem finsum_finite_places_eq_sum (f : ℝ → ℝ) (x : F) :
    ∑ᶠ w : FinitePlace F, f (w x) =
      ∑ᶠ v : HeightOneSpectrum (𝓞 F), f ‖FinitePlace.embedding v x‖ :=
  (finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm).symm

private theorem sum_places_eq_sum_embeddings (g : InfinitePlace F → ℝ) :
    ∑ w : InfinitePlace F, w.mult * g w = ∑ σ : F →+* ℂ, g (InfinitePlace.mk σ) := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ InfinitePlace.mk]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_congr rfl fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2], Finset.sum_const,
    InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]

private theorem finsum_log_finite_places {x : F} (hx : x ≠ 0) :
    ∑ᶠ w : FinitePlace F, log (w x) = -log |(Algebra.norm ℚ x : ℝ)| := by
  rw [← log_finprod fun w => FinitePlace.pos_iff.mpr hx, FinitePlace.prod_eq_inv_abs_norm hx]
  push_cast
  exact log_inv _

private theorem sum_log_embeddings {x : F} (hx : x ≠ 0) :
    ∑ σ : F →+* ℂ, log ‖σ x‖ = log |(Algebra.norm ℚ x : ℝ)| := by
  rw [← Rat.cast_abs, ← InfinitePlace.prod_eq_abs_norm,
    log_prod fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.mpr hx).ne']
  simp only [log_pow, sum_places_eq_sum_embeddings fun w => log (w x), InfinitePlace.apply]

theorem dedekind_field_bound_holds : dedekind_field_bound := by
  intro F _ _ x
  refine ⟨?_, fun hx => ?_, ?_⟩
  · rcases eq_or_ne x 0 with rfl | hx
    · simp [finite_place_order_zero]
    refine ((FinitePlace.hasFiniteMulSupport hx).preimage
      FinitePlace.equivHeightOneSpectrum.symm.injective.injOn).subset fun v wed_100 => ?_
    change ‖FinitePlace.embedding v x‖ ≠ 1
    rw [norm_embedding_eq_abs_norm_neg_order v hx, Ne, zpow_eq_one_iff_right₀ (by positivity)
      (mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).ne'), neg_eq_zero]
    exact wed_100
  · have h := finsum_log_finite_places hx
    rw [finsum_finite_places_eq_sum log x, finsum_congr fun v => log_norm_eq_neg_order_mul_log_norm v hx,
      finsum_neg_distrib, neg_inj] at h
    rw [h, sum_log_embeddings hx]
  · rw [NumberField.logHeight₁_eq, finsum_finite_places_eq_sum posLog x,
      sum_places_eq_sum_embeddings fun w => log⁺ (w x), add_comm,
      finsum_congr (log_max_norm_finite_place · x)]
    simp only [InfinitePlace.apply, posLog_eq_log_max_one (norm_nonneg _)]

end Corollaries_1
