module
public import P.NumberFieldBoundParameters_M94702

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module

variable {L : Type} [Field L] [NumberField L]

private lemma unzero_to_add_eq_log {x : WithZero (Multiplicative ℤ)} (hx : x ≠ 0) :
    (WithZero.unzero hx).toAdd = WithZero.log x := by
  lift x to Multiplicative ℤ using hx
  rfl

theorem log_abs_norm_pos (v : HeightOneSpectrum (𝓞 L)) :
    0 < log (Ideal.absNorm v.asIdeal : ℝ) := by
  exact Real.log_pos (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)

theorem log_finite_place_eq_neg_order_mul_log_norm_1 {x : L} (hx : x ≠ 0) (v : HeightOneSpectrum (𝓞 L)) :
    log (FinitePlace.mk v x) = -(finite_place_order v x : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  have wed_100 : v.valuation L x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ wed_100, NNReal.coe_zpow, Real.log_zpow,
    unzero_to_add_eq_log, finite_place_order, Int.cast_neg, neg_neg, NNReal.coe_natCast]

theorem log_plus_finite_place_eq_order_mul_log_norm (x : L) (v : HeightOneSpectrum (𝓞 L)) :
    log⁺ (FinitePlace.mk v x) =
      max 0 (-(finite_place_order v x : ℝ)) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [finite_place_order]
  · change max 0 (log (FinitePlace.mk v x)) = _
    rw [log_finite_place_eq_neg_order_mul_log_norm_1 hx v,
      max_mul_of_nonneg _ _ (log_abs_norm_pos v).le, zero_mul]

theorem finsum_finite_places_eq_finsum_primes (f : FinitePlace L → ℝ) :
    ∑ᶠ w : FinitePlace L, f w = ∑ᶠ v : HeightOneSpectrum (𝓞 L), f (FinitePlace.mk v) :=
  (finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm).symm

end Corollaries_1
