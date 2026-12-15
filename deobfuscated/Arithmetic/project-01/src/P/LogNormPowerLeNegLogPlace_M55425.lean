module

public import P.IdealBoundOfNormAndFactorization_M48077

public section

noncomputable section
namespace w_arith.Variants_1.height_bound_with_error.arithmetic_coordinate_condition
open NumberField Ideal

namespace has_bounded_ideal_norm

variable {F : Type} [Field F] [NumberField F]

theorem one_le_abs_norm (w : FinitePlace F) : (1 : ℝ) ≤ (absNorm w.maximalIdeal.asIdeal : ℝ) := by
  exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).le

theorem log_norm_power_le_neg_log_place (w : FinitePlace F) {I : Ideal (𝓞 F)} {y : 𝓞 F} (hy : y ∈ I) (hy0 : y ≠ 0) :
    Real.log ((absNorm w.maximalIdeal.asIdeal : ℝ) ^ multiplicity w.maximalIdeal.asIdeal I) ≤
      -Real.log (w (y : F)) := by
  have hlo_136 : span {y} ≠ ⊥ := mt Submodule.span_singleton_eq_bot.mp hy0
  have bounded_field_representation_one := FinitePlace.apply_mul_absNorm_pow_eq_one w hy0
  have hN := one_le_abs_norm w
  have hmul : multiplicity w.maximalIdeal.asIdeal I ≤ multiplicity w.maximalIdeal.asIdeal (span {y}) := by
    have hfin : FiniteMultiplicity w.maximalIdeal.asIdeal (span {y}) :=
      FiniteMultiplicity.of_prime_left w.maximalIdeal.prime hlo_136
    refine hfin.le_multiplicity_of_pow_dvd ((pow_multiplicity_dvd _ _).trans ?_)
    exact Ideal.dvd_iff_le.mpr ((span_singleton_le_iff_mem _).mpr hy)
  have hneg : -Real.log (w (y : F)) =
      Real.log ((absNorm w.maximalIdeal.asIdeal : ℝ) ^ multiplicity w.maximalIdeal.asIdeal (span {y})) := by
    rw [← Real.log_inv, eq_inv_of_mul_eq_one_right bounded_field_representation_one]
  rw [hneg]
  exact Real.log_le_log (pow_pos (lt_of_lt_of_le one_pos hN) _) (pow_le_pow_right₀ hN hmul)

theorem ideal_multiplicity_norm_bound {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) :
    (absNorm I : ℝ) = ∏ᶠ w : FinitePlace F,
      (absNorm w.maximalIdeal.asIdeal : ℝ) ^ multiplicity w.maximalIdeal.asIdeal I := by
  conv_lhs => rw [← FinitePlace.finprod_finitePlace_pow_multiplicity hI]
  have h := ((Nat.castRingHom ℝ).toMonoidHom.comp absNorm.toMonoidHom).map_finprod
    (FinitePlace.hasFiniteMulSupport_fun_pow_multiplicity hI id)
  simpa using h

end has_bounded_ideal_norm

open has_bounded_ideal_norm in
theorem bounded_ideal_norm : has_bounded_ideal_norm := by
  intro F φ _ _ _ I x hx b
  rcases eq_or_ne I ⊥ with rfl | hI
  · rw [absNorm_bot, Nat.cast_zero, Real.log_zero, ← finsum_neg_distrib]
    exact finsum_nonneg fun w => absurd ((Submodule.mem_bot _).mp (hx (b w)).1) (hx (b w)).2
  rw [ideal_multiplicity_norm_bound hI,
    Real.log_finprod fun w => pow_pos (lt_of_lt_of_le one_pos (one_le_abs_norm w)) _, ← finsum_neg_distrib]
  refine finsum_le_finsum ?_ ?_ fun w => log_norm_power_le_neg_log_place w (hx (b w)).1 (hx (b w)).2
  · refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport_fun_pow_multiplicity hI
      fun J => (absNorm J : ℝ)) fun w hw h => hw ?_
    simp [h]
  · refine Set.Finite.subset (Set.finite_iUnion fun f => FinitePlace.hasFiniteMulSupport_int (hx f).2)
      fun w hw => Set.mem_iUnion.mpr ⟨b w, fun h => hw ?_⟩
    simp [h]

end w_arith.Variants_1.height_bound_with_error.arithmetic_coordinate_condition
