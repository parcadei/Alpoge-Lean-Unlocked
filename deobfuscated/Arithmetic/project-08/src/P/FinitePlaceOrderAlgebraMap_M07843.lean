module
public import P.LocalOrderIndex_M95243

@[expose] public section

namespace w_arith.Variants_1.is_surjective_mod_prime

open Corollaries_1 IsDedekindDomain NumberField

namespace valuation_order_base_change_condition

theorem exists_prime_under {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (w : HeightOneSpectrum (𝓞 L)) :
    ∃ v : HeightOneSpectrum (𝓞 F), w.asIdeal.under (𝓞 F) = v.asIdeal :=
  ⟨⟨w.asIdeal.under (𝓞 F), inferInstance, Ideal.under_ne_bot (𝓞 F) w.ne_bot⟩, rfl⟩

theorem finite_place_order_algebra_map {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)) (x : F)
    (h : w.asIdeal.under (𝓞 F) = v.asIdeal) :
    finite_place_order w (algebraMap F L x) = w.asIdeal.ramificationIdx (𝓞 F) * finite_place_order v x := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨h.symm⟩
  have he : v.asIdeal.ramificationIdx' w.asIdeal = w.asIdeal.ramificationIdx (𝓞 F) :=
    Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot
  rw [finite_place_order, finite_place_order, ← HeightOneSpectrum.valuation_liesOver (A := 𝓞 F) (K := F) (B := 𝓞 L) L v w x, he,
    WithZero.log_pow, nsmul_eq_mul, mul_neg]

end valuation_order_base_change_condition

theorem weierstrass_model_over_number_field : valuation_order_base_change_condition := fun _ _ _ _ _ _ _ =>
  ⟨valuation_order_base_change_condition.exists_prime_under, valuation_order_base_change_condition.finite_place_order_algebra_map⟩

end w_arith.Variants_1.is_surjective_mod_prime
