module
public import P.IsEtalePolynomialPresentation_M20256

@[expose] public section

namespace Corollaries_1

open PowerSeries WeierstrassCurve

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private lemma power_series_alg_hom_constant (ι : k⟦X⟧ →ₐ[k] K) (a : k) : ι (C a) = algebraMap k K a := by
  rw [← ι.commutes a, PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]

private lemma formal_weierstrass_factor (W : WeierstrassCurve k) {P : k⟦X⟧ × k⟦X⟧}
    (hP : satisfies_weierstrass_equation W P) :
    P.2 * (1 - C W.a₁ * P.1 - C W.a₂ * P.1 ^ 2 - C W.a₃ * P.2 - C W.a₄ * P.1 * P.2 -
      C W.a₆ * P.2 ^ 2) = P.1 ^ 3 := by
  linear_combination hP.2.2

private lemma constant_coeff_weierstrass_factor (W : WeierstrassCurve k) {P : k⟦X⟧ × k⟦X⟧}
    (hP : satisfies_weierstrass_equation W P) :
    constantCoeff (1 - C W.a₁ * P.1 - C W.a₂ * P.1 ^ 2 - C W.a₃ * P.2 - C W.a₄ * P.1 * P.2 -
      C W.a₆ * P.2 ^ 2) = 1 := by
  simp [hP.1, hP.2.1]

private lemma fst_eq_zero_iff_snd_eq_zero (W : WeierstrassCurve k) {P : k⟦X⟧ × k⟦X⟧}
    (hP : satisfies_weierstrass_equation W P) : P.1 = 0 ↔ P.2 = 0 := by
  have wed_100 := constant_coeff_weierstrass_factor W hP
  have height_cons_one_le_sum : (1 - C W.a₁ * P.1 - C W.a₂ * P.1 ^ 2 - C W.a₃ * P.2 - C W.a₄ * P.1 * P.2 -
      C W.a₆ * P.2 ^ 2) ≠ 0 := fun h => by simp [h] at wed_100
  have h := formal_weierstrass_factor W hP
  constructor
  · intro ht
    have h0 : P.2 * (1 - C W.a₁ * P.1 - C W.a₂ * P.1 ^ 2 - C W.a₃ * P.2 - C W.a₄ * P.1 * P.2 -
        C W.a₆ * P.2 ^ 2) = 0 := by rw [h, ht, zero_pow (by norm_num)]
    exact (mul_eq_zero.mp h0).resolve_right height_cons_one_le_sum
  · intro hw
    rw [hw, zero_mul] at h
    exact (pow_eq_zero_iff (by norm_num)).mp h.symm

private lemma constant_coeff_curve_eval_eq_one (W : WeierstrassCurve k) {P : k⟦X⟧ × k⟦X⟧}
    (hP : satisfies_weierstrass_equation W P) : constantCoeff (weierstrass_series_eval_1 W P) = 1 := by
  simp [weierstrass_series_eval_1, hP.1, hP.2.1]

private lemma nonsingular_of_local_coordinates (W : WeierstrassCurve k) (ι : k⟦X⟧ →ₐ[k] K)
    {P : k⟦X⟧ × k⟦X⟧} (hP : satisfies_weierstrass_equation W P) (hU : ι (weierstrass_series_eval_1 W P) ≠ 0)
    (hw : ι P.2 ≠ 0) {x y : K} (hx : x * ι P.2 = ι P.1) (hy : y * ι P.2 = -1) :
    (W.baseChange K).toAffine.Nonsingular x y := by
  have hrel := congrArg ι hP.2.2
  simp only [weierstrass_series_eval_1, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, power_series_alg_hom_constant]
    at hrel hU
  rw [← hx] at hrel hU
  set w := ι P.2
  have hE : y ^ 2 + algebraMap k K W.a₁ * x * y + algebraMap k K W.a₃ * y -
      (x ^ 3 + algebraMap k K W.a₂ * x ^ 2 + algebraMap k K W.a₄ * x + algebraMap k K W.a₆) =
      0 := by
    have h3 : w ^ 3 * (y ^ 2 + algebraMap k K W.a₁ * x * y + algebraMap k K W.a₃ * y -
        (x ^ 3 + algebraMap k K W.a₂ * x ^ 2 + algebraMap k K W.a₄ * x +
          algebraMap k K W.a₆)) = 0 := by
      linear_combination (w * (y * w - 1) + algebraMap k K W.a₁ * x * w ^ 2 +
        algebraMap k K W.a₃ * w ^ 2) * hy + hrel
    exact (mul_eq_zero.mp h3).resolve_left (pow_ne_zero 3 hw)
  simp only [Affine.nonsingular_iff', Affine.equation_iff', WeierstrassCurve.baseChange,
    WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
    WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆]
  refine ⟨hE, ?_⟩
  by_contra hc
  push Not at hc
  obtain ⟨hX, hY⟩ := hc
  apply hU
  linear_combination w * hY - x * w ^ 2 * hX + 3 * w ^ 2 * hE -
    (3 * y * w - 1 + 2 * algebraMap k K W.a₁ * x * w + 3 * algebraMap k K W.a₃ * w) * hy

private lemma constant_coeff_aeval_rat_mv_polynomial {s : k⟦X⟧} (hs : constantCoeff s = 0) (p : Polynomial k) :
    constantCoeff (Polynomial.aeval s p) = p.coeff 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    cases n with
    | zero => simp
    | succ n => simp [hs, Polynomial.coeff_monomial]

private lemma transcendental_of_constant_coeff_zero {s : k⟦X⟧} (hs : constantCoeff s = 0)
    (hs0 : s ≠ 0) : Transcendental k s := by
  intro halg
  have hint := halg.isIntegral
  apply minpoly.coeff_zero_ne_zero hint hs0
  rw [← constant_coeff_aeval_rat_mv_polynomial hs, minpoly.aeval, map_zero]

private lemma transcendental_weierstrass_x (W : WeierstrassCurve k) (ι : k⟦X⟧ →ₐ[k] K)
    (hι : Function.Injective ι) {P : k⟦X⟧ × k⟦X⟧} (hP : satisfies_weierstrass_equation W P)
    (ht : P.1 ≠ 0) {x : K} (hx : x * ι P.2 = ι P.1) : Transcendental k x := by
  set v := 1 - C W.a₁ * P.1 - C W.a₂ * P.1 ^ 2 - C W.a₃ * P.2 - C W.a₄ * P.1 * P.2 -
    C W.a₆ * P.2 ^ 2
  have wed_100 : constantCoeff v ≠ 0 := by simp [v, constant_coeff_weierstrass_factor W hP]
  have h_loc_23247 := PowerSeries.mul_inv_cancel v wed_100
  have h_loc_18471 : v⁻¹ ≠ 0 := fun h => by simp [h] at h_loc_23247
  set s := P.1 ^ 2 * v⁻¹ with h_arg_4937
  have hws : P.2 = P.1 * s := by
    calc P.2 = P.2 * v * v⁻¹ := by rw [mul_assoc, h_loc_23247, mul_one]
      _ = P.1 * s := by rw [formal_weierstrass_factor W hP, h_arg_4937]; ring
  have h_loc_1576 : ι P.1 ≠ 0 := (map_ne_zero_iff ι hι).mpr ht
  have hxs : x * ι s = 1 := by
    apply mul_left_cancel₀ h_loc_1576
    rw [hws, map_mul] at hx
    linear_combination hx
  have h_mem_2192 : ι s = x⁻¹ := eq_inv_of_mul_eq_one_right hxs
  have hs : constantCoeff s = 0 := by simp [h_arg_4937, hP.1]
  have hs0 : s ≠ 0 := mul_ne_zero (pow_ne_zero 2 ht) h_loc_18471
  intro halg
  apply transcendental_of_constant_coeff_zero hs hs0
  rw [← isAlgebraic_algHom_iff ι hι, h_mem_2192]
  exact IsAlgebraic.inv_iff.mpr halg

theorem weierstrass_field_condition_holds : unique_etale_presentation_and_transcendence := by
  intro k K _ _ _ W ι hι P hP
  by_cases ht : P.1 = 0
  · have hw : P.2 = 0 := (fst_eq_zero_iff_snd_eq_zero W hP).mp ht
    refine ⟨⟨0, Or.inl ⟨ht, rfl⟩, ?_⟩, ?_⟩
    · rintro Q (⟨-, hQ⟩ | ⟨x, y, h, -, -, hy⟩)
      · exact hQ
      · rw [hw, map_zero, mul_zero] at hy
        exact absurd hy (by norm_num)
    · rintro x y h (⟨-, hQ⟩ | ⟨x', y', h', -, -, hy⟩)
      · exact absurd hQ (Affine.Point.some_ne_zero h)
      · rw [hw, map_zero, mul_zero] at hy
        exact absurd hy (by norm_num)
  · have hw : ι P.2 ≠ 0 :=
      (map_ne_zero_iff ι hι).mpr fun h => ht ((fst_eq_zero_iff_snd_eq_zero W hP).mpr h)
    have hU : ι (weierstrass_series_eval_1 W P) ≠ 0 := by
      rw [map_ne_zero_iff ι hι]
      intro h
      have := constant_coeff_curve_eval_eq_one W hP
      simp [h] at this
    have hx : ι P.1 / ι P.2 * ι P.2 = ι P.1 := div_mul_cancel₀ _ hw
    have hy : -1 / ι P.2 * ι P.2 = -1 := div_mul_cancel₀ _ hw
    refine ⟨⟨.some _ _ (nonsingular_of_local_coordinates W ι hP hU hw hx hy),
      Or.inr ⟨_, _, _, rfl, hx, hy⟩, ?_⟩, ?_⟩
    · rintro Q (⟨h0, -⟩ | ⟨x, y, h, rfl, hx', hy'⟩)
      · exact absurd h0 ht
      · have ex : x = ι P.1 / ι P.2 := eq_div_of_mul_eq hw hx'
        have specialize_coefficients : y = -1 / ι P.2 := eq_div_of_mul_eq hw hy'
        subst ex specialize_coefficients
        rfl
    · rintro x y h (⟨h0, -⟩ | ⟨x', y', h', hQ, hx', -⟩)
      · exact absurd h0 ht
      · rw [Affine.Point.some.injEq] at hQ
        rw [hQ.1]
        exact transcendental_weierstrass_x W ι hι hP ht hx'

end Corollaries_1
