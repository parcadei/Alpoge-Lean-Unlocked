module
public import P.PadicCurveRelation_M58766

@[expose] public section

namespace Corollaries_1.ConductorCount_1

open WeierstrassCurve

private lemma dvd_iff_of_quotient_mk_eq {R : Type*} [CommRing R] {q d a b : R} (hq : q ∣ d)
    (h : Ideal.Quotient.mk (Ideal.span {d}) a = Ideal.Quotient.mk (Ideal.span {d}) b) :
    q ∣ a ↔ q ∣ b := by
  have hab : q ∣ a - b := hq.trans (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h))
  exact ⟨fun ha => by simpa using dvd_sub ha hab, fun hb => by simpa using dvd_add hb hab⟩

private lemma prime_pow_dvd_iff_of_valuation_eq {p : ℕ} [Fact p.Prime] {x y : ℤ_[p]} (hx : x ≠ 0)
    (hy : y ≠ 0) (h : x.valuation = y.valuation) (j : ℕ) :
    (p : ℤ_[p]) ^ j ∣ x ↔ (p : ℤ_[p]) ^ j ∣ y := by
  rw [← Ideal.mem_span_singleton, ← Ideal.mem_span_singleton,
    PadicInt.mem_span_pow_iff_le_valuation x hx, PadicInt.mem_span_pow_iff_le_valuation y hy, h]

theorem weierstrass_prime_congruence_criterion : curve_prime_divisibility_condition_1 := by
  intro p _ W W' κ T hT h_loc_6437 h₁ h₂ h₃ h₄ h₆ h_loc_21985 wed_100 hΔ hW
  set f := Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ T})
  have h_loc_8915 : f W'.a₄ = f W.a₄ := Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr h₄)
  have h_ne_zero_923 : f W'.a₆ = f W.a₆ := Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr h₆)
  have is_unit_of_matrix_base_change : W'.map f = W.map f := by
    ext <;> simp [h₁, h₂, h₃, h_loc_8915, h_ne_zero_923]
  have hb₂ : W'.b₂ = W.b₂ := by simp [b₂, h₁, h₂]
  have h_loc_19943 : f W'.b₆ = f W.b₆ := by simpa using congrArg b₆ is_unit_of_matrix_base_change
  have h_loc_24234 : f W'.b₈ = f W.b₈ := by simpa using congrArg b₈ is_unit_of_matrix_base_change
  have hc₄ : f W'.c₄ = f W.c₄ := by simpa using congrArg c₄ is_unit_of_matrix_base_change
  have hdisc : f (cubicDisc_1 W') = f (cubicDisc_1 W) := by
    simp only [cubicDisc_1, map_sub, map_add, map_mul, map_pow, map_ofNat, h₂, h_loc_8915, h_ne_zero_923]
  have h_loc_13741 : f (W'.a₄ ^ 2 - 4 * W.a₂ * W'.a₆) = f (W.a₄ ^ 2 - 4 * W.a₂ * W.a₆) := by
    simp only [map_sub, map_mul, map_pow, map_ofNat, h_loc_8915, h_ne_zero_923]
  have tr := fun {a b : ℤ_[p]} (h : f a = f b) {q : ℤ_[p]} (hq : q ∣ (p : ℤ_[p]) ^ T) =>
    dvd_iff_of_quotient_mk_eq hq h
  have h_loc_20886 := prime_pow_dvd_iff_of_valuation_eq h_loc_21985 hΔ wed_100
  cases κ
  case h_arg_5960 n =>
    have hn := h_loc_6437 n rfl
    cases n <;>
      simp (disch := first | exact pow_dvd_pow _ (by omega) | exact dvd_pow_self _ (by omega))
        only [has_reduction_type, HasStarOrders_1, SatisfiesStarCondition_1, HasCoefficientOrders_1, h₁, h₂, h₃,
          tr h_loc_8915, tr h_ne_zero_923, tr h_loc_19943, tr h_loc_13741, tr hdisc] at hW ⊢ <;>
      exact hW
  all_goals
    simp (disch := first | exact pow_dvd_pow _ (by omega) | exact dvd_pow_self _ (by omega))
      only [has_reduction_type, HasCuspAtOrigin_1, HasCoefficientOrders_1, h₁, h₂, h₃, hb₂, h_loc_20886,
        tr h_loc_8915, tr h_ne_zero_923, tr h_loc_19943, tr h_loc_24234, tr hc₄] at hW ⊢
    exact hW

end Corollaries_1.ConductorCount_1
