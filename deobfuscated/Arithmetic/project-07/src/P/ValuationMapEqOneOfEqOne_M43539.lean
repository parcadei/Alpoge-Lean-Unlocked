module
public import P.UpperHalfPlanePoint_M88599
public import P.NumberFieldCondition_M73365
public import P.ModularReductionOfValuation_M71939
public import P.FinitePlaceOrderMap_M61091

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

section h_arg_10255

variable {K : Type} [Field K] [NumberField K] (u : HeightOneSpectrum (𝓞 K))

private lemma finite_place_order_nonneg_1 {x : K} (h : u.valuation K x ≤ 1) :
    0 ≤ finite_place_order u x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [finite_place_order]
  have wed_100 : u.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have hl : WithZero.log (u.valuation K x) ≤ 0 := by
    rw [← WithZero.exp_le_exp, WithZero.exp_log wed_100, WithZero.exp_zero]
    exact h
  unfold finite_place_order
  omega

private lemma finite_place_order_zero_of_unit {x : K} (h : u.valuation K x = 1) :
    finite_place_order u x = 0 := by
  simp [finite_place_order, h]

private lemma valuation_eq_one_of_order_zero {x : K} (hx : x ≠ 0) (h : finite_place_order u x = 0) :
    u.valuation K x = 1 := by
  have wed_100 : u.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have hl : WithZero.log (u.valuation K x) = 0 := by simpa [finite_place_order] using h
  rw [← WithZero.exp_log wed_100, hl, WithZero.exp_zero]

private lemma valuation_nat_cast_le_one_7 (n : ℕ) : u.valuation K n ≤ 1 := by
  simpa using u.valuation_le_one (K := K) (n : 𝓞 K)

end h_arg_10255

section Torsion

variable {F L : Type} [Field F] [Field L] [Algebra F L]

private lemma galois_map_affine_point_1 {W : WeierstrassCurve F} (σ : L ≃ₐ[F] L)
    (P : (W.baseChange L).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L) P).xRep 0 = σ (P.xRep 0) := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [WeierstrassCurve.Affine.Point.map, WeierstrassCurve.Affine.Point.xRep]
  · simp [WeierstrassCurve.Affine.Point.map_some]

private lemma galois_map_point_ne_zero {W : WeierstrassCurve F} (σ : L ≃ₐ[F] L)
    {P : (W.baseChange L).toAffine.Point} (hP : P ≠ 0) :
    WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L) P ≠ 0 := by
  rcases P with _ | ⟨x, y, h⟩
  · exact absurd rfl hP
  · rw [WeierstrassCurve.Affine.Point.map_some]
    exact WeierstrassCurve.Affine.Point.some_ne_zero _

end Torsion

private lemma weierstrass_invariant_ratio_pow_twelve {F : Type} [Field F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    (W.c₄ * W.c₆ / W.Δ) ^ 12 = jInv_1 W ^ 4 * (jInv_1 W - 1728) ^ 6 / W.Δ ^ 2 := by
  have h1 : jInv_1 W - 1728 = W.c₆ ^ 2 / W.Δ := by
    rw [jInv_1, eq_div_iff hΔ, sub_mul, div_mul_cancel₀ _ hΔ]
    linear_combination (-1 : F) * W.c_relation
  rw [h1, jInv_1]
  field_simp

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

omit [FiniteDimensional F L] [IsGalois F L] in
private lemma valuation_map_eq_one_of_eq_one {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : prime_lies_over w v) {x : F} (hx : v.valuation F x = 1) :
    w.valuation L (algebraMap F L x) = 1 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hx
    exact zero_ne_one hx
  refine valuation_eq_one_of_order_zero w ((map_ne_zero _).2 hx0) ?_
  rw [finite_place_order_map hwv, finite_place_order_zero_of_unit v hx, mul_zero]

theorem weierstrass_valuation_estimate
    (h_mem_374 : modular_torsion_coordinate_invariance) (h_le_3977 : torsion_coordinate_fourier_expansion) (analytic_compatibility_1 : modular_torsion_square_and_cube) (h_loc_8291 : torsion_separation_and_pair_fourier_expansions)
    (h_loc_8905 : valuation_condition) (h_loc_3778 : polynomial_evaluation_valuation_condition) (h_mem_1851 : modular_discriminant_surj_and_orbit_fibers) (blo_104 : modular_value_eq_discriminant)
    (h_loc_3705 : number_field_dedekind_condition) (h_lt_508 : number_field_condition)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ}
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P : WeierstrassLevelStructure F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : prime_lies_over w v) (h_le_5589 : finite_place_order v (6 * p : F) = 0)
    (hj₁ : v.valuation F (jInv_1 W) ≤ 1) (degree_budget : ¬ v.valuation F (jInv_1 W) < 1)
    (hj₂ : ¬ v.valuation F (jInv_1 W - 1728) < 1) {σ : L ≃ₐ[F] L}
    {M : Matrix (Fin 2) (Fin 2) (ZMod p)} (hσ : IsInertiaAt_1 w σ) (hM : torsion_action_compatible P.e σ M) :
    ∃ s : ZMod p, M = s • 1 := by
  have hj : 0 ≤ finite_place_order v (jInv_1 W) := finite_place_order_nonneg_1 v hj₁
  have h_ne_41 : v.valuation F (jInv_1 W) = 1 := le_antisymm hj₁ (not_lt.1 degree_budget)
  have h1728 : v.valuation F (1728 : F) ≤ 1 := by
    exact_mod_cast valuation_nat_cast_le_one_7 v 1728
  have h_loc_19657 : v.valuation F (jInv_1 W - 1728) = 1 :=
    le_antisymm ((Valuation.map_sub _ _ _).trans (max_le hj₁ h1728)) (not_lt.1 hj₂)
  obtain ⟨minimal_polynomial_matrix_identity, h_loc_132⟩ : ∃ minimal_polynomial_matrix_identity : L, minimal_polynomial_matrix_identity = algebraMap F L (jInv_1 W) := ⟨_, rfl⟩
  have h_loc_11716 : w.valuation L minimal_polynomial_matrix_identity = 1 := by rw [h_loc_132]; exact valuation_map_eq_one_of_eq_one hwv h_ne_41
  have h_loc_23082 : w.valuation L (minimal_polynomial_matrix_identity - 1728) = 1 := by
    rw [h_loc_132, ← map_ofNat (algebraMap F L) 1728, ← map_sub]
    exact valuation_map_eq_one_of_eq_one hwv h_loc_19657
  set X : (Fin 2 → ZMod p) → L := fun b => (P.e b).xRep 0 + algebraMap F L W.b₂ / 12 with hX
  set C : L := algebraMap F L (W.c₄ * W.c₆ / W.Δ) with hC
  set D : L := algebraMap F L W.Δ ^ 2 with hD
  have h_loc_291 : C ^ 12 = minimal_polynomial_matrix_identity ^ 4 * (minimal_polynomial_matrix_identity - 1728) ^ 6 / D := by
    rw [hC, ← map_pow, weierstrass_invariant_ratio_pow_twelve W hΔ, map_div₀, map_mul, map_pow, map_pow,
      map_pow, map_sub, map_ofNat, h_loc_132]
  have h_loc_14091 : w.valuation L (C ^ 12) * w.valuation L D = 1 := by
    have hD0 : D ≠ 0 := pow_ne_zero _ ((map_ne_zero _).2 hΔ)
    rw [← map_mul, h_loc_291, div_mul_cancel₀ _ hD0, map_mul, map_pow, map_pow, h_loc_11716, h_loc_23082]
    simp
  have hint : ∀ a, a ≠ 0 → w.valuation L (C * X a) ≤ 1 := by
    intro a ha
    have hY := modular_reduction_of_valuation h_mem_374 h_le_3977 analytic_compatibility_1 h_loc_8291 h_loc_8905 h_loc_3778 h_mem_1851 blo_104 hΔ hp hζ P hwv h_le_5589
      hj a ha
    have h12 : w.valuation L ((C * X a) ^ 12) ≤ 1 := by
      have e : (C * X a) ^ 12 = C ^ 12 * D * (X a ^ 12 / D) := by
        have hD0 : D ≠ 0 := pow_ne_zero _ ((map_ne_zero _).2 hΔ)
        field_simp
      rw [e, map_mul, map_mul, h_loc_14091, one_mul]
      exact hY
    rw [map_pow] at h12
    exact (pow_le_one_iff (by norm_num)).1 h12
  have h_loc_23703 : ∀ a, σ (X a) = X (M.mulVec a) := by
    intro a
    simp only [hX]
    rw [map_add, map_div₀, AlgEquiv.commutes, map_ofNat, ← galois_map_affine_point_1 σ, hM a]
  have h_loc_8553 : ∀ a, a ≠ 0 → w.valuation L (C * X (M.mulVec a) - C * X a) < 1 := by
    intro a ha
    have h := hσ (C * X a) (hint a ha)
    rwa [map_mul, hC, AlgEquiv.commutes, ← hC, h_loc_23703] at h
  have hsep : ∀ a b, a ≠ 0 → b ≠ 0 → a ≠ b → a ≠ -b → w.valuation L (C * X a - C * X b) = 1 := by
    intro a b ha hb hab hab'
    have hU := elliptic_modular_valuation_result h_mem_374 h_le_3977 analytic_compatibility_1 h_loc_8291 h_loc_8905 h_loc_3778 h_mem_1851 blo_104 hΔ hp hζ P hwv h_le_5589
      hj a b ha hb hab hab'
    have e : (C * X a - C * X b) ^ 12 =
        C ^ 12 * D * (((P.e a).xRep 0 - (P.e b).xRep 0) ^ 12 / algebraMap F L W.Δ ^ 2) := by
      have hD0 : D ≠ 0 := pow_ne_zero _ ((map_ne_zero _).2 hΔ)
      rw [← hD]
      simp only [hX]
      field_simp
      ring
    have h12 : w.valuation L (C * X a - C * X b) ^ 12 = 1 := by
      rw [← map_pow, e, map_mul, map_mul, h_loc_14091, one_mul, hU]
    exact (pow_eq_one_iff_of_nonneg zero_le (by norm_num)).1 h12
  have projection_intertwines_matrix : ∀ a, M.mulVec a = a ∨ M.mulVec a = -a := by
    intro a
    rcases eq_or_ne a 0 with rfl | ha
    · left
      simp
    have h_lt_686 : M.mulVec a ≠ 0 := by
      intro h0
      have h := hM a
      rw [h0, map_zero] at h
      exact galois_map_point_ne_zero σ
        (fun h' => ha (P.emi_100 (by rw [h', map_zero]))) h
    by_contra eva_108
    push Not at eva_108
    have h1 := hsep _ _ h_lt_686 ha eva_108.1 eva_108.2
    have h2 := h_loc_8553 a ha
    rw [h1] at h2
    exact lt_irrefl _ h2
  have h_le_1056 : 7 ≤ p := by omega
  have hμ : ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))).card ≤ 6 :=
    (Finset.card_le_two).trans (by norm_num)
  obtain ⟨U, hU, hMU⟩ := h_loc_3778 p {1, -1} M 1 h_le_1056 hμ fun a => by
    rcases projection_intertwines_matrix a with h | h
    · exact ⟨1, by simp, by simp [h]⟩
    · exact ⟨-1, by simp, by simp [h, Matrix.neg_mulVec]⟩
  rw [Matrix.mul_one] at hMU
  rcases Finset.mem_insert.1 hU with rfl | hU
  · exact ⟨1, by simp [hMU]⟩
  · rw [Finset.mem_singleton.1 hU] at hMU
    exact ⟨-1, by simp [hMU]⟩

end Corollaries_1
