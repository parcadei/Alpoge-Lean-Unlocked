module
public import P.ModularResidueValue_M31420

@[expose] public section

namespace Corollaries_1
namespace WeierstrassGoodReduction
open IsDedekindDomain NumberField WeierstrassCurve Module
open scoped Classical

variable {F : Type} [Field F] [NumberField F]

private lemma abs_add_eq_left_of_lt_2 {K : Type} [Field K] {v : AbsoluteValue K ℝ} (wed_100 : IsNonarchimedean v)
    {a b : K} (h : v b < v a) : v (a + b) = v a := by
  apply le_antisymm
  · exact (wed_100 a b).trans (max_le le_rfl h.le)
  · by_contra! h'
    have : v a ≤ max (v (a + b)) (v (-b)) := by simpa using wed_100 (a + b) (-b)
    rw [AbsoluteValue.map_neg] at this
    exact absurd this (not_le.mpr (max_lt h' h))

private lemma nat_cast_le_one_of_nonarchimedean_3 {K : Type} [Field K] {v : AbsoluteValue K ℝ} (wed_100 : IsNonarchimedean v)
    (n : ℕ) : v n ≤ 1 :=
  wed_100.apply_natCast_le_one (by simp) (by simp)

section Node

variable {K : Type} [Field K]

private noncomputable def curve_of_j (j : K) : WeierstrassCurve K :=
  ⟨1, 0, 0, -36 / (j - 1728), -1 / (j - 1728)⟩

private lemma curve_of_j_b_two (j : K) : (curve_of_j j).b₂ = 1 := by
  simp [curve_of_j, WeierstrassCurve.b₂]

private lemma curve_of_j_b_four (j : K) : (curve_of_j j).b₄ = -72 / (j - 1728) := by
  simp [curve_of_j, WeierstrassCurve.b₄]; ring

private lemma curve_of_j_b_six (j : K) : (curve_of_j j).b₆ = -4 / (j - 1728) := by
  simp [curve_of_j, WeierstrassCurve.b₆]; ring

private lemma curve_of_j_b_eight (j : K) (hD : j - 1728 ≠ 0) :
    (curve_of_j j).b₈ = -(j - 1728 + 1296) / (j - 1728) ^ 2 := by
  simp [curve_of_j, WeierstrassCurve.b₈]; field_simp; ring

private lemma curve_of_j_c_four_1 (j : K) (hD : j - 1728 ≠ 0) : (curve_of_j j).c₄ = j / (j - 1728) := by
  simp [curve_of_j, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; field_simp; ring

private lemma curve_of_j_c_six (j : K) (hD : j - 1728 ≠ 0) : (curve_of_j j).c₆ = -j / (j - 1728) := by
  simp [curve_of_j, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆]; field_simp; ring

private lemma curve_of_j_discriminant (j : K) (hD : j - 1728 ≠ 0) : (curve_of_j j).Δ = j ^ 2 / (j - 1728) ^ 3 := by
  simp [curve_of_j, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]; field_simp; ring

private lemma curve_of_j_invariant (j : K) (hj : j ≠ 0) (hD : j - 1728 ≠ 0) : (curve_of_j j).c₄ ^ 3 / (curve_of_j j).Δ = j := by
  rw [curve_of_j_c_four_1 j hD, curve_of_j_discriminant j hD]; field_simp

private lemma inv_power_ratio_eq_square (u a b : K) (hu : u ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    u⁻¹ ^ 4 * a * b / (u⁻¹ ^ 6 * b * a) = u ^ 2 := by
  field_simp

private lemma recover_translation [CharZero K] (u b r : K) (hu : u ≠ 0) :
    (u ^ 2 * (u⁻¹ ^ 2 * (b + 12 * r)) - b) / 12 = r := by
  field_simp; ring

end Node

private lemma base_change_j_eq_map (W : WeierstrassCurve F) [(W.baseChange (AlgebraicClosure F)).IsElliptic] :
    (W.baseChange (AlgebraicClosure F)).j = algebraMap F _ (W.c₄ ^ 3 / W.Δ) := by
  simp only [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ',
    WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, WeierstrassCurve.map_c₄, map_div₀, map_pow]
  ring

theorem exists_local_uniform_crt (h_subset_27 : serre_uniformity_statement) (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (wed_100 : IsNonarchimedean v) (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0)
    (hj : 1 < v (algebraMap F (AlgebraicClosure F) (jInv_1 W))) :
    ∃ (eventually_zero_of_wronskian_eq_zero : WeierstrassCurve F) (mem_subfield_of_algebraic_sequence r : F), eventually_zero_of_wronskian_eq_zero.Δ ≠ 0 ∧ mem_subfield_of_algebraic_sequence ≠ 0 ∧
      absolute_value_weierstrass_curve_condition v (eventually_zero_of_wronskian_eq_zero.baseChange (AlgebraicClosure F)) ∧
      v (algebraMap F (AlgebraicClosure F) eventually_zero_of_wronskian_eq_zero.Δ) * v (algebraMap F (AlgebraicClosure F) (jInv_1 W)) = 1 ∧
      ∃ e : weierstrass_representation_space eventually_zero_of_wronskian_eq_zero ≃+ weierstrass_representation_space W, ∀ P, P ≠ 0 →
        (e P).xRep 0 = algebraMap F _ mem_subfield_of_algebraic_sequence * P.xRep 0 + algebraMap F _ r := by
  set K := AlgebraicClosure F
  set j := jInv_1 W with h_loc_22285
  set φ := algebraMap F K with hφ
  set x := v (φ j) with hx
  have hx0 : 0 < x := by linarith
  have hj0 : j ≠ 0 := by intro h; rw [hx, h, map_zero, map_zero] at hj; linarith
  have h_loc_18716 : ∀ n : ℕ, v (φ n) < x := fun n => by
    rw [map_natCast]; exact (nat_cast_le_one_of_nonarchimedean_3 wed_100 n).trans_lt hj
  have hD : v (φ (j - 1728)) = x := by
    rw [map_sub, sub_eq_add_neg]
    refine abs_add_eq_left_of_lt_2 wed_100 ?_
    rw [AbsoluteValue.map_neg]; simpa using h_loc_18716 1728
  have hD0 : j - 1728 ≠ 0 := by intro h; rw [h, map_zero, map_zero] at hD; linarith
  have hD' : v (φ (j - 1728 + 1296)) = x := by
    rw [map_add, ← hD]
    refine abs_add_eq_left_of_lt_2 wed_100 ?_
    rw [hD]; simpa using h_loc_18716 1296
  set eventually_zero_of_wronskian_eq_zero := curve_of_j j with h_ne_zero_699
  have h_ne_zero_829 : eventually_zero_of_wronskian_eq_zero.Δ ≠ 0 := by rw [h_ne_zero_699, curve_of_j_discriminant j hD0]; exact div_ne_zero (pow_ne_zero _ hj0) (pow_ne_zero _ hD0)
  have h_loc_1308 : v (φ eventually_zero_of_wronskian_eq_zero.b₈) = x⁻¹ := by
    rw [h_ne_zero_699, curve_of_j_b_eight j hD0, map_div₀, map_neg, map_pow, map_div₀, AbsoluteValue.map_neg,
      map_pow, hD', hD]; field_simp
  have h_loc_15306 : v (φ eventually_zero_of_wronskian_eq_zero.b₄) ≤ x⁻¹ := by
    rw [h_ne_zero_699, curve_of_j_b_four j, map_div₀, map_div₀, hD, div_eq_mul_inv]
    have : v (φ (-72)) ≤ 1 := by
      rw [map_neg, AbsoluteValue.map_neg, hφ, map_ofNat]; simpa using nat_cast_le_one_of_nonarchimedean_3 wed_100 72
    nlinarith [inv_pos.mpr hx0]
  have h_loc_13604 : v (φ eventually_zero_of_wronskian_eq_zero.b₆) ≤ x⁻¹ := by
    rw [h_ne_zero_699, curve_of_j_b_six j, map_div₀, map_div₀, hD, div_eq_mul_inv]
    have : v (φ (-4)) ≤ 1 := by
      rw [map_neg, AbsoluteValue.map_neg, hφ, map_ofNat]; simpa using nat_cast_le_one_of_nonarchimedean_3 wed_100 4
    nlinarith [inv_pos.mpr hx0]
  have ind_103 : absolute_value_weierstrass_curve_condition v (eventually_zero_of_wronskian_eq_zero.baseChange K) := by
    simp only [absolute_value_weierstrass_curve_condition, WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄,
      WeierstrassCurve.map_b₆, WeierstrassCurve.map_b₈]
    refine ⟨by rw [h_ne_zero_699, curve_of_j_b_two, map_one, AbsoluteValue.map_one], by rw [h_loc_1308]; exact h_loc_15306,
      by rw [h_loc_1308]; exact h_loc_13604, by rw [h_loc_1308]; exact inv_lt_one_of_one_lt₀ hj, ?_⟩
    intro h; rw [h, AbsoluteValue.map_zero] at h_loc_1308; exact (inv_pos.mpr hx0).ne' h_loc_1308.symm
  have h_loc_17330 : v (φ eventually_zero_of_wronskian_eq_zero.Δ) * x = 1 := by
    rw [h_ne_zero_699, curve_of_j_discriminant j hD0, map_div₀, map_pow, map_pow, map_div₀, map_pow,
      map_pow, hD]; field_simp; rfl
  set E := W.baseChange K with hE
  set E' := eventually_zero_of_wronskian_eq_zero.baseChange K with hle_121
  have h_loc_15460 : E.IsElliptic := ⟨by
    rw [hE, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact isUnit_iff_ne_zero.mpr ((map_ne_zero φ).mpr hΔ)⟩
  have h_loc_20284 : E'.IsElliptic := ⟨by
    rw [hle_121, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact isUnit_iff_ne_zero.mpr ((map_ne_zero φ).mpr h_ne_zero_829)⟩
  have h_loc_15441 : E.j = E'.j := by
    rw [@base_change_j_eq_map F _ _ W h_loc_15460, @base_change_j_eq_map F _ _ eventually_zero_of_wronskian_eq_zero h_loc_20284, h_ne_zero_699, curve_of_j_invariant j hj0 hD0]; rfl
  obtain ⟨C, hC⟩ := WeierstrassCurve.exists_variableChange_of_j_eq E E' h_loc_15441
  have hlo_110 : φ eventually_zero_of_wronskian_eq_zero.c₄ = (C.u⁻¹ : Kˣ) ^ 4 * φ W.c₄ := by
    have := congrArg WeierstrassCurve.c₄ hC
    rw [WeierstrassCurve.variableChange_c₄] at this
    simpa [hE, hle_121, WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄] using this.symm
  have h_loc_21023 : φ eventually_zero_of_wronskian_eq_zero.c₆ = (C.u⁻¹ : Kˣ) ^ 6 * φ W.c₆ := by
    have := congrArg WeierstrassCurve.c₆ hC
    rw [WeierstrassCurve.variableChange_c₆] at this
    simpa [hE, hle_121, WeierstrassCurve.baseChange, WeierstrassCurve.map_c₆] using this.symm
  have hb2 : φ eventually_zero_of_wronskian_eq_zero.b₂ = (C.u⁻¹ : Kˣ) ^ 2 * (φ W.b₂ + 12 * C.r) := by
    have := congrArg WeierstrassCurve.b₂ hC
    rw [WeierstrassCurve.variableChange_b₂] at this
    simpa [hE, hle_121, WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂] using this.symm
  have h_loc_3754 : W.c₄ ≠ 0 := by
    intro h; apply hj0; rw [h_loc_22285, jInv_1, h]; simp
  have h_ne_zero_953 : eventually_zero_of_wronskian_eq_zero.c₆ ≠ 0 := by
    rw [h_ne_zero_699, curve_of_j_c_six j hD0]; exact div_ne_zero (neg_ne_zero.mpr hj0) hD0
  have hu0 : (C.u : K) ≠ 0 := C.u.ne_zero
  set mem_subfield_of_algebraic_sequence := eventually_zero_of_wronskian_eq_zero.c₄ * W.c₆ / (eventually_zero_of_wronskian_eq_zero.c₆ * W.c₄) with hu2
  have h_loc_22731 : φ W.c₆ ≠ 0 := by
    intro h; apply (map_ne_zero φ).mpr h_ne_zero_953; rw [h_loc_21023, h, mul_zero]
  have h_loc_20971 : φ mem_subfield_of_algebraic_sequence = (C.u : K) ^ 2 := by
    rw [hu2, map_div₀, map_mul, map_mul, hlo_110, h_loc_21023]
    have : φ W.c₄ ≠ 0 := (map_ne_zero φ).mpr h_loc_3754
    simp only [Units.val_inv_eq_inv_val]
    exact inv_power_ratio_eq_square _ _ _ hu0 this h_loc_22731
  set r := (mem_subfield_of_algebraic_sequence * eventually_zero_of_wronskian_eq_zero.b₂ - W.b₂) / 12 with hr
  have h_loc_7355 : φ r = C.r := by
    rw [hr, map_div₀, map_sub, map_mul, h_loc_20971, hb2]
    simp only [Units.val_inv_eq_inv_val]
    rw [map_ofNat]
    exact recover_translation _ _ _ hu0
  have h_ne_zero_873 : mem_subfield_of_algebraic_sequence ≠ 0 := by
    intro h; apply pow_ne_zero 2 hu0; rw [← h_loc_20971, h, map_zero]
  refine ⟨eventually_zero_of_wronskian_eq_zero, mem_subfield_of_algebraic_sequence, r, h_ne_zero_829, h_ne_zero_873, ind_103, by rw [hx] at h_loc_17330; exact h_loc_17330, ?_⟩
  have h := h_subset_27 K E C
  rw [hC] at h
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun P hP => ?_⟩
  rw [he P hP, h_loc_20971, h_loc_7355]

end WeierstrassGoodReduction
end Corollaries_1
