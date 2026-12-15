module

public import P.LaurentCurve_M05031

@[expose] public section

namespace Corollaries_1.WeierstrassCurveField

open PowerSeries WeierstrassCurve

section Reduction

variable {K : Type} [Field K]

def compatible_specialization (a : LaurentSeries K) (c : K) : Prop :=
  ∃ F : K⟦X⟧, HahnSeries.ofPowerSeries ℤ K F = a ∧ constantCoeff F = c

lemma compatible_specialization_zero : compatible_specialization (0 : LaurentSeries K) 0 :=
  ⟨0, map_zero _, map_zero _⟩

lemma compatible_specialization_nat (n : ℕ) : compatible_specialization (n : LaurentSeries K) (n : K) :=
  ⟨n, map_natCast _ n, map_natCast _ n⟩

lemma compatible_specialization.add {a b : LaurentSeries K} {c d : K} (ha : compatible_specialization a c)
    (hb : compatible_specialization b d) : compatible_specialization (a + b) (c + d) := by
  obtain ⟨F, rfl, rfl⟩ := ha
  obtain ⟨G, rfl, rfl⟩ := hb
  exact ⟨F + G, map_add _ _ _, map_add _ _ _⟩

lemma compatible_specialization.exi_106 {a : LaurentSeries K} {c : K} (ha : compatible_specialization a c) :
    compatible_specialization (-a) (-c) := by
  obtain ⟨F, rfl, rfl⟩ := ha
  exact ⟨-F, map_neg _ _, map_neg _ _⟩

lemma compatible_specialization.fg_adjoin_and_is_transcendence_basis {a b : LaurentSeries K} {c d : K} (ha : compatible_specialization a c)
    (hb : compatible_specialization b d) : compatible_specialization (a - b) (c - d) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact ha.add hb.exi_106

lemma compatible_specialization.mul {a b : LaurentSeries K} {c d : K} (ha : compatible_specialization a c)
    (hb : compatible_specialization b d) : compatible_specialization (a * b) (c * d) := by
  obtain ⟨F, rfl, rfl⟩ := ha
  obtain ⟨G, rfl, rfl⟩ := hb
  exact ⟨F * G, map_mul _ _ _, map_mul _ _ _⟩

lemma compatible_specialization.pow {a : LaurentSeries K} {c : K} (ha : compatible_specialization a c) (n : ℕ) :
    compatible_specialization (a ^ n) (c ^ n) := by
  obtain ⟨F, rfl, rfl⟩ := ha
  exact ⟨F ^ n, map_pow _ _ _, map_pow _ _ _⟩

lemma compatible_specialization.hol_100 {a b : LaurentSeries K} {c d : K} (ha : compatible_specialization a c)
    (hb : compatible_specialization b d) (hd : d ≠ 0) : compatible_specialization (a / b) (c / d) := by
  obtain ⟨F, rfl, rfl⟩ := ha
  obtain ⟨G, rfl, rfl⟩ := hb
  refine ⟨F * G⁻¹, ?_, by rw [map_mul, constantCoeff_inv, div_eq_mul_inv]⟩
  have h1 : HahnSeries.ofPowerSeries ℤ K G * HahnSeries.ofPowerSeries ℤ K G⁻¹ = 1 := by
    rw [← map_mul, PowerSeries.mul_inv_cancel G hd, map_one]
  rw [map_mul, div_eq_mul_inv, inv_eq_of_mul_eq_one_right h1]

lemma compatible_specialization.plane_interpolation_bound {a : LaurentSeries K} {c d : K} (hc : compatible_specialization a c)
    (hd : compatible_specialization a d) : c = d := by
  obtain ⟨F, rfl, rfl⟩ := hc
  obtain ⟨G, hG, rfl⟩ := hd
  rw [HahnSeries.ofPowerSeries_injective hG]

lemma compatible_specialization.local_factor_congruence {a : LaurentSeries K} {c : K} (h : compatible_specialization a c)
    (hc : c ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact hc (compatible_specialization_zero.plane_interpolation_bound h).symm

def laurent_order_condition_1 (n : ℤ) (a : LaurentSeries K) : Prop :=
  (n : WithTop ℤ) ≤ a.orderTop

lemma laurent_order_condition_1.add {n : ℤ} {a b : LaurentSeries K} (ha : laurent_order_condition_1 n a)
    (hb : laurent_order_condition_1 n b) : laurent_order_condition_1 n (a + b) :=
  (le_min ha hb).trans HahnSeries.min_orderTop_le_orderTop_add

lemma laurent_order_condition_1.exi_106 {n : ℤ} {a : LaurentSeries K} (ha : laurent_order_condition_1 n a) :
    laurent_order_condition_1 n (-a) := by
  unfold laurent_order_condition_1
  rwa [HahnSeries.orderTop_neg]

lemma laurent_order_condition_1.fg_adjoin_and_is_transcendence_basis {n : ℤ} {a b : LaurentSeries K} (ha : laurent_order_condition_1 n a)
    (hb : laurent_order_condition_1 n b) : laurent_order_condition_1 n (a - b) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.exi_106

lemma laurent_order_condition_1.mul {n m : ℤ} {a b : LaurentSeries K} (ha : laurent_order_condition_1 n a)
    (hb : laurent_order_condition_1 m b) : laurent_order_condition_1 (n + m) (a * b) := by
  unfold laurent_order_condition_1
  rw [HahnSeries.orderTop_mul, WithTop.coe_add]
  exact add_le_add ha hb

lemma laurent_order_condition_1.mono {n m : ℤ} {a : LaurentSeries K} (ha : laurent_order_condition_1 n a)
    (h : m ≤ n) : laurent_order_condition_1 m a :=
  (WithTop.coe_le_coe.2 h).trans ha

lemma laurent_order_condition_1.local_approximation_of_place_bounds {n m : ℤ} {a : LaurentSeries K}
    (ha : laurent_order_condition_1 n a) (h : m < n) : a.coeff m = 0 :=
  HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.2 h).trans_le ha)

lemma not_order_of_nonzero_lower_coeff {n m : ℤ} {a : LaurentSeries K} (h : a.coeff m ≠ 0)
    (hm : m < n) : ¬ laurent_order_condition_1 n a :=
  fun ha => h (ha.local_approximation_of_place_bounds hm)

lemma order_top_eq_of_coeff_ne_zero {n : ℤ} {a : LaurentSeries K} (ha : laurent_order_condition_1 n a)
    (h : a.coeff n ≠ 0) : a.orderTop = n :=
  le_antisymm (HahnSeries.orderTop_le_of_coeff_ne_zero h) ha

lemma exists_order_of_laurent_ne_zero {a : LaurentSeries K} (ha : a ≠ 0) :
    ∃ o : ℤ, a.orderTop = o :=
  ⟨a.order, (HahnSeries.order_eq_orderTop_of_ne_zero ha).symm⟩

lemma order_top_inv {a : LaurentSeries K} {o : ℤ} (h : a.orderTop = o) :
    a⁻¹.orderTop = ((-o : ℤ) : WithTop ℤ) := by
  have ha : a ≠ 0 := by
    rintro rfl
    simp at h
  obtain ⟨s, hs⟩ := exists_order_of_laurent_ne_zero (inv_ne_zero ha)
  have hm := HahnSeries.orderTop_mul a a⁻¹
  rw [mul_inv_cancel₀ ha, HahnSeries.orderTop_one, h, hs, ← WithTop.coe_add] at hm
  have hs' : o + s = 0 := by exact_mod_cast hm.symm
  rw [hs, WithTop.coe_inj]
  omega

lemma compatible_specialization.series_condition_at_zero {a : LaurentSeries K} {c : K} (h : compatible_specialization a c) :
    laurent_order_condition_1 0 a := by
  obtain ⟨F, rfl, -⟩ := h
  refine HahnSeries.le_orderTop_iff_forall.2 fun j hj => ?_
  simp [PowerSeries.coeff_coe, WithTop.coe_lt_coe.1 hj]

lemma specialize_constant_coeff {a : LaurentSeries K} (h : laurent_order_condition_1 0 a) :
    compatible_specialization a (a.coeff 0) := by
  have wed_100 : Valued.v a ≤ WithZero.exp (-(0 : ℤ)) :=
    (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero K).2 fun n hn => h.local_approximation_of_place_bounds hn
  rw [neg_zero, WithZero.exp_zero] at wed_100
  obtain ⟨F, hF⟩ := (LaurentSeries.val_le_one_iff_eq_coe K a).1 wed_100
  refine ⟨F, hF, ?_⟩
  rw [← hF, PowerSeries.coeff_coe]
  simp

lemma compatible_specialization.coeff {a : LaurentSeries K} {c : K} (h : compatible_specialization a c) :
    a.coeff 0 = c :=
  (specialize_constant_coeff h.series_condition_at_zero).plane_interpolation_bound h

lemma compatible_specialization_zero_of_positive_order {a : LaurentSeries K}
    (h : laurent_order_condition_1 1 a) : compatible_specialization a 0 := by
  have h0 := specialize_constant_coeff (h.mono zero_le_one)
  rwa [h.local_approximation_of_place_bounds zero_lt_one] at h0

lemma compatible_specialization.order_one_of_zero_specialization {a : LaurentSeries K} (h : compatible_specialization a 0) :
    laurent_order_condition_1 1 a := by
  refine HahnSeries.le_orderTop_iff_forall.2 fun j hj => ?_
  have hj' : j < 1 := WithTop.coe_lt_coe.1 hj
  rcases lt_or_eq_of_le (show j ≤ 0 by omega) with hj0 | rfl
  · exact h.series_condition_at_zero.local_approximation_of_place_bounds hj0
  · exact h.coeff

lemma quotient_square_not_integral {n d s : LaurentSeries K} {c e : K}
    (weighted_product_pos_and_bound : compatible_specialization n c) (hc : c ≠ 0) (pow_100 : compatible_specialization d 0) (hd : d ≠ 0)
    (derivation_residue_set : compatible_specialization s e) : ¬ laurent_order_condition_1 0 ((n / d) ^ 2 - s) := by
  obtain ⟨o, ho⟩ := exists_order_of_laurent_ne_zero hd
  have h_le_1058 : 1 ≤ o := by
    have := pow_100.order_one_of_zero_specialization
    unfold laurent_order_condition_1 at this
    rw [ho] at this
    exact_mod_cast this
  have hn : n.orderTop = ((0 : ℤ) : WithTop ℤ) :=
    order_top_eq_of_coeff_ne_zero weighted_product_pos_and_bound.series_condition_at_zero (by rw [weighted_product_pos_and_bound.coeff]; exact hc)
  have hq : ((n / d) ^ 2).orderTop = ((-(2 * o) : ℤ) : WithTop ℤ) := by
    rw [sq, div_eq_mul_inv, HahnSeries.orderTop_mul, HahnSeries.orderTop_mul, hn,
      order_top_inv ho, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_inj]
    ring
  have hcoeff : ((n / d) ^ 2 - s).coeff (-(2 * o)) ≠ 0 := by
    rw [HahnSeries.coeff_sub, derivation_residue_set.series_condition_at_zero.local_approximation_of_place_bounds (by omega), sub_zero]
    exact HahnSeries.coeff_orderTop_ne hq
  exact not_order_of_nonzero_lower_coeff hcoeff (by omega)

end Reduction

section h_arg_12208

lemma short_weierstrass_neg_y_1 {R : Type} [CommRing R] {V : WeierstrassCurve R}
    (h : V.a₁ = 0 ∧ V.a₂ = 0 ∧ V.a₃ = 0) (x y : R) : V.toAffine.negY x y = -y := by
  obtain ⟨h1, -, h3⟩ := h
  simp only [Affine.negY, h1, h3]
  ring

lemma short_curve_add_x {R : Type} [CommRing R] {V : WeierstrassCurve R}
    (h : V.a₁ = 0 ∧ V.a₂ = 0 ∧ V.a₃ = 0) (x₁ x₂ ℓ : R) :
    V.toAffine.addX x₁ x₂ ℓ = ℓ ^ 2 - x₁ - x₂ := by
  obtain ⟨h1, h2, -⟩ := h
  simp only [Affine.addX, h1, h2]
  ring

lemma short_curve_add_y {R : Type} [CommRing R] {V : WeierstrassCurve R}
    (h : V.a₁ = 0 ∧ V.a₂ = 0 ∧ V.a₃ = 0) (x₁ x₂ y₁ ℓ : R) :
    V.toAffine.addY x₁ x₂ y₁ ℓ = -(ℓ * (ℓ ^ 2 - x₁ - x₂ - x₁) + y₁) := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX, h1, h2, h3]
  ring

lemma short_curve_tangent_slope {F : Type} [Field F] [DecidableEq F] {V : WeierstrassCurve F}
    (h : V.a₁ = 0 ∧ V.a₂ = 0 ∧ V.a₃ = 0) {x₁ x₂ y₁ y₂ : F} (hx : x₁ = x₂) (hy : y₁ ≠ -y₂) :
    V.toAffine.slope x₁ x₂ y₁ y₂ = (3 * x₁ ^ 2 + V.a₄) / (2 * y₁) := by
  have hy' : y₁ ≠ V.toAffine.negY x₂ y₂ := by rwa [short_weierstrass_neg_y_1 h]
  obtain ⟨h1, h2, h3⟩ := h
  rw [Affine.slope_of_Y_ne hx hy']
  simp only [Affine.negY, h1, h2, h3]
  congr 1 <;> ring

end h_arg_12208

end Corollaries_1.WeierstrassCurveField
