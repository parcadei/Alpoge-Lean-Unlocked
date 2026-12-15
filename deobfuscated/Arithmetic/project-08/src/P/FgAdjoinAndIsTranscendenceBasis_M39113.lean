module
public import P.IntegralWeierstrassModelCondition_M89225

@[expose] public section

namespace w_arith.Variants_1.is_surjective_mod_prime

open Corollaries_1 IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical

namespace integral_weierstrass_model_condition

section ideal_growth_bound

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

theorem finite_place_order_one_1 : finite_place_order w (1 : L) = 0 := by
  simp [finite_place_order]

theorem one_point_order_mul {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    finite_place_order w (x * y) = finite_place_order w x + finite_place_order w y := by
  unfold finite_place_order
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

theorem finite_place_order_pow_3 {x : L} (hx : x ≠ 0) (n : ℕ) : finite_place_order w (x ^ n) = n * finite_place_order w x := by
  induction n with
  | zero => simp [finite_place_order_one_1]
  | succ n ih =>
    rw [pow_succ, one_point_order_mul w (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

theorem finite_place_order_inv_1 {x : L} (hx : x ≠ 0) : finite_place_order w x⁻¹ = -finite_place_order w x := by
  have h := one_point_order_mul w hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, finite_place_order_one_1] at h
  omega

theorem finite_place_order_neg (x : L) : finite_place_order w (-x) = finite_place_order w x := by
  unfold finite_place_order
  rw [Valuation.map_neg]

theorem finite_place_order_prod {ι : Type} (s : Finset ι) (f : ι → L) (hf : ∀ i ∈ s, f i ≠ 0) :
    finite_place_order w (∏ i ∈ s, f i) = ∑ i ∈ s, finite_place_order w (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [finite_place_order_one_1]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      one_point_order_mul w (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem finite_place_order_nat_cast_nonneg (n : ℕ) : 0 ≤ finite_place_order w (n : L) := by
  have h := w.valuation_le_one (K := L) (n : 𝓞 L)
  push_cast at h
  unfold finite_place_order
  by_cases hn : (n : L) = 0
  · simp [hn]
  · have := (WithZero.log_le_log ((Valuation.ne_zero_iff _).2 hn) one_ne_zero).2 h
    rw [WithZero.log_one] at this
    omega

theorem min_order_le_order_add_3 {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    min (finite_place_order w x) (finite_place_order w y) ≤ finite_place_order w (x + y) := by
  have wed_100 := Valuation.map_add (w.valuation L) x y
  have h0 : ∀ z : L, z ≠ 0 → w.valuation L z ≠ 0 := fun z hz => (Valuation.ne_zero_iff _).2 hz
  unfold finite_place_order
  rcases le_total (w.valuation L x) (w.valuation L y) with h | h
  · rw [max_eq_right h] at wed_100
    have := (WithZero.log_le_log (h0 _ hxy) (h0 _ hy)).2 wed_100
    exact le_trans (min_le_right _ _) (by omega)
  · rw [max_eq_left h] at wed_100
    have := (WithZero.log_le_log (h0 _ hxy) (h0 _ hx)).2 wed_100
    exact le_trans (min_le_left _ _) (by omega)

theorem order_add_of_order_lt {x y : L} (hx : x ≠ 0) (hy : y = 0 ∨ finite_place_order w x < finite_place_order w y) :
    x + y ≠ 0 ∧ finite_place_order w (x + y) = finite_place_order w x := by
  by_cases hy0 : y = 0
  · subst hy0
    simpa using hx
  have hlt := hy.resolve_left hy0
  have h0 : ∀ z : L, z ≠ 0 → w.valuation L z ≠ 0 := fun z hz => (Valuation.ne_zero_iff _).2 hz
  unfold finite_place_order at hlt
  have wed_100 : w.valuation L y < w.valuation L x :=
    (WithZero.log_lt_log (h0 _ hy0) (h0 _ hx)).1 (by omega)
  have heq := Valuation.map_add_eq_of_lt_left (w.valuation L) wed_100
  refine ⟨fun h => h0 _ hx ?_, ?_⟩
  · rw [← heq, h, map_zero]
  · unfold finite_place_order
    rw [heq]

def elliptic_multiple_condition (m : ℤ) (x : L) : Prop := x = 0 ∨ m < 3 * finite_place_order w x

variable {w}

theorem elliptic_multiple_condition.mono {m n : ℤ} {x : L} (h : elliptic_multiple_condition w m x) (hnm : n ≤ m) : elliptic_multiple_condition w n x :=
  h.imp_right fun h => by omega

theorem elliptic_multiple_condition.add {m : ℤ} {x y : L} (hx : elliptic_multiple_condition w m x) (hy : elliptic_multiple_condition w m y) :
    elliptic_multiple_condition w m (x + y) := by
  by_cases hxy : x + y = 0
  · exact Or.inl hxy
  by_cases hx0 : x = 0
  · subst hx0
    simpa using hy
  by_cases hy0 : y = 0
  · subst hy0
    simpa using hx
  have h1 := hx.resolve_left hx0
  have h2 := hy.resolve_left hy0
  have h := min_order_le_order_add_3 w hx0 hy0 hxy
  right
  rcases min_choice (finite_place_order w x) (finite_place_order w y) with hm | hm <;> rw [hm] at h <;> omega

theorem elliptic_multiple_condition.exi_106 {m : ℤ} {x : L} (hx : elliptic_multiple_condition w m x) : elliptic_multiple_condition w m (-x) := by
  unfold elliptic_multiple_condition at hx ⊢
  rwa [neg_eq_zero, finite_place_order_neg]

theorem elliptic_multiple_condition.fg_adjoin_and_is_transcendence_basis {m : ℤ} {x y : L} (hx : elliptic_multiple_condition w m x) (hy : elliptic_multiple_condition w m y) :
    elliptic_multiple_condition w m (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.exi_106

theorem elliptic_multiple_condition.mul {m n : ℤ} {x y : L} (hx : elliptic_multiple_condition w m x) (hy : elliptic_multiple_condition w n y) :
    elliptic_multiple_condition w (m + n) (x * y) := by
  by_cases hx0 : x = 0
  · simp [elliptic_multiple_condition, hx0]
  by_cases hy0 : y = 0
  · simp [elliptic_multiple_condition, hy0]
  have h1 := hx.resolve_left hx0
  have h2 := hy.resolve_left hy0
  right
  rw [one_point_order_mul w hx0 hy0]
  omega

theorem elliptic_multiple_condition.place_condition_mul_unit {m : ℤ} {c x : L} (hc : c ≠ 0 ∧ finite_place_order w c = 0)
    (hx : elliptic_multiple_condition w m x) : elliptic_multiple_condition w m (c * x) := by
  by_cases hx0 : x = 0
  · simp [elliptic_multiple_condition, hx0]
  right
  rw [one_point_order_mul w hc.1 hx0, hc.2]
  have := hx.resolve_left hx0
  omega

theorem order_two_three_product_eq_zero (h2 : finite_place_order w (2 : L) = 0) (h3 : finite_place_order w (3 : L) = 0) {c : L} (i j : ℕ)
    (hc : c = 2 ^ i * 3 ^ j) : c ≠ 0 ∧ finite_place_order w c = 0 := by
  subst hc
  refine ⟨mul_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ three_ne_zero), ?_⟩
  rw [one_point_order_mul w (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ three_ne_zero),
    finite_place_order_pow_3 w two_ne_zero, finite_place_order_pow_3 w three_ne_zero, h2, h3]
  simp

theorem order_zero_inv {c : L} (hc : c ≠ 0 ∧ finite_place_order w c = 0) : c⁻¹ ≠ 0 ∧ finite_place_order w c⁻¹ = 0 :=
  ⟨inv_ne_zero hc.1, by rw [finite_place_order_inv_1 w hc.1, hc.2, neg_zero]⟩

end ideal_growth_bound

section Curves_1

theorem two_cubic_shifted_form {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K) (x : K) :
    twoCubic_1 W x = 4 * (x + W.b₂ / 12) ^ 3 - W.c₄ / 12 * (x + W.b₂ / 12) - W.c₆ / 216 := by
  rw [twoCubic_1, WeierstrassCurve.c₄, WeierstrassCurve.c₆]
  ring

theorem eq_or_eq_neg_of_x_eq_2 {K : Type} [Field K] {W : WeierstrassCurve K} {P Q : W.toAffine.Point}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) : P = Q ∨ P = -Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · exact absurd rfl hP
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · exact absurd rfl hQ
  apply Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at h ⊢
  rw [h]

theorem x_add_sub_identity {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K)
    {P Q : W.toAffine.Point}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hx : P.xRep 0 ≠ Q.xRep 0) :
    2 * (P.xRep 0 - Q.xRep 0) ^ 2 *
        ((P + Q).xRep 0 + (P - Q).xRep 0 + 2 * P.xRep 0 + 2 * Q.xRep 0 + W.b₂ / 2) =
      twoCubic_1 W (P.xRep 0) + twoCubic_1 W (Q.xRep 0) := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · exact absurd rfl hP
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · exact absurd rfl hQ
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at hx ⊢
  rw [sub_eq_add_neg (Affine.Point.some x₁ y₁ h₁), Affine.Point.neg_some,
    Affine.Point.add_of_X_ne hx, Affine.Point.add_of_X_ne hx]
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero, Affine.addX, Affine.slope_of_X_ne hx,
    Affine.negY, twoCubic_1, b₂, b₄, b₆]
  have e₁ := (Affine.equation_iff _ _).1 h₁.1
  have e₂ := (Affine.equation_iff _ _).1 h₂.1
  have hD : x₁ - x₂ ≠ 0 := sub_ne_zero.2 hx
  have hl : (y₁ - y₂) / (x₁ - x₂) * (x₁ - x₂) = y₁ - y₂ := div_mul_cancel₀ _ hD
  have hl' : (y₁ - (-y₂ - W.a₁ * x₂ - W.a₃)) / (x₁ - x₂) * (x₁ - x₂) =
      y₁ - (-y₂ - W.a₁ * x₂ - W.a₃) := div_mul_cancel₀ _ hD
  linear_combination 4 * e₁ + 4 * e₂ +
    (2 * ((y₁ - y₂) / (x₁ - x₂) * (x₁ - x₂) + (y₁ - y₂)) + 2 * W.a₁ * (x₁ - x₂)) * hl +
    (2 * ((y₁ - (-y₂ - W.a₁ * x₂ - W.a₃)) / (x₁ - x₂) * (x₁ - x₂) +
      (y₁ - (-y₂ - W.a₁ * x₂ - W.a₃))) + 2 * W.a₁ * (x₁ - x₂)) * hl'

variable {L : Type} [Field L] [NumberField L]

theorem exists_base_x_of_galois_fixed {W : WeierstrassCurve L} {T : weierstrass_representation_space W}
    (hT : ∀ σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L, galois_action_on_points W σ T = T) :
    ∃ x : L, T.xRep 0 = algebraMap L (AlgebraicClosure L) x := by
  rcases T with _ | ⟨X, Y, h⟩
  · exact ⟨1, by rw [map_one]; rfl⟩
  have hfix : ∀ σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L, σ X = X := by
    intro σ
    have h' := hT σ
    simp only [galois_action_on_points, Affine.Point.map_some, Affine.Point.some.injEq,
      AlgEquiv.coe_toAlgHom] at h'
    exact h'.1
  obtain ⟨x, hx⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed X).2 hfix
  exact ⟨x, by simp [hx]⟩

theorem two_cubic_base_change (W : WeierstrassCurve L) (x : L) :
    twoCubic_1 (W.baseChange (AlgebraicClosure L)) (algebraMap L _ x) =
      algebraMap L _ (twoCubic_1 W x) := by
  simp [twoCubic_1, WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄,
    WeierstrassCurve.map_b₆, map_ofNat]

end Curves_1

section Cubic

variable {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)}

theorem orders_zero_of_six_mul_unit {p : ℕ} (hp0 : (p : L) ≠ 0) (hw : w.valuation L (6 * p : L) = 1) :
    finite_place_order w (2 : L) = 0 ∧ finite_place_order w (3 : L) = 0 ∧ finite_place_order w (p : L) = 0 := by
  have h_loc_6545 : finite_place_order w (6 * p : L) = 0 := by
    unfold finite_place_order
    rw [hw]
    simp
  have power_growth_estimate_of_le_pow := finite_place_order_nat_cast_nonneg (L := L) w 2
  have polynomial_bound_by_sixth_power := finite_place_order_nat_cast_nonneg (L := L) w 3
  have valuation_eq_uniformizer_pow_2 := finite_place_order_nat_cast_nonneg (L := L) w p
  simp only [Nat.cast_ofNat] at power_growth_estimate_of_le_pow polynomial_bound_by_sixth_power
  rw [show (6 * p : L) = 2 * 3 * p by ring,
    one_point_order_mul w (mul_ne_zero two_ne_zero three_ne_zero) hp0, one_point_order_mul w two_ne_zero three_ne_zero]
    at h_loc_6545
  omega

theorem elliptic_multiple_triple (h2 : finite_place_order w (2 : L) = 0) (h3 : finite_place_order w (3 : L) = 0) {c₄ ξ : L} {b : ℤ}
    (h4 : elliptic_multiple_condition w (2 * b) c₄) (hξ : elliptic_multiple_condition w b ξ) :
    elliptic_multiple_condition w (3 * b) (4 * ξ ^ 3 - c₄ / 12 * ξ) := by
  have u4 := order_two_three_product_eq_zero h2 h3 (c := 4) 2 0 (by norm_num)
  have h_loc_20994 := order_zero_inv (order_two_three_product_eq_zero h2 h3 (c := 12) 2 1 (by norm_num))
  rw [show 4 * ξ ^ 3 - c₄ / 12 * ξ = 4 * (ξ * ξ * ξ) - 12⁻¹ * (c₄ * ξ) by ring]
  exact (elliptic_multiple_condition.place_condition_mul_unit u4 (((hξ.mul hξ).mul hξ).mono (by omega))).fg_adjoin_and_is_transcendence_basis
    (elliptic_multiple_condition.place_condition_mul_unit h_loc_20994 ((h4.mul hξ).mono (by omega)))

theorem cubic_ne_zero_of_order_not_divisible (h2 : finite_place_order w (2 : L) = 0) (h3 : finite_place_order w (3 : L) = 0) {c₄ c₆ ξ : L} {b : ℤ}
    (hb : ¬ (3 : ℤ) ∣ b) (abv_100 : c₆ ≠ 0) (h_loc_13604 : finite_place_order w c₆ = b) (h4 : elliptic_multiple_condition w (2 * b) c₄) :
    4 * ξ ^ 3 - c₄ / 12 * ξ - c₆ / 216 ≠ 0 ∧ finite_place_order w (4 * ξ ^ 3 - c₄ / 12 * ξ - c₆ / 216) ≤ b ∧
      (finite_place_order w (4 * ξ ^ 3 - c₄ / 12 * ξ - c₆ / 216) = b → elliptic_multiple_condition w b ξ) := by
  have h_loc_5959 := order_zero_inv (order_two_three_product_eq_zero h2 h3 (c := 216) 3 3 (by norm_num))
  have hc : -216⁻¹ * c₆ ≠ 0 ∧ finite_place_order w (-216⁻¹ * c₆) = b :=
    ⟨mul_ne_zero (neg_ne_zero.2 h_loc_5959.1) abv_100, by
      rw [one_point_order_mul w (neg_ne_zero.2 h_loc_5959.1) abv_100, finite_place_order_neg, h_loc_5959.2, h_loc_13604, zero_add]⟩
  by_cases hξ : elliptic_multiple_condition w b ξ
  · have ht := elliptic_multiple_triple h2 h3 h4 hξ
    rw [show 4 * ξ ^ 3 - c₄ / 12 * ξ - c₆ / 216 = -216⁻¹ * c₆ + (4 * ξ ^ 3 - c₄ / 12 * ξ) by ring]
    obtain ⟨eva_108, heq⟩ := order_add_of_order_lt w hc.1 (ht.imp_right fun h => by rw [hc.2]; omega)
    exact ⟨eva_108, by rw [heq, hc.2], fun _ => hξ⟩
  · have h_ne_zero_246 : ξ ≠ 0 := fun h => hξ (Or.inl h)
    have ht : ¬ b < 3 * finite_place_order w ξ := fun h => hξ (Or.inr h)
    have ht' : 3 * finite_place_order w ξ < b := by
      rcases lt_or_eq_of_le (not_lt.1 ht) with h | h
      · exact h
      · exact absurd ⟨finite_place_order w ξ, h.symm⟩ hb
    have h_loc_11991 : elliptic_multiple_condition w (3 * finite_place_order w ξ - 1) ξ := Or.inr (by omega)
    have u4 := order_two_three_product_eq_zero h2 h3 (c := 4) 2 0 (by norm_num)
    have h_loc_20994 := order_zero_inv (order_two_three_product_eq_zero h2 h3 (c := 12) 2 1 (by norm_num))
    have hx : 4 * ξ ^ 3 ≠ 0 ∧ finite_place_order w (4 * ξ ^ 3) = 3 * finite_place_order w ξ :=
      ⟨mul_ne_zero u4.1 (pow_ne_zero _ h_ne_zero_246), by
        rw [one_point_order_mul w u4.1 (pow_ne_zero _ h_ne_zero_246), u4.2, finite_place_order_pow_3 w h_ne_zero_246]
        push_cast
        ring⟩
    have hc' : elliptic_multiple_condition w (9 * finite_place_order w ξ) (-216⁻¹ * c₆) := Or.inr (by rw [hc.2]; omega)
    have hr : elliptic_multiple_condition w (9 * finite_place_order w ξ) (12⁻¹ * -(c₄ * ξ) + -216⁻¹ * c₆) :=
      ((elliptic_multiple_condition.place_condition_mul_unit h_loc_20994 (h4.mul h_loc_11991).exi_106).mono (by omega)).add hc'
    rw [show 4 * ξ ^ 3 - c₄ / 12 * ξ - c₆ / 216 = 4 * ξ ^ 3 + (12⁻¹ * -(c₄ * ξ) + -216⁻¹ * c₆) by
      ring]
    obtain ⟨eva_108, heq⟩ := order_add_of_order_lt w hx.1 (hr.imp_right fun h => by rw [hx.2]; omega)
    exact ⟨eva_108, by rw [heq, hx.2]; omega, fun h => by rw [heq, hx.2] at h; omega⟩

theorem discriminant_order_eq_twice_c_six_order (h2 : finite_place_order w (2 : L) = 0) (h3 : finite_place_order w (3 : L) = 0) {W : WeierstrassCurve L}
    (hΔ : W.Δ ≠ 0) (hj : 0 ≤ finite_place_order w (jInv_1 W)) (h_loc_16653 : ¬ (3 : ℤ) ∣ finite_place_order w W.Δ) :
    W.c₆ ≠ 0 ∧ finite_place_order w W.Δ = 2 * finite_place_order w W.c₆ ∧ elliptic_multiple_condition w (2 * finite_place_order w W.c₆) W.c₄ := by
  have hlo_110 : W.c₄ = 0 ∨ (W.c₄ ≠ 0 ∧ finite_place_order w W.Δ < 3 * finite_place_order w W.c₄) := by
    by_cases h : W.c₄ = 0
    · exact Or.inl h
    right
    refine ⟨h, ?_⟩
    have hj' := hj
    unfold jInv_1 at hj'
    rw [div_eq_mul_inv, one_point_order_mul w (pow_ne_zero _ h) (inv_ne_zero hΔ), finite_place_order_pow_3 w h,
      finite_place_order_inv_1 w hΔ] at hj'
    push_cast at hj'
    rcases lt_or_eq_of_le (show finite_place_order w W.Δ ≤ 3 * finite_place_order w W.c₄ by omega) with h' | h'
    · exact h'
    · exact absurd ⟨_, h'⟩ h_loc_16653
  have h_loc_8991 := order_two_three_product_eq_zero h2 h3 (c := 1728) 6 3 (by norm_num)
  have hx : -1728 * W.Δ ≠ 0 ∧ finite_place_order w (-1728 * W.Δ) = finite_place_order w W.Δ :=
    ⟨mul_ne_zero (neg_ne_zero.2 h_loc_8991.1) hΔ, by
      rw [one_point_order_mul w (neg_ne_zero.2 h_loc_8991.1) hΔ, finite_place_order_neg, h_loc_8991.2, zero_add]⟩
  have hrel : W.c₆ ^ 2 = -1728 * W.Δ + W.c₄ ^ 3 := by linear_combination W.c_relation
  have hy : W.c₄ ^ 3 = 0 ∨ finite_place_order w (-1728 * W.Δ) < finite_place_order w (W.c₄ ^ 3) := by
    rcases hlo_110 with h | ⟨h0, h⟩
    · left
      rw [h]
      ring
    · right
      rw [hx.2, finite_place_order_pow_3 w h0]
      push_cast
      exact h
  obtain ⟨eva_108, heq⟩ := order_add_of_order_lt w hx.1 hy
  rw [← hrel] at eva_108 heq
  have abv_100 : W.c₆ ≠ 0 := fun h => eva_108 (by rw [h]; ring)
  rw [finite_place_order_pow_3 w abv_100, hx.2] at heq
  push_cast at heq
  refine ⟨abv_100, by omega, ?_⟩
  rcases hlo_110 with h | ⟨_, h⟩
  · exact Or.inl h
  · exact Or.inr (by omega)

theorem order_normalized_product_sq {s : Finset ℕ} (f : ℕ → L) (hf : ∀ k ∈ s, f k ≠ 0) {Δ : L} (hΔ : Δ ≠ 0) {b : ℤ}
    (hd : finite_place_order w Δ = 2 * b) :
    (∏ k ∈ s, f k) ^ 2 / Δ ^ s.card ≠ 0 ∧
      finite_place_order w ((∏ k ∈ s, f k) ^ 2 / Δ ^ s.card) = ∑ k ∈ s, 2 * (finite_place_order w (f k) - b) := by
  have hP : ∏ k ∈ s, f k ≠ 0 := Finset.prod_ne_zero_iff.2 hf
  refine ⟨div_ne_zero (pow_ne_zero _ hP) (pow_ne_zero _ hΔ), ?_⟩
  rw [div_eq_mul_inv, one_point_order_mul w (pow_ne_zero _ hP) (inv_ne_zero (pow_ne_zero _ hΔ)),
    finite_place_order_inv_1 w (pow_ne_zero _ hΔ), finite_place_order_pow_3 w hP, finite_place_order_pow_3 w hΔ, finite_place_order_prod w s f hf, hd]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  push_cast
  ring

end Cubic

end integral_weierstrass_model_condition

open integral_weierstrass_model_condition in
theorem integral_weierstrass_model_1 : integral_weierstrass_model_condition := by
  intro hT _ L _ _ W p hΔ hp five_le_prime_1 hfix w hw hj
  by_contra h_loc_16653
  have : Fact p.Prime := ⟨hp⟩
  have hp0 : (p : L) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  obtain ⟨h2, h3, hlo_148⟩ := orders_zero_of_six_mul_unit hp0 hw
  obtain ⟨abv_100, hd, h4⟩ := discriminant_order_eq_twice_c_six_order h2 h3 hΔ hj h_loc_16653
  set b := finite_place_order w W.c₆ with h_loc_13604
  have hb : ¬ (3 : ℤ) ∣ b := by omega
  have h_loc_2947 : ∀ x : L, twoCubic_1 W x ≠ 0 ∧ finite_place_order w (twoCubic_1 W x) ≤ b ∧
      (finite_place_order w (twoCubic_1 W x) = b → elliptic_multiple_condition w b (x + W.b₂ / 12)) := fun x => by
    rw [two_cubic_shifted_form]
    exact cubic_ne_zero_of_order_not_divisible h2 h3 hb abv_100 h_loc_13604.symm h4
  obtain ⟨e, he, height_bound_prod⟩ := hT L W p hΔ (by omega)
  have hte : ∀ v, p • e v = 0 := fun v => by
    rw [← map_nsmul]
    convert e.map_zero
    ext i
    simp
  have h_loc_20120 : ∀ {T : weierstrass_representation_space W}, p • T = 0 → ∀ k : ℕ, p • (k • T) = 0 := fun hT k => by
    rw [smul_comm, hT, smul_zero]
  have hdesc : ∀ T : weierstrass_representation_space W, p • T = 0 →
      ∃ x : L, T.xRep 0 = algebraMap L (AlgebraicClosure L) x :=
    fun T hT => exists_base_x_of_galois_fixed fun σ => hfix T σ hT
  choose! shifted_weierstrass_value hxL using hdesc
  obtain ⟨r, hr⟩ : ∃ r : weierstrass_representation_space W → L, ∀ T, r T =
      (∏ k ∈ Finset.Ico 1 p, twoCubic_1 W (shifted_weierstrass_value (k • T))) ^ 2 / W.Δ ^ (Finset.Ico 1 p).card :=
    ⟨_, fun _ => rfl⟩
  have h_loc_12721 : ∀ T : weierstrass_representation_space W, p • T = 0 →
      torsion_point_invariant (W.baseChange (AlgebraicClosure L)) p T = algebraMap L _ (r T) := by
    intro T hT
    have h_loc_21985 : (W.baseChange (AlgebraicClosure L)).Δ = algebraMap L _ W.Δ := by
      rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    have h_mem_1845 :
        ∏ k ∈ Finset.Ico 1 p, twoCubic_1 (W.baseChange (AlgebraicClosure L)) ((k • T).xRep 0) =
        algebraMap L _ (∏ k ∈ Finset.Ico 1 p, twoCubic_1 W (shifted_weierstrass_value (k • T))) := by
      rw [map_prod]
      exact Finset.prod_congr rfl fun k _ => by rw [hxL _ (h_loc_20120 hT k), two_cubic_base_change]
    rw [torsion_point_invariant, h_mem_1845, h_loc_21985, hr, Nat.card_Ico, map_div₀, map_pow, map_pow]
  have log_height_rat_cast_le_1 : ∀ T : weierstrass_representation_space W, r T ≠ 0 ∧
      finite_place_order w (r T) = ∑ k ∈ Finset.Ico 1 p, 2 * (finite_place_order w (twoCubic_1 W (shifted_weierstrass_value (k • T))) - b) := by
    intro T
    rw [hr]
    exact order_normalized_product_sq (fun k => twoCubic_1 W (shifted_weierstrass_value (k • T))) (fun k _ => (h_loc_2947 _).1) hΔ hd
  have hL :
      (p : L) ^ (12 * (p - 1)) * ∏ v ∈ Finset.univ.erase (0 : Fin 2 → ZMod p), r (e v) = 1 := by
    apply (algebraMap L (AlgebraicClosure L)).injective
    rw [map_one, ← height_bound_prod, map_mul, map_pow, map_natCast, map_prod]
    congr 1
    exact Finset.prod_congr rfl fun v _ => (h_loc_12721 _ (hte v)).symm
  have hsum := congrArg (finite_place_order w) hL
  rw [one_point_order_mul w (pow_ne_zero _ hp0) (Finset.prod_ne_zero_iff.2 fun v _ => (log_height_rat_cast_le_1 _).1),
    finite_place_order_pow_3 w hp0, hlo_148, finite_place_order_prod w _ _ (fun v _ => (log_height_rat_cast_le_1 _).1), finite_place_order_one_1,
    Finset.sum_congr rfl fun v _ => (log_height_rat_cast_le_1 (e v)).2] at hsum
  simp only [mul_zero, zero_add] at hsum
  have hnp : ∀ T : weierstrass_representation_space W, ∀ k ∈ Finset.Ico 1 p,
      2 * (finite_place_order w (twoCubic_1 W (shifted_weierstrass_value (k • T))) - b) ≤ 0 := fun T k _ => by
    have := (h_loc_2947 (shifted_weierstrass_value (k • T))).2.1
    omega
  have house_zero_2 := (Finset.sum_eq_zero_iff_of_nonpos fun v _ => Finset.sum_nonpos (hnp (e v))).1 hsum
  have h_loc_15676 : ∀ T : weierstrass_representation_space W, p • T = 0 → T ≠ 0 → elliptic_multiple_condition w b (shifted_weierstrass_value T + W.b₂ / 12) := by
    intro T hT adj_101
    obtain ⟨v, rfl⟩ := he.2 T hT
    have wed_100 : v ∈ Finset.univ.erase 0 :=
      Finset.mem_erase.2 ⟨fun h => adj_101 (by rw [h, map_zero]), Finset.mem_univ _⟩
    have h1 := (Finset.sum_eq_zero_iff_of_nonpos (hnp (e v))).1 (house_zero_2 v wed_100) 1
      (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
    rw [one_smul] at h1
    exact (h_loc_2947 _).2.2 (by omega)
  have hv₀ : (fun _ => 1 : Fin 2 → ZMod p) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  obtain ⟨P, hPe⟩ : ∃ P, P = e (fun _ => 1) := ⟨_, rfl⟩
  have hP0 : P ≠ 0 := fun h => hv₀ (he.1 (hPe ▸ h.trans e.map_zero.symm))
  have h_loc_11712 : p • P = 0 := hPe ▸ hte _
  have h_loc_11950 : addOrderOf P = p := addOrderOf_eq_prime h_loc_11712 hP0
  have hk : ∀ k : ℕ, k • P = 0 → p ∣ k := fun k hk => h_loc_11950 ▸ addOrderOf_dvd_of_nsmul_eq_zero hk
  have h_le_2847 : 2 • P ≠ 0 := fun h => by
    have := Nat.le_of_dvd (by norm_num) (hk 2 h)
    omega
  have h_loc_11575 : 3 • P ≠ 0 := fun h => by
    have := Nat.le_of_dvd (by norm_num) (hk 3 h)
    omega
  have hX : P.xRep 0 ≠ (2 • P).xRep 0 := by
    intro h
    rcases eq_or_eq_neg_of_x_eq_2 hP0 h_le_2847 h with h' | h'
    · exact hP0 (left_eq_add.1 (h'.trans (two_nsmul P)))
    · apply h_loc_11575
      rw [show 3 • P = P + 2 • P by abel]
      nth_rewrite 1 [h']
      exact neg_add_cancel _
  have local_valuation_transfer_of_variable_family := x_add_sub_identity (W.baseChange (AlgebraicClosure L)) hP0 h_le_2847 hX
  have hb₂ : (W.baseChange (AlgebraicClosure L)).b₂ = algebraMap L _ W.b₂ := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂]
  rw [show P + 2 • P = 3 • P by abel, show P - 2 • P = -P by abel, Affine.Point.xRep_neg,
    hxL P h_loc_11712, hxL _ (h_loc_20120 h_loc_11712 2), hxL _ (h_loc_20120 h_loc_11712 3), two_cubic_base_change, two_cubic_base_change,
    hb₂] at local_valuation_transfer_of_variable_family
  have h_loc_23167 : 2 * (shifted_weierstrass_value P - shifted_weierstrass_value (2 • P)) ^ 2 *
      (shifted_weierstrass_value (3 • P) + shifted_weierstrass_value P + 2 * shifted_weierstrass_value P + 2 * shifted_weierstrass_value (2 • P) + W.b₂ / 2) =
        twoCubic_1 W (shifted_weierstrass_value P) + twoCubic_1 W (shifted_weierstrass_value (2 • P)) := by
    apply (algebraMap L (AlgebraicClosure L)).injective
    simpa [map_ofNat] using local_valuation_transfer_of_variable_family
  have evr_100 := h_loc_15676 P h_loc_11712 hP0
  have blm_100 := h_loc_15676 _ (h_loc_20120 h_loc_11712 2) h_le_2847
  have def_100 := h_loc_15676 _ (h_loc_20120 h_loc_11712 3) h_loc_11575
  have mem_subfield_of_algebraic_sequence := order_two_three_product_eq_zero h2 h3 (c := 2) 1 0 (by norm_num)
  have triple_sub_one_mul_eq_zero := order_two_three_product_eq_zero h2 h3 (c := 3) 0 1 (by norm_num)
  have h_loc_15691 := order_zero_inv (order_two_three_product_eq_zero h2 h3 (c := 108) 2 3 (by norm_num))
  have hleft := elliptic_multiple_condition.place_condition_mul_unit mem_subfield_of_algebraic_sequence ((((evr_100.fg_adjoin_and_is_transcendence_basis blm_100).mul (evr_100.fg_adjoin_and_is_transcendence_basis blm_100)).mul
    ((def_100.add (elliptic_multiple_condition.place_condition_mul_unit triple_sub_one_mul_eq_zero evr_100)).add (elliptic_multiple_condition.place_condition_mul_unit mem_subfield_of_algebraic_sequence blm_100))).mono
      (show 3 * b ≤ b + b + b by omega))
  have hc : -108⁻¹ * W.c₆ ≠ 0 ∧ finite_place_order w (-108⁻¹ * W.c₆) = b :=
    ⟨mul_ne_zero (neg_ne_zero.2 h_loc_15691.1) abv_100, by
      rw [one_point_order_mul w (neg_ne_zero.2 h_loc_15691.1) abv_100, finite_place_order_neg, h_loc_15691.2, zero_add]⟩
  have h_loc_6025 := (elliptic_multiple_triple h2 h3 h4 evr_100).add (elliptic_multiple_triple h2 h3 h4 blm_100)
  obtain ⟨eva_108, heq⟩ := order_add_of_order_lt w hc.1 (h_loc_6025.imp_right fun h => by rw [hc.2]; omega)
  rw [show 2 * ((shifted_weierstrass_value P + W.b₂ / 12 - (shifted_weierstrass_value (2 • P) + W.b₂ / 12)) *
      (shifted_weierstrass_value P + W.b₂ / 12 - (shifted_weierstrass_value (2 • P) + W.b₂ / 12)) *
      (shifted_weierstrass_value (3 • P) + W.b₂ / 12 + 3 * (shifted_weierstrass_value P + W.b₂ / 12) + 2 * (shifted_weierstrass_value (2 • P) + W.b₂ / 12))) =
      -108⁻¹ * W.c₆ + ((4 * (shifted_weierstrass_value P + W.b₂ / 12) ^ 3 - W.c₄ / 12 * (shifted_weierstrass_value P + W.b₂ / 12)) +
        (4 * (shifted_weierstrass_value (2 • P) + W.b₂ / 12) ^ 3 - W.c₄ / 12 * (shifted_weierstrass_value (2 • P) + W.b₂ / 12))) by
    rw [two_cubic_shifted_form, two_cubic_shifted_form] at h_loc_23167
    linear_combination h_loc_23167] at hleft
  rcases hleft with h | h
  · exact eva_108 h
  · rw [heq, hc.2] at h
    omega

end w_arith.Variants_1.is_surjective_mod_prime
