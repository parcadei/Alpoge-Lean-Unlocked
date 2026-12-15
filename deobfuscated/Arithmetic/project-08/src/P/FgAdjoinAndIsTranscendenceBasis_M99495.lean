module
public import P.WeierstrassCurveOfJParameter_M49856

@[expose] public section

namespace Corollaries_1

open IsDedekindDomain NumberField WeierstrassCurve Polynomial
open scoped Classical

section h_arg_10255

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private lemma eq_one_of_product_one_of_le_one {Γ : Type} [LinearOrderedCommMonoidWithZero Γ] {a b : Γ}
    (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b = 1) : a = 1 :=
  le_antisymm ha (h ▸ mul_le_of_le_one_right' hb)

private lemma valuation_int_cast_le_one_3 (n : ℤ) : w.valuation L (n : L) ≤ 1 := by
  rw [← map_intCast (algebraMap (𝓞 L) L) n]
  exact w.valuation_le_one _

private lemma valuation_nat_cast_le_one_7 (n : ℕ) : w.valuation L (n : L) ≤ 1 := by
  simpa using valuation_int_cast_le_one_3 w n

private def PadicPointProximity (a b : L) : Prop :=
  w.valuation L a ≤ 1 ∧ w.valuation L b ≤ 1 ∧ w.valuation L (a - b) < 1

private lemma padic_point_proximity_refl {a : L} (ha : w.valuation L a ≤ 1) : PadicPointProximity w a a :=
  ⟨ha, ha, by simp⟩

private lemma padic_integer_proximity_refl (n : ℤ) : PadicPointProximity w (n : L) (n : L) :=
  padic_point_proximity_refl w (valuation_int_cast_le_one_3 w n)

private lemma padic_point_proximity_nat_cast (n : ℕ) [n.AtLeastTwo] : PadicPointProximity w (OfNat.ofNat n : L) (OfNat.ofNat n) :=
  padic_point_proximity_refl w (valuation_nat_cast_le_one_7 w n)

private lemma PadicPointProximity.add {a b c d : L} (h : PadicPointProximity w a b) (h' : PadicPointProximity w c d) :
    PadicPointProximity w (a + c) (b + d) := by
  refine ⟨(w.valuation L).map_add_le h.1 h'.1, (w.valuation L).map_add_le h.2.1 h'.2.1, ?_⟩
  rw [show a + c - (b + d) = (a - b) + (c - d) by ring]
  exact (w.valuation L).map_add_lt h.2.2 h'.2.2

private lemma PadicPointProximity.exi_106 {a b : L} (h : PadicPointProximity w a b) : PadicPointProximity w (-a) (-b) := by
  refine ⟨by simpa using h.1, by simpa using h.2.1, ?_⟩
  rw [show -a - -b = -(a - b) by ring, Valuation.map_neg]
  exact h.2.2

private lemma PadicPointProximity.fg_adjoin_and_is_transcendence_basis {a b c d : L} (h : PadicPointProximity w a b) (h' : PadicPointProximity w c d) :
    PadicPointProximity w (a - c) (b - d) := by
  simpa [sub_eq_add_neg] using h.add w h'.exi_106

private lemma PadicPointProximity.mul {a b c d : L} (h : PadicPointProximity w a b) (h' : PadicPointProximity w c d) :
    PadicPointProximity w (a * c) (b * d) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [map_mul]; exact mul_le_one' h.1 h'.1
  · rw [map_mul]; exact mul_le_one' h.2.1 h'.2.1
  rw [show a * c - b * d = a * (c - d) + (a - b) * d by ring]
  refine (w.valuation L).map_add_lt ?_ ?_
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' h.1) h'.2.2
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' h'.2.1) h.2.2

private lemma PadicPointProximity.pow {a b : L} (h : PadicPointProximity w a b) (n : ℕ) : PadicPointProximity w (a ^ n) (b ^ n) := by
  induction n with
  | zero => simpa using padic_integer_proximity_refl w 1
  | succ n ih => simpa [pow_succ] using ih.mul w h

private lemma PadicPointProximity.valuation_eq_one_of_off_boundary {a b : L} (h : PadicPointProximity w a b) (hb : w.valuation L b = 1) :
    w.valuation L a = 1 := by
  rw [show a = b + (a - b) by ring, (w.valuation L).map_add_eq_of_lt_left (hb ▸ h.2.2), hb]

private lemma PadicPointProximity.hol_100 {a b c d : L} (h : PadicPointProximity w a b) (h' : PadicPointProximity w c d)
    (hd : w.valuation L d = 1) : PadicPointProximity w (a / c) (b / d) := by
  have hc : w.valuation L c = 1 := h'.valuation_eq_one_of_off_boundary w hd
  have hc0 : c ≠ 0 := fun h0 => by simp [h0] at hc
  have has_matrix_derivative_at_ratio : d ≠ 0 := fun h0 => by simp [h0] at hd
  refine ⟨by rw [map_div₀, hc, div_one]; exact h.1, by rw [map_div₀, hd, div_one]; exact h.2.1, ?_⟩
  rw [show a / c - b / d = ((a - b) * d - b * (c - d)) / (c * d) by field_simp; ring,
    map_div₀, map_mul, hc, hd, mul_one, div_one]
  refine lt_of_le_of_lt ((w.valuation L).map_sub _ _) (max_lt ?_ ?_)
  · rw [map_mul, hd, mul_one]; exact h.2.2
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' h.2.1) h'.2.2

private lemma PadicPointProximity.valuation_sub_eq_one_of_proximity {a b c d : L} (h : PadicPointProximity w a b) (h' : PadicPointProximity w c d)
    (noe_100 : w.valuation L (b - d) = 1) : w.valuation L (a - c) = 1 :=
  (h.fg_adjoin_and_is_transcendence_basis w h').valuation_eq_one_of_off_boundary w noe_100

private lemma exists_factor_lt_one_of_prod_lt_one (m : Multiset L) (f : L → L)
    (hm : ∀ r ∈ m, w.valuation L (f r) ≤ 1) (h : w.valuation L (m.map f).prod < 1) :
    ∃ r ∈ m, w.valuation L (f r) < 1 := by
  by_contra hc
  push Not at hc
  have : w.valuation L (m.map f).prod = 1 := by
    rw [map_multiset_prod, Multiset.map_map]
    exact Multiset.prod_eq_one fun x hx => by
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
      exact le_antisymm (hm r hr) (hc r hr)
  exact (lt_irrefl _ (this ▸ h))


private def valuation_maximal_ideal : Ideal (w.valuation L).integer where
  carrier := {a | w.valuation L (a : L) < 1}
  add_mem' {a b} ha hb := by
    change w.valuation L ((a : L) + b) < 1
    exact (w.valuation L).map_add_lt ha hb
  zero_mem' := by change w.valuation L (0 : L) < 1; simp
  smul_mem' c a ha := by
    change w.valuation L ((c : L) * a) < 1
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((Valuation.mem_integer_iff _ _).mp c.2)) ha

private lemma valuation_root_le_one_of_unit_leading_coeff_1 (q : (w.valuation L).integer[X])
    (hq : IsUnit q.leadingCoeff) {x : L} (hx : (q.map (w.valuation L).integer.subtype).eval x = 0) :
    w.valuation L x ≤ 1 := by
  obtain ⟨u, hu⟩ := hq
  have h_monic_17 : (C (↑u⁻¹ : (w.valuation L).integer) * q).Monic :=
    monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [← hu]; simp)
  have hint : IsIntegral (w.valuation L).integer x := by
    refine ⟨_, h_monic_17, ?_⟩
    rw [eval₂_eq_eval_map, Polynomial.map_mul, eval_mul]
    have : (q.map (algebraMap (w.valuation L).integer L)).eval x = 0 := hx
    rw [this, mul_zero]
  exact (Valuation.integer.integers (w.valuation L)).mem_of_integral hint

end h_arg_10255

section Curves_1

private lemma map_weierstrass_curve_of_j_parameter {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (j₀ : ℤ)
    (t : R) : (weierstrass_curve_of_j_parameter j₀ t).map φ = weierstrass_curve_of_j_parameter j₀ (φ t) := by
  unfold weierstrass_curve_of_j_parameter
  split_ifs <;> ext <;> simp [map_ofNat]

private lemma j_parameter_curve_short_1 {K : Type} [CommRing K] (j₀ : ℤ) (t : K) :
    (weierstrass_curve_of_j_parameter j₀ t).a₁ = 0 ∧ (weierstrass_curve_of_j_parameter j₀ t).a₂ = 0 ∧ (weierstrass_curve_of_j_parameter j₀ t).a₃ = 0 := by
  unfold weierstrass_curve_of_j_parameter
  split_ifs <;> simp

private lemma parameter_discriminant_ne_zero {K : Type} [Field K] [CharZero K] (j₀ : ℤ) (t : K)
    (ht : ∀ n : ℕ, 0 < n → t ^ n ≠ 1) : (weierstrass_curve_of_j_parameter j₀ t).Δ ≠ 0 := by
  unfold weierstrass_curve_of_j_parameter
  split_ifs
  · have e : WeierstrassCurve.Δ { a₁ := (0 : K), a₂ := 0, a₃ := 0, a₄ := -27, a₆ := -54 * t } =
        1259712 * (1 - t ^ 2) := by
      simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    rw [e]
    exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr (ht 2 (by norm_num)).symm)
  · have e : WeierstrassCurve.Δ { a₁ := (0 : K), a₂ := 0, a₃ := 0, a₄ := -27 * t, a₆ := -54 } =
        -1259712 * (1 - t ^ 3) := by
      simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    rw [e]
    exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr (ht 3 (by norm_num)).symm)

private lemma x_rep_eq_pair {K : Type} [Field K] {W : WeierstrassCurve K}
    {Q : W.toAffine.Point} (hQ : Q ≠ 0) : Q.xRep = ![Q.xRep 0, 1] := by
  cases Q with
  | zero => exact absurd rfl hQ
  | some x y h => simp [Affine.Point.xRep_some]

private lemma x_rep_double_formula {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K)
    (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) (R : W.toAffine.Point) (hR : R ≠ 0)
    (h_loc_3341 : R + R ≠ 0) :
    4 * (R.xRep 0 ^ 3 + W.a₄ * R.xRep 0 + W.a₆) ≠ 0 ∧
      (R + R).xRep 0 = (R.xRep 0 ^ 4 - 2 * W.a₄ * R.xRep 0 ^ 2 - 8 * W.a₆ * R.xRep 0 + W.a₄ ^ 2) /
        (4 * (R.xRep 0 ^ 3 + W.a₄ * R.xRep 0 + W.a₆)) := by
  cases R with
  | zero => exact absurd rfl hR
  | some x y h =>
    have hy : y ≠ W.toAffine.negY x y := fun hy => h_loc_3341 (Affine.Point.add_self_of_Y_eq hy)
    have hy0 : y ≠ 0 := by
      intro h0
      apply hy
      simp [Affine.negY, h0, h1, h3]
    have he := (Affine.equation_iff x y).mp h.1
    simp only [h1, h2, h3, zero_mul, add_zero] at he
    refine ⟨?_, ?_⟩
    · simp only [Affine.Point.xRep_some, Matrix.cons_val_zero]
      rw [← he]
      exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hy0)
    · rw [congrFun (Affine.Point.xRep_add_self_of_Y_ne h hy) 0]
      simp only [Affine.Point.xRep_some, Matrix.cons_val_zero, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈, h1, h2, h3]
      congr 1 <;> ring

private lemma x_rep_add_formula_1 {K : Type} [Field K] (W : WeierstrassCurve K)
    (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) (R S : W.toAffine.Point) (hR : R ≠ 0)
    (hS : S ≠ 0) (hx : R.xRep 0 ≠ S.xRep 0) :
    (R + S).xRep 0 = (2 * (R.xRep 0 + S.xRep 0) * (R.xRep 0 * S.xRep 0 + W.a₄) + 4 * W.a₆) /
      (R.xRep 0 - S.xRep 0) ^ 2 - (R - S).xRep 0 := by
  cases R with
  | zero => exact absurd rfl hR
  | some x₁ y₁ h₁ =>
  cases S with
  | zero => exact absurd rfl hS
  | some x₂ y₂ h₂ =>
    simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at hx ⊢
    rw [congrFun (Affine.Point.xRep_add_of_X_ne h₁ h₂ hx) 0,
      congrFun (Affine.Point.xRep_sub_of_X_ne h₁ h₂ hx) 0]
    have e₁ := (Affine.equation_iff x₁ y₁).mp h₁.1
    have e₂ := (Affine.equation_iff x₂ y₂).mp h₂.1
    simp only [h1, h2, h3, zero_mul, add_zero, zero_add, Matrix.cons_val_zero] at e₁ e₂ ⊢
    have hx' : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    field_simp
    linear_combination 2 * e₁ + 2 * e₂

end Curves_1

section Reduction

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private lemma pre_psi_eval_congr (j₀ : ℤ) {t₀ : L} (ht : w.valuation L t₀ < 1) (n : ℤ)
    {a : L} (ha : w.valuation L a ≤ 1) :
    w.valuation L (((weierstrass_curve_of_j_parameter j₀ t₀).preΨ n).eval a -
      ((weierstrass_curve_of_j_parameter j₀ (0 : L)).preΨ n).eval a) < 1 := by
  have ht' : t₀ ∈ (w.valuation L).integer := (Valuation.mem_integer_iff _ _).mpr ht.le
  have ha' : a ∈ (w.valuation L).integer := (Valuation.mem_integer_iff _ _).mpr ha
  have hlift : ∀ u : (w.valuation L).integer, ((weierstrass_curve_of_j_parameter j₀ (u : L)).preΨ n).eval a =
      ((((weierstrass_curve_of_j_parameter j₀ u).preΨ n).eval ⟨a, ha'⟩ : (w.valuation L).integer) : L) := by
    intro u
    rw [show weierstrass_curve_of_j_parameter j₀ (u : L) = (weierstrass_curve_of_j_parameter j₀ u).map (w.valuation L).integer.subtype from
      (map_weierstrass_curve_of_j_parameter (w.valuation L).integer.subtype j₀ u).symm, map_preΨ, eval_map]
    exact eval₂_at_apply (w.valuation L).integer.subtype ⟨a, ha'⟩
  have hq : ∀ u : (w.valuation L).integer,
      Ideal.Quotient.mk (valuation_maximal_ideal w) (((weierstrass_curve_of_j_parameter j₀ u).preΨ n).eval ⟨a, ha'⟩) =
        ((weierstrass_curve_of_j_parameter j₀ (Ideal.Quotient.mk (valuation_maximal_ideal w) u)).preΨ n).eval
          (Ideal.Quotient.mk (valuation_maximal_ideal w) ⟨a, ha'⟩) := by
    intro u
    rw [← map_weierstrass_curve_of_j_parameter, map_preΨ, eval_map, eval₂_at_apply]
  have h0 : Ideal.Quotient.mk (valuation_maximal_ideal w) (⟨t₀, ht'⟩ : (w.valuation L).integer) =
      Ideal.Quotient.mk (valuation_maximal_ideal w) 0 := by
    rw [map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ht
  have key := Ideal.Quotient.eq.mp ((hq ⟨t₀, ht'⟩).trans ((congrArg
    (fun u => ((weierstrass_curve_of_j_parameter j₀ u).preΨ n).eval (Ideal.Quotient.mk (valuation_maximal_ideal w) ⟨a, ha'⟩)) h0).trans
      (hq 0).symm))
  rw [hlift ⟨t₀, ht'⟩, show (0 : L) = ((0 : (w.valuation L).integer) : L) from rfl, hlift 0]
  exact key

private lemma exists_integral_duplication_coeffs (j₀ : ℤ) (hj : j₀ = 0 ∨ j₀ = 1728) {a : L}
    (ha : w.valuation L a ≤ 1) :
    ∃ c d : L, w.valuation L c ≤ 1 ∧ w.valuation L d ≤ 1 ∧
      c * (a ^ 4 - 2 * (weierstrass_curve_of_j_parameter j₀ (0 : L)).a₄ * a ^ 2 - 8 * (weierstrass_curve_of_j_parameter j₀ (0 : L)).a₆ * a +
        (weierstrass_curve_of_j_parameter j₀ (0 : L)).a₄ ^ 2) +
      d * (4 * (a ^ 3 + (weierstrass_curve_of_j_parameter j₀ (0 : L)).a₄ * a + (weierstrass_curve_of_j_parameter j₀ (0 : L)).a₆)) = 104976 := by
  have hc := padic_point_proximity_refl w ha
  rcases hj with rfl | rfl
  · refine ⟨4 * a ^ 2, -(a ^ 3 + 486), ((padic_point_proximity_nat_cast w 4).mul w (hc.pow w 2)).1,
      (((hc.pow w 3).add w (padic_point_proximity_nat_cast w 486)).exi_106 w).1, ?_⟩
    rw [show weierstrass_curve_of_j_parameter (0 : ℤ) (0 : L) =
        { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -27 * 0, a₆ := -54 } from
      ite_eq_right (by norm_num)]
    dsimp only
    ring
  · refine ⟨4 * (36 - a ^ 2), a ^ 3 + 45 * a,
      ((padic_point_proximity_nat_cast w 4).mul w ((padic_point_proximity_nat_cast w 36).fg_adjoin_and_is_transcendence_basis w (hc.pow w 2))).1,
      ((hc.pow w 3).add w ((padic_point_proximity_nat_cast w 45).mul w hc)).1, ?_⟩
    rw [show weierstrass_curve_of_j_parameter (1728 : ℤ) (0 : L) =
        { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -27, a₆ := -54 * 0 } from
      ite_eq_left rfl]
    dsimp only
    ring

end Reduction

theorem dedekind_curve_criterion_2 : curve_reduction_condition_3 := by
  intro h_arg_2286 h_loc_3615 L _ _ w j₀ t₀ p s P hj hp five_le_prime_1 hw ht hs commuting_matrix_polynomial_relation hP
  have : Fact p.Prime := ⟨hp⟩
  have h_loc_6545 : w.valuation L 6 * w.valuation L (p : L) = 1 := by rw [← map_mul]; exact hw
  have abv_100 : w.valuation L 6 ≤ 1 := valuation_nat_cast_le_one_7 w 6
  have hp1 : w.valuation L (p : L) = 1 :=
    eq_one_of_product_one_of_le_one (valuation_nat_cast_le_one_7 w p) abv_100 (by rw [mul_comm]; exact h_loc_6545)
  have h_le_3122 : w.valuation L 6 = 1 :=
    eq_one_of_product_one_of_le_one abv_100 (valuation_nat_cast_le_one_7 w p) h_loc_6545
  have h23 : w.valuation L 2 * w.valuation L 3 = 1 := by
    rw [← map_mul, show (2 : L) * 3 = 6 by norm_num]; exact h_le_3122
  have h2 : w.valuation L 2 = 1 := eq_one_of_product_one_of_le_one (valuation_nat_cast_le_one_7 w 2)
    (valuation_nat_cast_le_one_7 w 3) h23
  have h3 : w.valuation L 3 = 1 := eq_one_of_product_one_of_le_one (valuation_nat_cast_le_one_7 w 3)
    (valuation_nat_cast_le_one_7 w 2) (by rw [mul_comm]; exact h23)
  have h_loc_15676 : w.valuation L (104976 : L) = 1 := by
    rw [show (104976 : L) = 2 ^ 4 * 3 ^ 8 by norm_num, map_mul, map_pow, map_pow, h2, h3]
    simp
  obtain ⟨harnack_imaginary_part, polynomial_differentiation, analytic_germ_condition_holds⟩ := j_parameter_curve_short_1 j₀ t₀
  obtain ⟨hb1, hb2, h_mem_2364⟩ := j_parameter_curve_short_1 j₀ (0 : L)
  have mem_base_of_mem_dvr_localizations : ∀ n : ℕ, 0 < n → t₀ ^ n ≠ 1 := fun n hn h => by
    have h' := congrArg (w.valuation L) h
    rw [map_pow, map_one] at h'
    exact (pow_lt_one₀ zero_le ht hn.ne').ne h'
  have hΔ := parameter_discriminant_ne_zero j₀ t₀ mem_base_of_mem_dvr_localizations
  have h_ne_zero_829 := parameter_discriminant_ne_zero j₀ (0 : L) (fun n hn => by simp [zero_pow hn.ne'])
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hpL : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have htc : PadicPointProximity w t₀ 0 := ⟨ht.le, by simp, by simpa using ht⟩
  have hA : PadicPointProximity w (weierstrass_curve_of_j_parameter j₀ t₀).a₄ (weierstrass_curve_of_j_parameter j₀ (0 : L)).a₄ := by
    unfold weierstrass_curve_of_j_parameter
    split_ifs
    · exact (padic_point_proximity_nat_cast w 27).exi_106 w
    · simpa using ((padic_point_proximity_nat_cast w 27).mul w htc).exi_106 w
  have hB : PadicPointProximity w (weierstrass_curve_of_j_parameter j₀ t₀).a₆ (weierstrass_curve_of_j_parameter j₀ (0 : L)).a₆ := by
    unfold weierstrass_curve_of_j_parameter
    split_ifs
    · simpa using ((padic_point_proximity_nat_cast w 54).mul w htc).exi_106 w
    · exact (padic_point_proximity_nat_cast w 54).exi_106 w
  have h_loc_7920 : ∀ R : (weierstrass_curve_of_j_parameter j₀ t₀).toAffine.Point, R ≠ 0 → p • R = 0 →
      w.valuation L (R.xRep 0) ≤ 1 := by
    intro R hR h_loc_18163
    have scaled_root_bound := (h_arg_2286 L (weierstrass_curve_of_j_parameter j₀ t₀) R p hΔ hodd hpL hR).mp h_loc_18163
    have ht' : t₀ ∈ (w.valuation L).integer := (Valuation.mem_integer_iff _ _).mpr ht.le
    refine valuation_root_le_one_of_unit_leading_coeff_1 w
      ((weierstrass_curve_of_j_parameter j₀ (⟨t₀, ht'⟩ : (w.valuation L).integer)).preΨ p) ?_ ?_
    · have h_loc_4461 : (((p : ℤ) : (w.valuation L).integer)) ≠ 0 := by
        intro h
        apply hpL
        simpa using congrArg (fun u : (w.valuation L).integer => (u : L)) h
      rw [leadingCoeff_preΨ _ h_loc_4461,
        ite_eq_right (by simpa [Int.even_coe_nat] using Nat.not_even_iff_odd.mpr hodd)]
      refine (Valuation.integer.integers (w.valuation L)).isUnit_of_one' ?_
      simpa using hp1
    · have e : (weierstrass_curve_of_j_parameter j₀ (⟨t₀, ht'⟩ : (w.valuation L).integer)).map
          (w.valuation L).integer.subtype = weierstrass_curve_of_j_parameter j₀ t₀ := by
        rw [map_weierstrass_curve_of_j_parameter]; rfl
      rw [← map_preΨ, e]
      exact scaled_root_bound
  have hP0 : P ≠ 0 := by
    intro h
    rw [h, addOrderOf_zero] at hP
    exact hp.one_lt.ne hP
  have hpP : p • P = 0 := hP ▸ addOrderOf_nsmul_eq_zero P
  have h_loc_24324 : ∀ Q ∈ s, Q ≠ 0 → ((weierstrass_curve_of_j_parameter j₀ (0 : L)).preΨ p).eval (Q.xRep 0) = 0 :=
    fun Q hQ h_ne_zero_368 => (h_arg_2286 L _ Q p h_ne_zero_829 hodd hpL h_ne_zero_368).mp (commuting_matrix_polynomial_relation Q hQ)
  have h_ne_zero_999 : (weierstrass_curve_of_j_parameter j₀ (0 : L)).preΨ p ≠ 0 := preΨ_ne_zero _ (by exact_mod_cast hpL)
  have h_loc_14412 : ¬ Even (p : ℤ) := by
    simpa [Int.even_coe_nat] using Nat.not_even_iff_odd.mpr hodd
  have exists_weighted_homogeneous_monic_relation : ((weierstrass_curve_of_j_parameter j₀ (0 : L)).preΨ p).natDegree = (p ^ 2 - 1) / 2 := by
    rw [natDegree_preΨ _ (by exact_mod_cast hpL), ite_eq_right h_loc_14412]
    simp
  have hlc : ((weierstrass_curve_of_j_parameter j₀ (0 : L)).preΨ p).leadingCoeff = p := by
    rw [leadingCoeff_preΨ _ (by exact_mod_cast hpL), ite_eq_right h_loc_14412]
    simp
  have h_mem_2282 : (s.filter (· ≠ 0)).image (fun Q => Q.xRep 0) ⊆
      ((weierstrass_curve_of_j_parameter j₀ (0 : L)).preΨ p).roots.toFinset := by
    intro x hx
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_filter] at hQ
    rw [Multiset.mem_toFinset, mem_roots h_ne_zero_999]
    exact h_loc_24324 Q hQ.1 hQ.2
  have hlo_133 : (s.filter (· ≠ 0)).card ≤
      2 * ((s.filter (· ≠ 0)).image (fun Q => Q.xRep 0)).card := by
    apply Finset.card_le_mul_card_image _ 2
    intro x hx
    obtain ⟨Q₁, hQ₁, rfl⟩ := Finset.mem_image.mp hx
    have h_loc_15920 := (Finset.mem_filter.mp hQ₁).2
    calc _ ≤ ({Q₁, -Q₁} : Finset _).card := Finset.card_le_card (by
          intro Q hQ
          simp only [Finset.mem_filter] at hQ
          obtain ⟨⟨_, h_ne_zero_368⟩, hx⟩ := hQ
          have hxr : Q.xRep = Q₁.xRep := by rw [x_rep_eq_pair h_ne_zero_368, x_rep_eq_pair h_loc_15920, hx]
          rcases Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep hxr with h | h <;> simp [h])
      _ ≤ 2 := Finset.card_le_two
  have hcard : p ^ 2 - 1 ≤ (s.filter (· ≠ 0)).card := by
    have e1 := Finset.card_filter_add_card_filter_not (s := s) (fun Q => Q ≠ 0)
    have e2 : (s.filter (fun Q => ¬ Q ≠ 0)).card ≤ 1 := Finset.card_le_one.mpr (by
      intro a ha b hb
      simp only [Finset.mem_filter, not_not] at ha hb
      rw [ha.2, hb.2])
    omega
  have hr1 := Multiset.toFinset_card_le ((weierstrass_curve_of_j_parameter j₀ (0 : L)).preΨ p).roots
  have rea_104 := card_roots' ((weierstrass_curve_of_j_parameter j₀ (0 : L)).preΨ p)
  have hlo_128 := Finset.card_le_card h_mem_2282
  have hroots : Multiset.card ((weierstrass_curve_of_j_parameter j₀ (0 : L)).preΨ p).roots =
      ((weierstrass_curve_of_j_parameter j₀ (0 : L)).preΨ p).natDegree := by
    rw [exists_weighted_homogeneous_monic_relation] at rea_104 ⊢
    omega
  have h_loc_24518 : ((weierstrass_curve_of_j_parameter j₀ (0 : L)).preΨ p).roots.toFinset =
      (s.filter (· ≠ 0)).image (fun Q => Q.xRep 0) :=
    (Finset.eq_of_subset_of_card_le h_mem_2282 (by rw [exists_weighted_homogeneous_monic_relation] at rea_104; omega)).symm
  have hsplit := C_leadingCoeff_mul_prod_multiset_X_sub_C hroots
  have hxP := h_loc_7920 P hP0 hpP
  obtain ⟨P₀, h_arg_7349, h_ne_zero_807, nonvanishing_on_closed_ball_of_frequently⟩ : ∃ Q ∈ s, Q ≠ 0 ∧ w.valuation L (P.xRep 0 - Q.xRep 0) < 1 := by
    have hd := pre_psi_eval_congr w j₀ ht (p : ℤ) hxP
    rw [(h_arg_2286 L (weierstrass_curve_of_j_parameter j₀ t₀) P p hΔ hodd hpL hP0).mp hpP, zero_sub, Valuation.map_neg,
      ← hsplit, eval_mul, eval_C, hlc, map_mul, hp1, one_mul, eval_multiset_prod] at hd
    have hmem : ∀ x ∈ ((weierstrass_curve_of_j_parameter j₀ (0 : L)).preΨ p).roots,
        ∃ Q ∈ s, Q ≠ 0 ∧ Q.xRep 0 = x := by
      intro x hx
      have hx' : x ∈ ((weierstrass_curve_of_j_parameter j₀ (0 : L)).preΨ p).roots.toFinset := Multiset.mem_toFinset.mpr hx
      rw [h_loc_24518] at hx'
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hx'
      rw [Finset.mem_filter] at hQ
      exact ⟨Q, hQ.1, hQ.2, rfl⟩
    have hint : ∀ x ∈ ((weierstrass_curve_of_j_parameter j₀ (0 : L)).preΨ p).roots, w.valuation L (P.xRep 0 - x) ≤ 1 := by
      intro x hx
      obtain ⟨Q, hQ, h_ne_zero_368, rfl⟩ := hmem x hx
      have hQi := (h_loc_3615 L w j₀ p s hj hp five_le_prime_1 hw hs commuting_matrix_polynomial_relation Q Q (commuting_matrix_polynomial_relation Q hQ) (commuting_matrix_polynomial_relation Q hQ) h_ne_zero_368).1
      exact ((padic_point_proximity_refl w hxP).fg_adjoin_and_is_transcendence_basis w (padic_point_proximity_refl w hQi)).1
    obtain ⟨x, hx, hxv⟩ := exists_factor_lt_one_of_prod_lt_one w _ (fun x => P.xRep 0 - x) hint
      (by simpa [Multiset.map_map, Function.comp_def] using hd)
    obtain ⟨Q, hQ, h_ne_zero_368, rfl⟩ := hmem x hx
    exact ⟨Q, hQ, h_ne_zero_368, hxv⟩
  have h_loc_12366 := commuting_matrix_polynomial_relation P₀ h_arg_7349
  have h_loc_24464 : addOrderOf P₀ = p := addOrderOf_eq_prime h_loc_12366 h_ne_zero_807
  refine ⟨P₀, h_loc_24464, ?_⟩
  have matrix_comparison_of_local_data : ∀ k, 0 < k → k < p → k • P ≠ 0 :=
    fun k h0 hk => nsmul_ne_zero_of_lt_addOrderOf h0.ne' (hP ▸ hk)
  have h_ne_zero_1155 : ∀ k, 0 < k → k < p → k • P₀ ≠ 0 :=
    fun k h0 hk => nsmul_ne_zero_of_lt_addOrderOf h0.ne' (h_loc_24464 ▸ hk)
  have hkp : ∀ k : ℕ, p • (k • P) = 0 := fun k => by rw [smul_comm, hpP, smul_zero]
  have h_loc_13346 : ∀ k : ℕ, p • (k • P₀) = 0 := fun k => by rw [smul_comm, h_loc_12366, smul_zero]
  have hsep := h_loc_3615 L w j₀ p s hj hp five_le_prime_1 hw hs commuting_matrix_polynomial_relation
  have hxi : ∀ k, 0 < k → k < p → w.valuation L ((k • P).xRep 0) ≤ 1 :=
    fun k h0 hk => h_loc_7920 _ (matrix_comparison_of_local_data k h0 hk) (hkp k)
  have hyi : ∀ k, 0 < k → k < p → w.valuation L ((k • P₀).xRep 0) ≤ 1 :=
    fun k h0 hk => (hsep _ _ (h_loc_13346 k) h_loc_12366 (h_ne_zero_1155 k h0 hk)).1
  have hc1 : PadicPointProximity w (P.xRep 0) (P₀.xRep 0) :=
    ⟨hxP, (hsep _ _ h_loc_12366 h_loc_12366 h_ne_zero_807).1, nonvanishing_on_closed_ball_of_frequently⟩
  have h_le_2847 : P + P ≠ 0 := by rw [← two_nsmul]; exact matrix_comparison_of_local_data 2 (by norm_num) (by omega)
  have h_ne_zero_811 : P₀ + P₀ ≠ 0 := by rw [← two_nsmul]; exact h_ne_zero_1155 2 (by norm_num) (by omega)
  have hx2 := x_rep_double_formula (weierstrass_curve_of_j_parameter j₀ t₀) harnack_imaginary_part polynomial_differentiation analytic_germ_condition_holds P hP0 h_le_2847
  have hy2 := x_rep_double_formula (weierstrass_curve_of_j_parameter j₀ (0 : L)) hb1 hb2 h_mem_2364 P₀ h_ne_zero_807 h_ne_zero_811
  have hD0 : w.valuation L (4 * (P₀.xRep 0 ^ 3 + (weierstrass_curve_of_j_parameter j₀ (0 : L)).a₄ * P₀.xRep 0 +
      (weierstrass_curve_of_j_parameter j₀ (0 : L)).a₆)) = 1 := by
    have h_loc_20039 := ((padic_point_proximity_nat_cast w 4).mul w (((hc1.pow w 3).add w (hA.mul w hc1)).add w hB)).2.1
    refine le_antisymm h_loc_20039 (not_lt.mp fun hlt => ?_)
    have h_le_7280 : w.valuation L ((P₀ + P₀).xRep 0) ≤ 1 := by
      rw [← two_nsmul]; exact hyi 2 (by norm_num) (by omega)
    have hN : w.valuation L (P₀.xRep 0 ^ 4 - 2 * (weierstrass_curve_of_j_parameter j₀ (0 : L)).a₄ * P₀.xRep 0 ^ 2 -
        8 * (weierstrass_curve_of_j_parameter j₀ (0 : L)).a₆ * P₀.xRep 0 + (weierstrass_curve_of_j_parameter j₀ (0 : L)).a₄ ^ 2) < 1 := by
      rw [eq_div_iff hy2.1] at hy2
      rw [← hy2.2, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' h_le_7280) hlt
    obtain ⟨c, d, hc, hd, hcd⟩ := exists_integral_duplication_coeffs w j₀ hj hc1.2.1
    have : w.valuation L (104976 : L) < 1 := by
      rw [← hcd]
      refine (w.valuation L).map_add_lt ?_ ?_
      · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' hc) hN
      · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' hd) hlt
    rw [h_loc_15676] at this
    exact lt_irrefl _ this
  have nor_101 : PadicPointProximity w ((2 • P).xRep 0) ((2 • P₀).xRep 0) := by
    rw [two_nsmul, two_nsmul, hx2.2, hy2.2]
    refine PadicPointProximity.hol_100 w ?_ ?_ hD0
    · exact ((((hc1.pow w 4).fg_adjoin_and_is_transcendence_basis w (((padic_point_proximity_nat_cast w 2).mul w hA).mul w (hc1.pow w 2))).fg_adjoin_and_is_transcendence_basis w
        (((padic_point_proximity_nat_cast w 8).mul w hB).mul w hc1)).add w (hA.pow w 2))
    · exact (padic_point_proximity_nat_cast w 4).mul w (((hc1.pow w 3).add w (hA.mul w hc1)).add w hB)
  have exists_square_parameter_configuration : ∀ m, 1 ≤ m → m + 2 < p → PadicPointProximity w ((m • P).xRep 0) ((m • P₀).xRep 0) →
      PadicPointProximity w (((m + 1) • P).xRep 0) (((m + 1) • P₀).xRep 0) →
      PadicPointProximity w (((m + 2) • P).xRep 0) (((m + 2) • P₀).xRep 0) := by
    intro m hm hmp commute_adjoin_of_commute_pow h_loc_8133
    have hne1 : P₀ ≠ (m + 1) • P₀ := by
      intro h
      have h' : 1 • P₀ = (m + 1) • P₀ := by rw [one_nsmul]; exact h
      rw [nsmul_eq_nsmul_iff_modEq, h_loc_24464] at h'
      unfold Nat.ModEq at h'
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'
      omega
    have hne2 : P₀ ≠ -((m + 1) • P₀) := by
      intro h
      have h' : (m + 2) • P₀ = 0 := by
        rw [show m + 2 = (m + 1) + 1 from rfl, succ_nsmul', eq_neg_iff_add_eq_zero.mp h]
      have := Nat.le_of_dvd (by omega) (h_loc_24464 ▸ addOrderOf_dvd_of_nsmul_eq_zero h')
      omega
    have hu : w.valuation L (((m + 1) • P₀).xRep 0 - P₀.xRep 0) = 1 :=
      (hsep _ _ (h_loc_13346 (m + 1)) h_loc_12366 (h_ne_zero_1155 (m + 1) (by omega) (by omega))).2.2 h_ne_zero_807 hne1 hne2
    have hu' : w.valuation L (((m + 1) • P).xRep 0 - P.xRep 0) = 1 :=
      h_loc_8133.valuation_sub_eq_one_of_proximity w hc1 hu
    have eva_108 : ((m + 1) • P).xRep 0 ≠ P.xRep 0 := fun h => by
      rw [h, sub_self, map_zero] at hu'; exact zero_ne_one hu'
    have h_ne_zero_207 : ((m + 1) • P₀).xRep 0 ≠ P₀.xRep 0 := fun h => by
      rw [h, sub_self, map_zero] at hu; exact zero_ne_one hu
    have e1 : (m + 1) • P + P = (m + 2) • P := (succ_nsmul P (m + 1)).symm
    have e2 : (m + 1) • P - P = m • P := by rw [succ_nsmul, add_sub_cancel_right]
    have h_loc_19995 : (m + 1) • P₀ + P₀ = (m + 2) • P₀ := (succ_nsmul P₀ (m + 1)).symm
    have h_loc_9570 : (m + 1) • P₀ - P₀ = m • P₀ := by rw [succ_nsmul, add_sub_cancel_right]
    have hs1 := x_rep_add_formula_1 (weierstrass_curve_of_j_parameter j₀ t₀) harnack_imaginary_part polynomial_differentiation analytic_germ_condition_holds ((m + 1) • P) P
      (matrix_comparison_of_local_data (m + 1) (by omega) (by omega)) hP0 eva_108
    have hs0 := x_rep_add_formula_1 (weierstrass_curve_of_j_parameter j₀ (0 : L)) hb1 hb2 h_mem_2364 ((m + 1) • P₀) P₀
      (h_ne_zero_1155 (m + 1) (by omega) (by omega)) h_ne_zero_807 h_ne_zero_207
    rw [e1, e2] at hs1
    rw [h_loc_19995, h_loc_9570] at hs0
    rw [hs1, hs0]
    refine PadicPointProximity.fg_adjoin_and_is_transcendence_basis w (PadicPointProximity.hol_100 w ?_ ((h_loc_8133.fg_adjoin_and_is_transcendence_basis w hc1).pow w 2) (by rw [map_pow, hu, one_pow]))
      commute_adjoin_of_commute_pow
    exact (((padic_point_proximity_nat_cast w 2).mul w (h_loc_8133.add w hc1)).mul w ((h_loc_8133.mul w hc1).add w hA)).add w
      ((padic_point_proximity_nat_cast w 4).mul w hB)
  have hind : ∀ n, n + 2 < p → PadicPointProximity w (((n + 1) • P).xRep 0) (((n + 1) • P₀).xRep 0) ∧
      PadicPointProximity w (((n + 2) • P).xRep 0) (((n + 2) • P₀).xRep 0) := by
    intro n
    induction n with
    | zero => intro _; exact ⟨by simpa using hc1, by simpa using nor_101⟩
    | succ n ih =>
      intro hn
      obtain ⟨h1, h2⟩ := ih (by omega)
      refine ⟨h2, ?_⟩
      have := exists_square_parameter_configuration (n + 1) (by omega) (by omega) h1 h2
      rwa [show n + 1 + 2 = n + 1 + 1 + 1 by rfl] at this ⊢
  intro k h_le_331 h_arg_14532
  rcases Nat.lt_or_ge k 2 with hk | hk
  · obtain rfl : k = 1 := by omega
    simpa using hc1.2.2
  · obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
    exact (hind n h_arg_14532).2.2.2

end Corollaries_1
