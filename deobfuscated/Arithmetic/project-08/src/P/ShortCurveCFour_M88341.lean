module
public import P.WeierstrassRatTransformSub_M09879

@[expose] public section

namespace Corollaries_1

open WeierstrassCurve
open scoped Classical PowerSeries Polynomial

private lemma torsion_sum_transform_identity {L : Type} [Field L] [CharZero L] (h_arg_4055 : weierstrass_rat_transform_identity)
    (A B : L) (p : ℕ) (hp : 1 ≤ p) (xs : ℕ → L) :
    weierstrass_rational_function A B p xs = RatFunc.C (p : L) * RatFunc.X -
        RatFunc.C (∑ k ∈ Finset.Ico 1 p, xs k) +
      weierstrass_rat_transform A B (∑ k ∈ Finset.Ico 1 p, (-2 / (RatFunc.X - RatFunc.C (xs k)))) := by
  unfold weierstrass_rational_function
  rw [Finset.sum_congr rfl (fun k _ => h_arg_4055 L A B (xs k)), Finset.sum_add_distrib,
    Finset.sum_sub_distrib, weierstrass_rat_transform_sum, map_sum, map_natCast]
  simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  rw [Nat.cast_sub hp]
  push_cast
  ring

private lemma rational_condition_of_torsion_sum {L : Type} [Field L] [CharZero L]
    (h_arg_10261 : linear_coeffs_zero_of_weierstrass_transform) (h_arg_4315 : weierstrass_cubic_derivative_decomposition) (h_arg_4055 : weierstrass_rat_transform_identity)
    (h_loc_23300 : weierstrass_rational_function_condition) (A B α β α' β' : L) (p : ℕ) (hp : 1 ≤ p) (xs : ℕ → L)
    (h_loc_18176 : division_sequence_condition A B p xs)
    (h_loc_22875 : ∃ h : RatFunc L, (RatFunc.C α' * weierstrass_rational_function A B p xs + RatFunc.C β') /
        (2 * (weierstrass_rational_function A B p xs ^ 3 + RatFunc.C (weierstrass_a_expression A p xs) * weierstrass_rational_function A B p xs +
          RatFunc.C (weierstrass_ab_expression A B p xs))) =
      (RatFunc.C α * RatFunc.X + RatFunc.C β) / (2 * weierstrass_rational_function_2 A B) + weierstrass_rat_transform A B h)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (h_loc_21985 : 4 * weierstrass_a_expression A p xs ^ 3 + 27 * weierstrass_ab_expression A B p xs ^ 2 ≠ 0)
    (eva_108 : 2 * A * β - 3 * B * α ≠ 0) :
    (p : L) * (2 * weierstrass_a_expression A p xs * β' - 3 * weierstrass_ab_expression A B p xs * α') * (4 * A ^ 3 + 27 * B ^ 2) =
      (2 * A * β - 3 * B * α) * (4 * weierstrass_a_expression A p xs ^ 3 + 27 * weierstrass_ab_expression A B p xs ^ 2) := by
  obtain ⟨h, hh⟩ := h_loc_22875
  have h_loc_14475 := h_loc_18176
  unfold division_sequence_condition at h_loc_14475
  set I := weierstrass_rational_function A B p xs with h_arg_6165
  set A' := weierstrass_a_expression A p xs with hA'
  set B' := weierstrass_ab_expression A B p xs with hB'
  set G := I ^ 3 + RatFunc.C A' * I + RatFunc.C B' with h_loc_7129
  have eq_zero_of_rat_mul_integral := weierstrass_rat_function_ne_zero A B
  obtain ⟨a, b, U, hU, hb⟩ := h_arg_4315 L A B α β hΔ
  obtain ⟨a', b', U', hU', hb'⟩ := h_arg_4315 L A' B' α' β' h_loc_21985
  have hf : (RatFunc.C α * RatFunc.X + RatFunc.C β) / (2 * weierstrass_rational_function_2 A B) =
      RatFunc.C a + RatFunc.C b * RatFunc.X +
        weierstrass_rat_transform A B (Polynomial.aeval RatFunc.X U /
          (RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B) * weierstrass_transform RatFunc.X) := by
    have hI := h_loc_23300 L A B A B RatFunc.X U (by rw [weierstrass_transform_x]; simp [weierstrass_rational_function_2])
      (by rw [weierstrass_transform_x]; exact one_ne_zero)
    rw [hI]
    have e := congrArg (Polynomial.aeval (RatFunc.X : RatFunc L)) hU
    simp only [map_add, map_mul, map_sub, Polynomial.aeval_C, Polynomial.aeval_X, map_pow,
      map_ofNat, RatFunc.algebraMap_eq_C] at e
    have hf1 : RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B ≠ (0 : RatFunc L) := eq_zero_of_rat_mul_integral
    have hc : Polynomial.aeval RatFunc.X U * (3 * RatFunc.X ^ 2 + RatFunc.C A) /
        (2 * (RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B)) *
        (2 * (RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B)) =
        Polynomial.aeval RatFunc.X U * (3 * RatFunc.X ^ 2 + RatFunc.C A) :=
      div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hf1)
    unfold weierstrass_rational_function_2
    rw [div_eq_iff (mul_ne_zero two_ne_zero hf1)]
    linear_combination e + hc
  rcases eq_or_ne G 0 with hG | hG
  ·
    exfalso
    rw [hG, mul_zero, div_zero, hf] at hh
    have key : RatFunc.C a + RatFunc.C b * RatFunc.X = weierstrass_rat_transform A B
        (-(Polynomial.aeval RatFunc.X U /
          (RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B) * weierstrass_transform RatFunc.X) -
          h) := by
      rw [weierstrass_rat_transform_sub, show -(Polynomial.aeval RatFunc.X U /
          (RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B) * weierstrass_transform RatFunc.X) =
          RatFunc.C (-1) * (Polynomial.aeval RatFunc.X U /
          (RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B) * weierstrass_transform RatFunc.X) by
            simp, rat_transform_const_mul]
      simp only [map_neg, map_one]
      linear_combination -hh
    obtain ⟨_, analytic_polynomial_condition_of_special_linear⟩ := h_arg_10261 L A B a b _ hΔ key
    apply eva_108
    rw [analytic_polynomial_condition_of_special_linear] at hb
    linear_combination -hb / 3
  · have blo_104 : weierstrass_transform I ≠ 0 := by
      intro h0
      apply hG
      rw [← h_loc_14475, h0]
      ring
    have hg : (RatFunc.C α' * I + RatFunc.C β') / (2 * G) = RatFunc.C a' + RatFunc.C b' * I +
        weierstrass_rat_transform A B (Polynomial.aeval I U' / G * weierstrass_transform I) := by
      rw [h_loc_23300 L A B A' B' I U' h_loc_14475 blo_104]
      have e := congrArg (Polynomial.aeval I) hU'
      simp only [map_add, map_mul, map_sub, Polynomial.aeval_C, Polynomial.aeval_X, map_pow,
        map_ofNat, RatFunc.algebraMap_eq_C] at e
      rw [← h_loc_7129] at e
      have hc : Polynomial.aeval I U' * (3 * I ^ 2 + RatFunc.C A') / (2 * G) * (2 * G) =
          Polynomial.aeval I U' * (3 * I ^ 2 + RatFunc.C A') :=
        div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hG)
      rw [div_eq_iff (mul_ne_zero two_ne_zero hG)]
      linear_combination e + hc
    rw [hg, hf] at hh
    have hI := torsion_sum_transform_identity h_arg_4055 A B p hp xs
    rw [← h_arg_6165] at hI
    set S := ∑ k ∈ Finset.Ico 1 p, xs k
    set H := ∑ k ∈ Finset.Ico 1 p, (-2 / (RatFunc.X - RatFunc.C (xs k)))
    set singleton_height_bound_iff := Polynomial.aeval RatFunc.X U /
      (RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B) * weierstrass_transform RatFunc.X
    set polynomial_differentiation_condition_1 := Polynomial.aeval I U' / G * weierstrass_transform I
    have key : RatFunc.C (a' - b' * S - a) + RatFunc.C (b' * p - b) * RatFunc.X =
        weierstrass_rat_transform A B (singleton_height_bound_iff + h - RatFunc.C b' * H - polynomial_differentiation_condition_1) := by
      rw [weierstrass_rat_transform_sub, weierstrass_rat_transform_sub, weierstrass_rat_transform_add, rat_transform_const_mul]
      simp only [map_sub, map_mul]
      linear_combination hh - RatFunc.C b' * hI
    obtain ⟨_, h_ne_zero_1195⟩ := h_arg_10261 L A B _ _ _ hΔ key
    linear_combination (-((p : L) * (4 * A ^ 3 + 27 * B ^ 2)) / 3) * hb' +
      ((4 * A' ^ 3 + 27 * B' ^ 2) / 3) * hb +
      (2 * (4 * A ^ 3 + 27 * B ^ 2) * (4 * A' ^ 3 + 27 * B' ^ 2) / 3) * h_ne_zero_1195

private lemma map_weierstrass_a_expression {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (A : R) (p : ℕ)
    (x : ℕ → R) : φ (weierstrass_a_expression A p x) = weierstrass_a_expression (φ A) p (fun k => φ (x k)) := by
  simp [weierstrass_a_expression, map_sub, map_sum, map_add, map_mul, map_pow, map_ofNat]

private lemma map_weierstrass_ab_expression {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (A B : R) (p : ℕ)
    (x : ℕ → R) : φ (weierstrass_ab_expression A B p x) = weierstrass_ab_expression (φ A) (φ B) p (fun k => φ (x k)) := by
  simp [weierstrass_ab_expression, map_sub, map_sum, map_add, map_mul, map_pow, map_ofNat]

private lemma weierstrass_a_expression_congr {R : Type} [CommRing R] (A : R) (p : ℕ) {x y : ℕ → R}
    (h : ∀ k ∈ Finset.Ico 1 p, x k = y k) : weierstrass_a_expression A p x = weierstrass_a_expression A p y := by
  unfold weierstrass_a_expression
  rw [Finset.sum_congr rfl (fun k hk => by rw [h k hk])]

private lemma weierstrass_ab_expression_congr {R : Type} [CommRing R] (A B : R) (p : ℕ) {x y : ℕ → R}
    (h : ∀ k ∈ Finset.Ico 1 p, x k = y k) : weierstrass_ab_expression A B p x = weierstrass_ab_expression A B p y := by
  unfold weierstrass_ab_expression
  rw [Finset.sum_congr rfl (fun k hk => by rw [h k hk])]

private lemma rational_function_congr {L : Type} [Field L] (A B : L) (p : ℕ) {x y : ℕ → L}
    (h : ∀ k ∈ Finset.Ico 1 p, x k = y k) : weierstrass_rational_function A B p x = weierstrass_rational_function A B p y := by
  unfold weierstrass_rational_function
  rw [Finset.sum_congr rfl (fun k hk => by rw [h k hk])]

private lemma rational_condition_congr {L : Type} [Field L] (A B : L) (p : ℕ) {x y : ℕ → L}
    (h : ∀ k ∈ Finset.Ico 1 p, x k = y k) :
    division_sequence_condition A B p x ↔ division_sequence_condition A B p y := by
  unfold division_sequence_condition
  rw [rational_function_congr A B p h, weierstrass_a_expression_congr A p h, weierstrass_ab_expression_congr A B p h]

private lemma short_curve_c_four {F : Type} [CommRing F] (W : WeierstrassCurve F) (h1 : W.a₁ = 0)
    (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) : W.c₄ = -48 * W.a₄ := by
  simp only [c₄, b₂, b₄, h1, h2, h3]
  ring

private lemma short_curve_c_six {F : Type} [CommRing F] (W : WeierstrassCurve F) (h1 : W.a₁ = 0)
    (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) : W.c₆ = -864 * W.a₆ := by
  simp only [c₆, b₂, b₄, b₆, h1, h2, h3]
  ring

private lemma short_curve_discriminant_1 {F : Type} [CommRing F] (W : WeierstrassCurve F) (h1 : W.a₁ = 0)
    (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) : W.Δ = -16 * (4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2) := by
  simp only [Δ, b₂, b₄, b₆, b₈, h1, h2, h3]
  ring

private lemma quotient_curve_a_four {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F)
    (p : ℕ) (T : W.toAffine.Point) (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) :
    (quotient_weierstrass_curve W p T).a₄ = weierstrass_a_expression W.a₄ p (fun k => (k • T).xRep 0) := by
  have e : ∀ k : ℕ, 6 * (k • T).xRep 0 ^ 2 + W.b₂ * (k • T).xRep 0 + W.b₄ =
      2 * (3 * (k • T).xRep 0 ^ 2 + W.a₄) := fun k => by
    simp only [b₂, b₄, h1, h2, h3]
    ring
  simp only [quotient_weierstrass_curve, affine_point_value_1, weierstrass_a_expression, e, ← Finset.mul_sum]
  ring

private lemma quotient_curve_a_six {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F)
    (p : ℕ) (T : W.toAffine.Point) (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) :
    (quotient_weierstrass_curve W p T).a₆ = weierstrass_ab_expression W.a₄ W.a₆ p (fun k => (k • T).xRep 0) := by
  have e : ∀ k : ℕ, 10 * (k • T).xRep 0 ^ 3 + 2 * W.b₂ * (k • T).xRep 0 ^ 2 +
      3 * W.b₄ * (k • T).xRep 0 + W.b₆ =
      2 * (5 * (k • T).xRep 0 ^ 3 + 3 * W.a₄ * (k • T).xRep 0 + 2 * W.a₆) := fun k => by
    simp only [b₂, b₄, b₆, h1, h2, h3]
    ring
  have hb : W.b₂ = 0 := by simp only [b₂, h1, h2]; ring
  have hs : ∑ k ∈ Finset.Ico 1 p, (10 * (k • T).xRep 0 ^ 3 + 2 * W.b₂ * (k • T).xRep 0 ^ 2 +
      3 * W.b₄ * (k • T).xRep 0 + W.b₆) =
      2 * ∑ k ∈ Finset.Ico 1 p,
        (5 * (k • T).xRep 0 ^ 3 + 3 * W.a₄ * (k • T).xRep 0 + 2 * W.a₆) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => e k)
  simp only [quotient_weierstrass_curve, torsion_point_parameter, weierstrass_ab_expression]
  rw [hs, hb]
  ring

private lemma constant_coeff_derivative {K : Type} [CommRing K] (f : K⟦X⟧) :
    PowerSeries.constantCoeff (PowerSeries.derivative (R := K) f) = PowerSeries.coeff 1 f := by
  have h := PowerSeries.coeff_derivative f 0
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
  rw [h]
  simp

private lemma laurent_weierstrass_specialization {K : Type} [Field K] [CharZero K]
    (h_arg_9863 : torsion_product_discriminant_identity) (h_le_7201 : elliptic_series_condition) (h_arg_14578 : elliptic_polynomial_identity)
    (h_arg_10261 : linear_coeffs_zero_of_weierstrass_transform) (h_arg_4315 : weierstrass_cubic_derivative_decomposition) (h_arg_4055 : weierstrass_rat_transform_identity)
    (h_loc_23300 : weierstrass_rational_function_condition) (W : WeierstrassCurve (LaurentSeries K)) (A B : K⟦X⟧) (p : ℕ)
    (T : W.toAffine.Point) (x : ℕ → K⟦X⟧) (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0)
    (hA : W.a₄ = HahnSeries.ofPowerSeries ℤ K A) (hB : W.a₆ = HahnSeries.ofPowerSeries ℤ K B)
    (hp : p.Prime) (five_le_prime_1 : 5 ≤ p) (hT : addOrderOf T = p)
    (hx : ∀ k ∈ Finset.Ico 1 p, (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K (x k))
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (eva_108 : 2 * A * PowerSeries.derivative (R := K) B -
      3 * B * PowerSeries.derivative (R := K) A ≠ 0) :
    (p : K⟦X⟧) * (2 * weierstrass_a_expression A p x * PowerSeries.derivative (R := K) (weierstrass_ab_expression A B p x) -
        3 * weierstrass_ab_expression A B p x * PowerSeries.derivative (R := K) (weierstrass_a_expression A p x)) *
        (4 * A ^ 3 + 27 * B ^ 2) =
      (2 * A * PowerSeries.derivative (R := K) B - 3 * B * PowerSeries.derivative (R := K) A) *
        (4 * weierstrass_a_expression A p x ^ 3 + 27 * weierstrass_ab_expression A B p x ^ 2) := by
  have : CharZero (LaurentSeries K) :=
    charZero_of_injective_algebraMap (algebraMap K (LaurentSeries K)).injective
  have hinj : Function.Injective (HahnSeries.ofPowerSeries ℤ K) :=
    HahnSeries.ofPowerSeries_injective
  have h_lt_382 : (-16 : K⟦X⟧) ≠ 0 := by
    intro h
    have h' := congrArg (PowerSeries.constantCoeff (R := K)) h
    rw [map_neg, map_ofNat, map_zero] at h'
    norm_num at h'
  have h_ne_zero_207 : ∀ f : K⟦X⟧, f ≠ 0 → HahnSeries.ofPowerSeries ℤ K f ≠ 0 := fun f hf h0 =>
    hf (hinj (by rw [h0, map_zero]))
  have h_loc_14770 : W.Δ ≠ 0 := by
    rw [short_curve_discriminant_1 W h1 h2 h3, hA, hB]
    have := h_ne_zero_207 _ (mul_ne_zero h_lt_382 hΔ)
    simpa [map_mul, map_add, map_pow, map_neg, map_ofNat] using this
  have hN := h_le_7201 _ W p T h1 h2 h3 h_loc_14770 hp five_le_prime_1 hT
  rw [hA, hB, rational_condition_congr _ _ p hx] at hN
  have h_loc_22875 := h_arg_14578 K A B p x hN
  rw [map_weierstrass_a_expression, map_weierstrass_ab_expression] at h_loc_22875
  have h_loc_17728 : 4 * HahnSeries.ofPowerSeries ℤ K A ^ 3 +
      27 * HahnSeries.ofPowerSeries ℤ K B ^ 2 ≠ 0 := by
    have := h_ne_zero_207 _ hΔ
    simpa [map_mul, map_add, map_pow, map_ofNat] using this
  have h_loc_21985 : 4 * weierstrass_a_expression (HahnSeries.ofPowerSeries ℤ K A) p
        (fun k => HahnSeries.ofPowerSeries ℤ K (x k)) ^ 3 +
      27 * weierstrass_ab_expression (HahnSeries.ofPowerSeries ℤ K A) (HahnSeries.ofPowerSeries ℤ K B) p
        (fun k => HahnSeries.ofPowerSeries ℤ K (x k)) ^ 2 ≠ 0 := by
    have hq := h_arg_9863 _ W p T h_loc_14770 hp five_le_prime_1 hT
    have h_ne_zero_1121 : (quotient_weierstrass_curve W p T).Δ ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hq
      exact pow_ne_zero p h_loc_14770 hq.symm
    have tangent_size_one_of_height_axioms : (quotient_weierstrass_curve W p T).a₁ = 0 := h1
    have rat_norm_inv_two_le_one : (quotient_weierstrass_curve W p T).a₂ = 0 := h2
    have hq3 : (quotient_weierstrass_curve W p T).a₃ = 0 := h3
    rw [short_curve_discriminant_1 _ tangent_size_one_of_height_axioms rat_norm_inv_two_le_one hq3, quotient_curve_a_four W p T h1 h2 h3,
      quotient_curve_a_six W p T h1 h2 h3, hA, hB, weierstrass_a_expression_congr _ p hx,
      weierstrass_ab_expression_congr _ _ p hx] at h_ne_zero_1121
    intro h0
    apply h_ne_zero_1121
    rw [h0, mul_zero]
  have h_loc_11219 : 2 * HahnSeries.ofPowerSeries ℤ K A *
      HahnSeries.ofPowerSeries ℤ K (PowerSeries.derivative (R := K) B) -
      3 * HahnSeries.ofPowerSeries ℤ K B *
        HahnSeries.ofPowerSeries ℤ K (PowerSeries.derivative (R := K) A) ≠ 0 := by
    have := h_ne_zero_207 _ eva_108
    simpa [map_mul, map_sub, map_ofNat] using this
  have key := rational_condition_of_torsion_sum h_arg_10261 h_arg_4315 h_arg_4055 h_loc_23300 (HahnSeries.ofPowerSeries ℤ K A)
    (HahnSeries.ofPowerSeries ℤ K B) _ _ _ _ p (by omega)
    (fun k => HahnSeries.ofPowerSeries ℤ K (x k)) hN h_loc_22875 h_loc_17728 h_loc_21985 h_loc_11219
  rw [← map_weierstrass_a_expression, ← map_weierstrass_ab_expression] at key
  apply hinj
  simp only [map_mul, map_sub, map_add, map_pow, map_natCast, map_ofNat]
  linear_combination key

theorem curve_polynomial_criterion : weierstrass_series_condition_1 := by
  intro h_arg_10954 h_arg_7275 h_arg_9863 h_le_7201 h_arg_14578 h_arg_10261 h_arg_4315 h_arg_4055 h_loc_23300 K _ _ p j₀ a b l θ T x₁ h_arg_11591 hp five_le_prime_1 h_exists_154 hT hx₁ h_arg_3722
    h_loc_21134 szp_100
  have : CharZero (LaurentSeries K) :=
    charZero_of_injective_algebraMap (algebraMap K (LaurentSeries K)).injective
  have hinj : Function.Injective (HahnSeries.ofPowerSeries ℤ K) :=
    HahnSeries.ofPowerSeries_injective
  choose! x hx using szp_100
  have hx' : ∀ k ∈ Finset.Ico 1 p, (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K (x k) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    exact hx k (by omega) hk.2
  obtain ⟨T₀, hT₀, h_loc_10644⟩ := h_arg_10954 K j₀ p T x₁ hp five_le_prime_1 hT hx₁
  have hc : ∀ k ∈ Finset.Ico 1 p, PowerSeries.constantCoeff (x k) = (k • T₀).xRep 0 := by
    intro k hk
    have hk' := Finset.mem_Ico.mp hk
    obtain ⟨y, hy, hy0⟩ := h_loc_10644 k (by omega) hk'.2
    rw [hinj ((hx' k hk).symm.trans hy), hy0]
  have hp1 : 1 < p := hp.one_lt
  have h_lt_165 : 0 < l % p := by
    rcases Nat.eq_zero_or_pos (l % p) with h0 | h0
    · exfalso
      have hdl : (p : ℤ) ∣ (l : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero h0)
      have h1 : (p : ℤ) ∣ 1 := by
        rcases h_exists_154.1 with ⟨_, _, _, hd⟩ | ⟨_, _, _, hd⟩
        · exact (Int.dvd_add_right (dvd_pow hdl two_ne_zero)).mp hd
        · exact (Int.dvd_add_right (dvd_add (dvd_pow hdl two_ne_zero) hdl)).mp hd
      have := Int.eq_one_of_dvd_one (by positivity) h1
      omega
    · exact h0
  have hlt : l % p < p := Nat.mod_lt l hp.pos
  have hxl : h_arg_11591 = x (l % p) := by
    apply hinj
    rw [← h_arg_3722, ← hx' (l % p) (Finset.mem_Ico.mpr ⟨h_lt_165, hlt⟩)]
    rw [← hT, mod_addOrderOf_nsmul]
  have hx1 : x₁ = x 1 := by
    apply hinj
    rw [← hx₁, ← hx' 1 (Finset.mem_Ico.mpr ⟨le_rfl, hp1⟩), one_nsmul]
  have hl : (l • T₀).xRep 0 = weierstrass_coordinate_1 j₀ θ (T₀.xRep 0) := by
    have e1 := hc (l % p) (Finset.mem_Ico.mpr ⟨h_lt_165, hlt⟩)
    have e2 := hc 1 (Finset.mem_Ico.mpr ⟨le_rfl, hp1⟩)
    rw [← hxl] at e1
    rw [← hx1, one_nsmul] at e2
    rw [← hT₀, mod_addOrderOf_nsmul] at e1
    rw [← e1, ← e2]
    exact h_loc_21134
  obtain ⟨θ', h_mem_2233⟩ := h_arg_7275 K p j₀ a b l θ T₀ hp five_le_prime_1 h_exists_154 hT₀ hl
  rcases h_exists_154.1 with ⟨hj, hθ, hab, _⟩ | ⟨hj, hθ, hab, _⟩
  · subst hj
    have h_loc_8751 : θ' ^ 2 + 1 = 0 ∧ (quotient_weierstrass_curve (weierstrass_curve_of_j_parameter 1728 (0 : K)) p T₀).c₄ =
        ((a : K) + b * θ') ^ 4 * 1296 ∧ (quotient_weierstrass_curve (weierstrass_curve_of_j_parameter 1728 (0 : K)) p T₀).c₆ = 0 := by
      rcases h_mem_2233 with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · norm_num at h
    obtain ⟨h_loc_10794, hlo_110, h_loc_21023⟩ := h_loc_8751
    have h1 : (laurent_curve K 1728).a₁ = 0 := by simp [laurent_curve, weierstrass_curve_of_j_parameter]
    have h2 : (laurent_curve K 1728).a₂ = 0 := by simp [laurent_curve, weierstrass_curve_of_j_parameter]
    have h3 : (laurent_curve K 1728).a₃ = 0 := by simp [laurent_curve, weierstrass_curve_of_j_parameter]
    have hA : (laurent_curve K 1728).a₄ =
        HahnSeries.ofPowerSeries ℤ K (PowerSeries.C (-27 : K)) := by
      rw [HahnSeries.ofPowerSeries_C, map_neg, map_ofNat]
      simp [laurent_curve, weierstrass_curve_of_j_parameter]
    have hB : (laurent_curve K 1728).a₆ =
        HahnSeries.ofPowerSeries ℤ K (PowerSeries.C (-54 : K) * PowerSeries.X) := by
      rw [map_mul, HahnSeries.ofPowerSeries_X, HahnSeries.ofPowerSeries_C, map_neg, map_ofNat]
      simp [laurent_curve, weierstrass_curve_of_j_parameter]
    have h_le_1245 : PowerSeries.derivative (R := K) (PowerSeries.C (-27 : K)) = 0 :=
      PowerSeries.derivative_C
    have h_loc_15222 : PowerSeries.derivative (R := K) (PowerSeries.C (-54 : K) * PowerSeries.X) =
        PowerSeries.C (-54 : K) := by
      rw [Derivation.leibniz, PowerSeries.derivative_C]
      simp [PowerSeries.derivative_X]
    have h_le_6942 : 4 * PowerSeries.C (-27 : K) ^ 3 + 27 * (PowerSeries.C (-54 : K) * PowerSeries.X) ^ 2
        ≠ 0 := by
      intro h
      have h' := congrArg (PowerSeries.constantCoeff (R := K)) h
      simp only [map_add, map_mul, map_pow, map_ofNat, map_zero,
        PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X] at h'
      norm_num at h'
    have h_loc_23517 : 2 * PowerSeries.C (-27 : K) *
        PowerSeries.derivative (R := K) (PowerSeries.C (-54 : K) * PowerSeries.X) -
        3 * (PowerSeries.C (-54 : K) * PowerSeries.X) *
          PowerSeries.derivative (R := K) (PowerSeries.C (-27 : K)) ≠ 0 := by
      rw [h_le_1245, h_loc_15222]
      intro h
      have h' := congrArg (PowerSeries.constantCoeff (R := K)) h
      simp only [map_mul, map_sub, map_ofNat, map_zero,
        PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X] at h'
      norm_num at h'
    have field_absolute_value := laurent_weierstrass_specialization h_arg_9863 h_le_7201 h_arg_14578 h_arg_10261 h_arg_4315 h_arg_4055 h_loc_23300 (laurent_curve K 1728)
      _ _ p T x h1 h2 h3 hA hB hp five_le_prime_1 hT hx' h_le_6942 h_loc_23517
    rw [h_le_1245, h_loc_15222] at field_absolute_value
    have sublattice_degree_inequalities := congrArg (PowerSeries.constantCoeff (R := K)) field_absolute_value
    simp only [map_mul, map_sub, map_add, map_pow, map_natCast, map_ofNat, map_zero,
      constant_coeff_derivative, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X] at sublattice_degree_inequalities
    set le_one_sub_inv_mul := PowerSeries.constantCoeff (R := K) (weierstrass_a_expression (PowerSeries.C (-27 : K)) p x) with h_arg_6726
    set polynomial_matrix_data_1 := PowerSeries.constantCoeff (R := K)
      (weierstrass_ab_expression (PowerSeries.C (-27 : K)) (PowerSeries.C (-54 : K) * PowerSeries.X) p x) with h_arg_3614
    have bracket_quadratic_form_le : (quotient_weierstrass_curve (weierstrass_curve_of_j_parameter 1728 (0 : K)) p T₀).a₁ = 0 := by
      simp [quotient_weierstrass_curve, weierstrass_curve_of_j_parameter]
    have definable_formula_exists_arrays : (quotient_weierstrass_curve (weierstrass_curve_of_j_parameter 1728 (0 : K)) p T₀).a₂ = 0 := by
      simp [quotient_weierstrass_curve, weierstrass_curve_of_j_parameter]
    have eva_104 : (quotient_weierstrass_curve (weierstrass_curve_of_j_parameter 1728 (0 : K)) p T₀).a₃ = 0 := by
      simp [quotient_weierstrass_curve, weierstrass_curve_of_j_parameter]
    have h_loc_12875 : le_one_sub_inv_mul = (quotient_weierstrass_curve (weierstrass_curve_of_j_parameter 1728 (0 : K)) p T₀).a₄ := by
      rw [h_arg_6726, map_weierstrass_a_expression (PowerSeries.constantCoeff (R := K)), weierstrass_a_expression_congr _ p hc,
        quotient_curve_a_four _ p T₀ (by simp [weierstrass_curve_of_j_parameter]) (by simp [weierstrass_curve_of_j_parameter])
          (by simp [weierstrass_curve_of_j_parameter])]
      simp [weierstrass_curve_of_j_parameter]
    have h_loc_24391 : polynomial_matrix_data_1 = (quotient_weierstrass_curve (weierstrass_curve_of_j_parameter 1728 (0 : K)) p T₀).a₆ := by
      rw [h_arg_3614, map_weierstrass_ab_expression (PowerSeries.constantCoeff (R := K)), weierstrass_ab_expression_congr _ _ p hc,
        quotient_curve_a_six _ p T₀ (by simp [weierstrass_curve_of_j_parameter]) (by simp [weierstrass_curve_of_j_parameter])
          (by simp [weierstrass_curve_of_j_parameter])]
      simp [weierstrass_curve_of_j_parameter]
    have hκ : (a : K) + b * θ' ≠ 0 := by
      intro h0
      have e : ((p : ℤ) : K) = 0 := by
        rw [← hab]
        push_cast
        have ha : (a : K) = -(b * θ') := by linear_combination h0
        rw [ha]
        linear_combination (b : K) ^ 2 * h_loc_10794
      exact (Nat.cast_ne_zero.mpr hp.ne_zero) (by exact_mod_cast e)
    have ha4 : -48 * le_one_sub_inv_mul = ((a : K) + b * θ') ^ 4 * 1296 := by
      rw [h_loc_12875, ← short_curve_c_four _ bracket_quadratic_form_le definable_formula_exists_arrays eva_104]
      exact hlo_110
    have h_ne_zero_687 : le_one_sub_inv_mul ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at ha4
      exact pow_ne_zero 4 hκ (by linear_combination -ha4 / 1296)
    have h_loc_13604 : polynomial_matrix_data_1 = 0 := by
      have e : -864 * polynomial_matrix_data_1 = 0 := by rw [h_loc_24391, ← short_curve_c_six _ bracket_quadratic_form_le definable_formula_exists_arrays eva_104]; exact h_loc_21023
      linear_combination -e / 864
    rw [h_loc_13604] at sublattice_degree_inequalities
    refine ⟨PowerSeries.C (-48 : K) * weierstrass_a_expression (PowerSeries.C (-27 : K)) p x,
      PowerSeries.C (-864 : K) *
        weierstrass_ab_expression (PowerSeries.C (-27 : K)) (PowerSeries.C (-54 : K) * PowerSeries.X) p x,
      ?_, ?_, fun _ => ?_, fun h => by norm_num at h⟩
    · rw [short_curve_c_four (quotient_weierstrass_curve _ p T) h1 h2 h3, quotient_curve_a_four _ p T h1 h2 h3, hA,
        weierstrass_a_expression_congr _ p hx',
        ← map_weierstrass_a_expression, map_mul, HahnSeries.ofPowerSeries_C]
      congr 1
      rw [map_neg, map_ofNat]
    · rw [short_curve_c_six (quotient_weierstrass_curve _ p T) h1 h2 h3, quotient_curve_a_six _ p T h1 h2 h3, hA, hB,
        weierstrass_ab_expression_congr _ _ p hx', ← map_weierstrass_ab_expression, map_mul, HahnSeries.ofPowerSeries_C]
      congr 1
      rw [map_neg, map_ofNat]
    · rw [PowerSeries.coeff_C_mul, map_mul, PowerSeries.constantCoeff_C, ← h_arg_6726]
      apply mul_left_cancel₀ h_ne_zero_687
      linear_combination 9216 * sublattice_degree_inequalities
  · subst hj
    have h_loc_8751 : θ' ^ 2 + θ' + 1 = 0 ∧ (quotient_weierstrass_curve (weierstrass_curve_of_j_parameter 0 (0 : K)) p T₀).c₄ = 0 ∧
        (quotient_weierstrass_curve (weierstrass_curve_of_j_parameter 0 (0 : K)) p T₀).c₆ = ((a : K) + b * θ') ^ 6 * 46656 := by
      rcases h_mem_2233 with ⟨h, _⟩ | ⟨_, h⟩
      · norm_num at h
      · exact h
    obtain ⟨h_loc_10794, hlo_110, h_loc_21023⟩ := h_loc_8751
    have h1 : (laurent_curve K 0).a₁ = 0 := by simp [laurent_curve, weierstrass_curve_of_j_parameter]
    have h2 : (laurent_curve K 0).a₂ = 0 := by simp [laurent_curve, weierstrass_curve_of_j_parameter]
    have h3 : (laurent_curve K 0).a₃ = 0 := by simp [laurent_curve, weierstrass_curve_of_j_parameter]
    have hA : (laurent_curve K 0).a₄ =
        HahnSeries.ofPowerSeries ℤ K (PowerSeries.C (-27 : K) * PowerSeries.X) := by
      rw [map_mul, HahnSeries.ofPowerSeries_X, HahnSeries.ofPowerSeries_C, map_neg, map_ofNat]
      simp [laurent_curve, weierstrass_curve_of_j_parameter]
    have hB : (laurent_curve K 0).a₆ =
        HahnSeries.ofPowerSeries ℤ K (PowerSeries.C (-54 : K)) := by
      rw [HahnSeries.ofPowerSeries_C, map_neg, map_ofNat]
      simp [laurent_curve, weierstrass_curve_of_j_parameter]
    have h_le_1245 : PowerSeries.derivative (R := K) (PowerSeries.C (-27 : K) * PowerSeries.X) =
        PowerSeries.C (-27 : K) := by
      rw [Derivation.leibniz, PowerSeries.derivative_C]
      simp [PowerSeries.derivative_X]
    have h_loc_15222 : PowerSeries.derivative (R := K) (PowerSeries.C (-54 : K)) = 0 :=
      PowerSeries.derivative_C
    have h_le_6942 : 4 * (PowerSeries.C (-27 : K) * PowerSeries.X) ^ 3 + 27 * PowerSeries.C (-54 : K) ^ 2
        ≠ 0 := by
      intro h
      have h' := congrArg (PowerSeries.constantCoeff (R := K)) h
      simp only [map_add, map_mul, map_pow, map_ofNat, map_zero,
        PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X] at h'
      norm_num at h'
    have h_loc_23517 : 2 * (PowerSeries.C (-27 : K) * PowerSeries.X) *
        PowerSeries.derivative (R := K) (PowerSeries.C (-54 : K)) -
        3 * PowerSeries.C (-54 : K) *
          PowerSeries.derivative (R := K) (PowerSeries.C (-27 : K) * PowerSeries.X) ≠ 0 := by
      rw [h_le_1245, h_loc_15222]
      intro h
      have h' := congrArg (PowerSeries.constantCoeff (R := K)) h
      simp only [map_mul, map_sub, map_ofNat, map_zero,
        PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X] at h'
      norm_num at h'
    have field_absolute_value := laurent_weierstrass_specialization h_arg_9863 h_le_7201 h_arg_14578 h_arg_10261 h_arg_4315 h_arg_4055 h_loc_23300 (laurent_curve K 0)
      _ _ p T x h1 h2 h3 hA hB hp five_le_prime_1 hT hx' h_le_6942 h_loc_23517
    rw [h_le_1245, h_loc_15222] at field_absolute_value
    have sublattice_degree_inequalities := congrArg (PowerSeries.constantCoeff (R := K)) field_absolute_value
    simp only [map_mul, map_sub, map_add, map_pow, map_natCast, map_ofNat, map_zero,
      constant_coeff_derivative, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X] at sublattice_degree_inequalities
    set le_one_sub_inv_mul := PowerSeries.constantCoeff (R := K)
      (weierstrass_a_expression (PowerSeries.C (-27 : K) * PowerSeries.X) p x) with h_arg_6726
    set polynomial_matrix_data_1 := PowerSeries.constantCoeff (R := K)
      (weierstrass_ab_expression (PowerSeries.C (-27 : K) * PowerSeries.X) (PowerSeries.C (-54 : K)) p x) with h_arg_3614
    have bracket_quadratic_form_le : (quotient_weierstrass_curve (weierstrass_curve_of_j_parameter 0 (0 : K)) p T₀).a₁ = 0 := by
      simp [quotient_weierstrass_curve, weierstrass_curve_of_j_parameter]
    have definable_formula_exists_arrays : (quotient_weierstrass_curve (weierstrass_curve_of_j_parameter 0 (0 : K)) p T₀).a₂ = 0 := by
      simp [quotient_weierstrass_curve, weierstrass_curve_of_j_parameter]
    have eva_104 : (quotient_weierstrass_curve (weierstrass_curve_of_j_parameter 0 (0 : K)) p T₀).a₃ = 0 := by
      simp [quotient_weierstrass_curve, weierstrass_curve_of_j_parameter]
    have h_loc_12875 : le_one_sub_inv_mul = (quotient_weierstrass_curve (weierstrass_curve_of_j_parameter 0 (0 : K)) p T₀).a₄ := by
      rw [h_arg_6726, map_weierstrass_a_expression (PowerSeries.constantCoeff (R := K)), weierstrass_a_expression_congr _ p hc,
        quotient_curve_a_four _ p T₀ (by simp [weierstrass_curve_of_j_parameter]) (by simp [weierstrass_curve_of_j_parameter])
          (by simp [weierstrass_curve_of_j_parameter])]
      simp [weierstrass_curve_of_j_parameter]
    have h_loc_24391 : polynomial_matrix_data_1 = (quotient_weierstrass_curve (weierstrass_curve_of_j_parameter 0 (0 : K)) p T₀).a₆ := by
      rw [h_arg_3614, map_weierstrass_ab_expression (PowerSeries.constantCoeff (R := K)), weierstrass_ab_expression_congr _ _ p hc,
        quotient_curve_a_six _ p T₀ (by simp [weierstrass_curve_of_j_parameter]) (by simp [weierstrass_curve_of_j_parameter])
          (by simp [weierstrass_curve_of_j_parameter])]
      simp [weierstrass_curve_of_j_parameter]
    have hκ : (a : K) + b * θ' ≠ 0 := by
      intro h0
      have e : ((p : ℤ) : K) = 0 := by
        rw [← hab]
        push_cast
        have ha : (a : K) = -(b * θ') := by linear_combination h0
        rw [ha]
        linear_combination (b : K) ^ 2 * h_loc_10794
      exact (Nat.cast_ne_zero.mpr hp.ne_zero) (by exact_mod_cast e)
    have h_loc_13604 : -864 * polynomial_matrix_data_1 = ((a : K) + b * θ') ^ 6 * 46656 := by
      rw [h_loc_24391, ← short_curve_c_six _ bracket_quadratic_form_le definable_formula_exists_arrays eva_104]
      exact h_loc_21023
    have h_ne_zero_513 : polynomial_matrix_data_1 ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at h_loc_13604
      exact pow_ne_zero 6 hκ (by linear_combination -h_loc_13604 / 46656)
    have ha4 : le_one_sub_inv_mul = 0 := by
      have e : -48 * le_one_sub_inv_mul = 0 := by rw [h_loc_12875, ← short_curve_c_four _ bracket_quadratic_form_le definable_formula_exists_arrays eva_104]; exact hlo_110
      linear_combination -e / 48
    rw [ha4] at sublattice_degree_inequalities
    refine ⟨PowerSeries.C (-48 : K) * weierstrass_a_expression (PowerSeries.C (-27 : K) * PowerSeries.X) p x,
      PowerSeries.C (-864 : K) *
        weierstrass_ab_expression (PowerSeries.C (-27 : K) * PowerSeries.X) (PowerSeries.C (-54 : K)) p x,
      ?_, ?_, fun h => by norm_num at h, fun _ => ?_⟩
    · rw [short_curve_c_four (quotient_weierstrass_curve _ p T) h1 h2 h3, quotient_curve_a_four _ p T h1 h2 h3, hA,
        weierstrass_a_expression_congr _ p hx', ← map_weierstrass_a_expression, map_mul, HahnSeries.ofPowerSeries_C]
      congr 1
      rw [map_neg, map_ofNat]
    · rw [short_curve_c_six (quotient_weierstrass_curve _ p T) h1 h2 h3, quotient_curve_a_six _ p T h1 h2 h3, hA, hB,
        weierstrass_ab_expression_congr _ _ p hx', ← map_weierstrass_ab_expression, map_mul, HahnSeries.ofPowerSeries_C]
      congr 1
      rw [map_neg, map_ofNat]
    · rw [PowerSeries.coeff_C_mul, map_mul, PowerSeries.constantCoeff_C, ← h_arg_3614]
      apply mul_left_cancel₀ h_ne_zero_513
      linear_combination (256 / 27) * sublattice_degree_inequalities


end Corollaries_1
