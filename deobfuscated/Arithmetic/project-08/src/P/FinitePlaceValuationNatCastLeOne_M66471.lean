module

public import P.FinitePlaceValuationNatCastLeOne_M90613

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField PowerSeries WeierstrassCurve
open scoped Classical


private theorem le_of_pow_le_pow_1 {x y : WithZero (Multiplicative ℤ)} {r : ℕ} (hr : r ≠ 0)
    (h : x ^ r ≤ y ^ r) : x ≤ y := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact zero_le
  rcases eq_or_ne y 0 with rfl | hy
  · rw [zero_pow hr] at h
    exact absurd (le_zero_iff.mp h) (pow_ne_zero _ hx)
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_pow, ← WithZero.coe_pow, WithZero.coe_le_coe] at h
  exact WithZero.coe_le_coe.mpr ((pow_le_pow_iff_left hr).mp h)

private theorem right_eq_one_of_mul_eq_one {a b : WithZero (Multiplicative ℤ)} (ha : a ≤ 1)
    (hb : b ≤ 1) (h : a * b = 1) : a = 1 ∧ b = 1 := by
  refine ⟨le_antisymm ha ?_, le_antisymm hb ?_⟩
  · calc (1 : WithZero (Multiplicative ℤ)) = a * b := h.symm
      _ ≤ a * 1 := by gcongr
      _ = a := mul_one a
  · calc (1 : WithZero (Multiplicative ℤ)) = a * b := h.symm
      _ ≤ 1 * b := by gcongr
      _ = b := one_mul b

private theorem factorial_multiple_pow_ne_zero (K : Type) [Field K] [CharZero K] (n : ℕ) :
    (((6 * (3 * n + 1).factorial : ℕ) : K)) ^ (100 * n) ≠ 0 :=
  pow_ne_zero _ (Nat.cast_ne_zero.mpr (by positivity))

private theorem orbit_series_descent (h_arg_7081 : matrix_orbit_elliptic_reduction_condition) {L L' : Type} [Field L] [Field L']
    [CharZero L] [CharZero L'] [Algebra L L'] (j₀ : ℤ) (hj : j₀ = 0 ∨ j₀ = 1728) (u : L)
    (hu : u ≠ 0) (φ' : L'⟦X⟧) (h' : matrix_orbit_condition (j₀ : L') (algebraMap L L' u) φ') :
    ∃ φ : L⟦X⟧, matrix_orbit_condition (j₀ : L) u φ ∧ PowerSeries.map (algebraMap L L') φ = φ' := by
  obtain ⟨P, -, hP⟩ := h_arg_7081 j₀ hj
  set φ : L⟦X⟧ := PowerSeries.mk fun n =>
    Polynomial.aeval u (P n) / (((6 * (3 * n + 1).factorial : ℕ) : L)) ^ (100 * n) with hφ
  refine ⟨φ, (hP L u φ hu).mpr fun n => ?_, ?_⟩
  · rw [hφ, coeff_mk, mul_div_cancel₀ _ (factorial_multiple_pow_ne_zero L n)]
  · ext n
    have hn := (hP L' (algebraMap L L' u) φ'
      ((map_ne_zero (algebraMap L L')).mpr hu)).mp h' n
    rw [coeff_map, hφ, coeff_mk, map_div₀, map_pow, map_natCast,
      ← Polynomial.aeval_algebraMap_apply, ← hn, mul_div_cancel_left₀ _ (factorial_multiple_pow_ne_zero L' n)]


private theorem prime_j_parameter_descent {L L' : Type} [Field L] [Field L'] [CharZero L] [Algebra L L']
    (p : ℕ) (hp : p ≠ 0) (j₀ : ℤ) {ξ : L} (hξ : IsPrimitiveRoot ξ 12) {u' : L'}
    (h : prime_j_condition p j₀ u') :
    ∃ u : L, prime_j_condition p j₀ u ∧ algebraMap L L' u = u' ∧ u ≠ 0 := by
  have hpL : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have abv_100 : ξ ^ 6 = -1 :=
    (hξ.pow_of_dvd (by norm_num : 6 ≠ 0) (by norm_num : 6 ∣ 12)).eq_neg_one_of_two_right
  have hω : (ξ ^ 4) ^ 2 + ξ ^ 4 + 1 = 0 := by
    have h3 := hξ.pow_of_dvd (by norm_num : 4 ≠ 0) (by norm_num : 4 ∣ 12)
    have hs := h3.geom_sum_eq_zero (by norm_num : 1 < 12 / 4)
    norm_num [Finset.sum_range_succ] at hs
    linear_combination hs
  obtain ⟨a, b, θ', h1 | h2⟩ := h
  · obtain ⟨rfl, hθ, hab, hu⟩ := h1
    have scaled_root_bound : (θ' - algebraMap L L' (ξ ^ 3)) * (θ' + algebraMap L L' (ξ ^ 3)) = 0 := by
      have : algebraMap L L' (ξ ^ 3) ^ 2 = -1 := by
        rw [← map_pow, ← pow_mul, abv_100, map_neg, map_one]
      linear_combination hθ - this
    obtain ⟨θ, h_mem_679, h_arg_1898⟩ : ∃ θ : L, θ ^ 2 + 1 = 0 ∧ algebraMap L L' θ = θ' := by
      rcases mul_eq_zero.mp scaled_root_bound with h | h
      · exact ⟨ξ ^ 3, by rw [← pow_mul, abv_100]; ring, (sub_eq_zero.mp h).symm⟩
      · refine ⟨-ξ ^ 3, by rw [neg_sq, ← pow_mul, abv_100]; ring, ?_⟩
        rw [map_neg]; linear_combination -h
    have h_loc_13733 : (a : L) ^ 2 + (b : L) ^ 2 = p := by exact_mod_cast congrArg (Int.cast (R := L)) hab
    have eva_108 : (a : L) + b * θ ≠ 0 := by
      intro h0
      apply hpL
      rw [← h_loc_13733]
      linear_combination ((a : L) - b * θ) * h0 + (b : L) ^ 2 * h_mem_679
    refine ⟨((a : L) + b * θ) ^ 4 / (p : L) ^ 2, ⟨a, b, θ, Or.inl ⟨rfl, h_mem_679, hab, ?_⟩⟩, ?_, ?_⟩
    · rw [div_mul_cancel₀ _ (pow_ne_zero _ hpL)]
    · have h_loc_23360 : (p : L') ≠ 0 := by
        rw [← map_natCast (algebraMap L L')]; exact (map_ne_zero _).mpr hpL
      rw [map_div₀, map_pow, map_pow, map_natCast, map_add, map_mul, map_intCast, map_intCast,
        h_arg_1898, ← hu, mul_div_cancel_right₀ _ (pow_ne_zero _ h_loc_23360)]
    · exact div_ne_zero (pow_ne_zero _ eva_108) (pow_ne_zero _ hpL)
  · obtain ⟨rfl, hθ, hab, hu⟩ := h2
    have scaled_root_bound : (θ' - algebraMap L L' (ξ ^ 4)) * (θ' - algebraMap L L' ((ξ ^ 4) ^ 2)) = 0 := by
      have e1 : algebraMap L L' (ξ ^ 4) + algebraMap L L' ((ξ ^ 4) ^ 2) = -1 := by
        rw [← map_add, show ξ ^ 4 + (ξ ^ 4) ^ 2 = -1 by linear_combination hω, map_neg, map_one]
      have e2 : algebraMap L L' (ξ ^ 4) * algebraMap L L' ((ξ ^ 4) ^ 2) = 1 := by
        rw [← map_mul, show ξ ^ 4 * (ξ ^ 4) ^ 2 = 1 by
          rw [← pow_succ', ← pow_mul]; exact hξ.pow_eq_one, map_one]
      linear_combination hθ - θ' * e1 + e2
    obtain ⟨θ, h_mem_679, h_arg_1898⟩ : ∃ θ : L, θ ^ 2 + θ + 1 = 0 ∧ algebraMap L L' θ = θ' := by
      rcases mul_eq_zero.mp scaled_root_bound with h | h
      · exact ⟨ξ ^ 4, hω, (sub_eq_zero.mp h).symm⟩
      · refine ⟨(ξ ^ 4) ^ 2, ?_, (sub_eq_zero.mp h).symm⟩
        linear_combination ((ξ ^ 4) ^ 2 - ξ ^ 4 + 1) * hω
    have h_loc_13733 : (a : L) ^ 2 - a * b + (b : L) ^ 2 = p := by
      exact_mod_cast congrArg (Int.cast (R := L)) hab
    have eva_108 : (a : L) + b * θ ≠ 0 := by
      intro h0
      apply hpL
      rw [← h_loc_13733]
      linear_combination ((a : L) - b - b * θ) * h0 + (b : L) ^ 2 * h_mem_679
    refine ⟨((a : L) + b * θ) ^ 6 / (p : L) ^ 3, ⟨a, b, θ, Or.inr ⟨rfl, h_mem_679, hab, ?_⟩⟩, ?_, ?_⟩
    · rw [div_mul_cancel₀ _ (pow_ne_zero _ hpL)]
    · have h_loc_23360 : (p : L') ≠ 0 := by
        rw [← map_natCast (algebraMap L L')]; exact (map_ne_zero _).mpr hpL
      rw [map_div₀, map_pow, map_pow, map_natCast, map_add, map_mul, map_intCast, map_intCast,
        h_arg_1898, ← hu, mul_div_cancel_right₀ _ (pow_ne_zero _ h_loc_23360)]
    · exact div_ne_zero (pow_ne_zero _ eva_108) (pow_ne_zero _ hpL)


private theorem affine_point_map_base_change {K K' : Type} [Field K] [Field K'] [Algebra K K']
    (W : WeierstrassCurve K) (P : (W.baseChange K).toAffine.Point) :
    (Affine.Point.map (W' := W) (Algebra.ofId K K') P).xRep 0 = algebraMap K K' (P.xRep 0) := by
  cases P with
  | zero => exact (map_one (algebraMap K K')).symm
  | some x y h => simp [Affine.Point.map_some]

private theorem weierstrass_point_value_base_change {K K' : Type} [Field K] [Field K'] [Algebra K K']
    (W : WeierstrassCurve K) (p : ℕ) (T : (W.baseChange K).toAffine.Point) :
    weierstrass_point_value (W.baseChange K') p (Affine.Point.map (W' := W) (Algebra.ofId K K') T) =
      algebraMap K K' (weierstrass_point_value (W.baseChange K) p T) := by
  have hx : ∀ k : ℕ, (k • Affine.Point.map (W' := W) (Algebra.ofId K K') T).xRep 0 =
      algebraMap K K' ((k • T).xRep 0) := fun k => by
    rw [← map_nsmul, affine_point_map_base_change]
  simp only [weierstrass_point_value, torsion_point_invariant, twoCubic_1, hx]
  simp [WeierstrassCurve.baseChange, map_sum, map_prod, map_ofNat]

private theorem j_invariant_base_change {K K' : Type} [Field K] [Field K'] [Algebra K K']
    (W : WeierstrassCurve K) : jInv_1 (W.baseChange K') = algebraMap K K' (jInv_1 W) := by
  simp [jInv_1, WeierstrassCurve.baseChange]

private theorem j_invariant_variable_change {K : Type} [Field K] (W : WeierstrassCurve K)
    (C : VariableChange K) : jInv_1 (C • W) = jInv_1 W := by
  simp only [jInv_1, variableChange_c₄, variableChange_Δ]
  rcases eq_or_ne W.Δ 0 with h | h
  · simp [h]
  · field_simp


private theorem finite_place_valuation_nat_cast_le_one {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (n : ℕ) : w.valuation L (n : L) ≤ 1 := by
  rw [← map_natCast (algebraMap (𝓞 L) L) n]
  exact w.valuation_le_one _

private theorem valuation_units_of_six_unit {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (abv_100 : w.valuation L 6 = 1) :
    w.valuation L 2 = 1 ∧ w.valuation L 3 = 1 ∧ w.valuation L 1728 = 1 := by
  have h2 := finite_place_valuation_nat_cast_le_one w 2
  have h3 := finite_place_valuation_nat_cast_le_one w 3
  push_cast at h2 h3
  obtain ⟨e2, spe_100⟩ := right_eq_one_of_mul_eq_one h2 h3 (by
    rw [← map_mul, show (2 : L) * 3 = 6 by norm_num, abv_100])
  refine ⟨e2, spe_100, ?_⟩
  rw [show (1728 : L) = 2 ^ 6 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, e2, spe_100]
  simp

private theorem valuation_six_and_prime_eq_one {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (p : ℕ) (h : w.valuation L (6 * p : L) = 1) :
    w.valuation L 6 = 1 ∧ w.valuation L (p : L) = 1 := by
  have abv_100 := finite_place_valuation_nat_cast_le_one w 6
  push_cast at abv_100
  exact right_eq_one_of_mul_eq_one abv_100 (finite_place_valuation_nat_cast_le_one w p) (by rw [← map_mul, h])


private theorem exists_special_curve_automorphism (h_subset_27 : serre_uniformity_statement) {L : Type} [Field L] (j₀ : ℤ)
    (θ : L) (hθ : j₀ = 1728 ∧ θ ^ 2 + 1 = 0 ∨ j₀ = 0 ∧ θ ^ 2 + θ + 1 = 0) :
    ∃ e : (weierstrass_curve_of_j_parameter j₀ (0 : L)).toAffine.Point ≃+ (weierstrass_curve_of_j_parameter j₀ (0 : L)).toAffine.Point,
      ∀ P, P ≠ 0 → (e P).xRep 0 = weierstrass_coordinate_1 j₀ θ (P.xRep 0) := by
  rcases hθ with ⟨rfl, hθ⟩ | ⟨rfl, hθ⟩
  · have h_ne_zero_1249 : θ ≠ 0 := by rintro rfl; norm_num at hθ
    let C : VariableChange L    := ⟨Units.mk0 θ h_ne_zero_1249, 0, 0, 0⟩
    have hC : C • weierstrass_curve_of_j_parameter       1728 (0 : L) = weierstrass_curve_of_j_parameter 1728 (0 : L) := by
      have h4 : θ ^ 4 = 1 :=    by linear_combination (θ ^ 2 - 1) * hθ
      ext <;> simp [C, weierstrass_curve_of_j_parameter, variableChange_a₁, variableChange_a₂, variableChange_a₃,
        variableChange_a₄, variableChange_a₆]
      field_simp
      linear_combination -27    * h4
    have key := h_subset_27 L (weierstrass_curve_of_j_parameter 1728 (0 : L)) C
    rw [hC] at key
    obtain ⟨e, he⟩ := key
    refine ⟨e, fun P hP => ?_⟩
    rw [he P hP]
    simp only [C, weierstrass_coordinate_1,      ↓reduceIte, Units.val_mk0, add_zero]
    linear_combination P.xRep   0 * hθ
  · have h_loc_7856 : θ ^ 3 = 1 := by linear_combination (θ - 1) * hθ
    have h_ne_zero_1249 : θ ^ 2 ≠ 0 := by
      intro h; rw [show θ ^ 3 =     θ ^ 2 * θ by ring, h, zero_mul] at h_loc_7856; exact zero_ne_one h_loc_7856
    let C : VariableChange L :=     ⟨Units.mk0 (θ ^ 2) h_ne_zero_1249, 0, 0, 0⟩
    have hC : C • weierstrass_curve_of_j_parameter 0 (0      : L) = weierstrass_curve_of_j_parameter 0 (0 : L) := by
      have h12 : (θ ^ 2) ^ 6 = 1    := by
        rw [← pow_mul, show 2 *     6 = 3 * 4 by norm_num, pow_mul, h_loc_7856, one_pow]
      ext <;> simp [C, weierstrass_curve_of_j_parameter,     variableChange_a₁, variableChange_a₂, variableChange_a₃,
        variableChange_a₄, variableChange_a₆]
      have h_loc_17291 : θ ^ 12 = 1 :=  by rw [show 12 = 3 * 4 by norm_num, pow_mul, h_loc_7856, one_pow]
      have hinv : θ⁻¹ ^ 12 = 1 :=   by rw [inv_pow, h_loc_17291, inv_one]
      linear_combination 54 * hinv
    have key := h_subset_27 L (weierstrass_curve_of_j_parameter  0 (0 : L)) C
    rw [hC] at key
    obtain ⟨e, he⟩ := key
    refine ⟨e, fun P hP => ?_⟩
    rw [he P hP]
    simp only [C, weierstrass_coordinate_1, Units.val_mk0, add_zero]
    norm_num
    left
    linear_combination θ * h_loc_7856

private def weierstrass_unit_condition : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (j₀ a b : ℤ) (l : ℕ)
    (θ t₀ : L) (p : ℕ) (s : Finset (weierstrass_curve_of_j_parameter j₀ (0 : L)).toAffine.Point)
    (T : (weierstrass_curve_of_j_parameter j₀ t₀).toAffine.Point), p.Prime → 5 ≤ p → weierstrass_parameter_condition p j₀ a b l θ →
    w.valuation L (6 * p : L) = 1 → w.valuation L t₀ < 1 → s.card = p ^ 2 →
    (∀ Q ∈ s, p • Q = 0) → addOrderOf T = p →
    w.valuation L ((l • T).xRep 0 - weierstrass_coordinate_1 j₀ θ (T.xRep 0)) < 1 →
      ∃ (u : L) (φ : L⟦X⟧), prime_j_condition p j₀ u ∧ matrix_orbit_condition (j₀ : L) u φ ∧
        w.valuation L (jInv_1 (weierstrass_curve_of_j_parameter j₀ t₀) - j₀) < 1 ∧ ∀ μ : ℕ,
          w.valuation L (coeff μ φ) ≤ 1 ∧ w.valuation L (weierstrass_point_value (weierstrass_curve_of_j_parameter j₀ t₀) p T - j₀ -
            (trunc μ φ).eval (jInv_1 (weierstrass_curve_of_j_parameter j₀ t₀) - j₀)) ≤
              w.valuation L (jInv_1 (weierstrass_curve_of_j_parameter j₀ t₀) - j₀) ^ μ



private theorem parameterized_j_difference {L : Type} [Field L] [CharZero L] (j₀ : ℤ) (t : L)
    (hj : j₀ = 0 ∨ j₀ = 1728) (h1 : j₀ = 1728 → 1 - t ^ 2 ≠ 0) (h0 : j₀ = 0 → t ^ 3 - 1 ≠ 0) :
    jInv_1 (weierstrass_curve_of_j_parameter j₀ t) - j₀ =
      if j₀ = 1728 then 1728 * t ^ 2 / (1 - t ^ 2) else 1728 * t ^ 3 / (t ^ 3 - 1) := by
  rcases hj with rfl | rfl
  · have h := h0 rfl
    simp only [jInv_1, weierstrass_curve_of_j_parameter, WeierstrassCurve.c₄, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
    rw [div_eq_div_iff (by
      intro h'; apply h; linear_combination h' / 1259712) h]
    ring
  · have h := h1 rfl
    simp only [jInv_1, weierstrass_curve_of_j_parameter, WeierstrassCurve.c₄, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
    rw [div_sub' (by
      intro h'; apply h; linear_combination h' / 1259712), div_eq_div_iff (by
      intro h'; apply h; linear_combination h' / 1259712) h]
    ring


private theorem valuation_parameterized_j_difference {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (j₀ : ℤ) (t₀ : L) (hj : j₀ = 0 ∨ j₀ = 1728)
    (abv_100 : w.valuation L 6 = 1) (ht : w.valuation L t₀ < 1) :
    w.valuation L (jInv_1 (weierstrass_curve_of_j_parameter j₀ t₀) - j₀) =
      w.valuation L t₀ ^ (if j₀ = 1728 then 2 else 3) := by
  obtain ⟨-, -, h1728⟩ := valuation_units_of_six_unit w abv_100
  have hsq : w.valuation L (t₀ ^ 2) < 1 := by
    rw [map_pow]; exact pow_lt_one₀ zero_le ht (by norm_num)
  have hcu : w.valuation L (t₀ ^ 3) < 1 := by
    rw [map_pow]; exact pow_lt_one₀ zero_le ht (by norm_num)
  have e1 : w.valuation L (1 - t₀ ^ 2) = 1 := Valuation.map_one_sub_of_lt _ hsq
  have e0 : w.valuation L (t₀ ^ 3 - 1) = 1 := by
    rw [← neg_sub, Valuation.map_neg]; exact Valuation.map_one_sub_of_lt _ hcu
  have n1 : 1 - t₀ ^ 2 ≠ 0 := fun h => by rw [h, map_zero] at e1; exact zero_ne_one e1
  have n0 : t₀ ^ 3 - 1 ≠ 0 := fun h => by rw [h, map_zero] at e0; exact zero_ne_one e0
  rw [parameterized_j_difference j₀ t₀ hj (fun _ => n1) (fun _ => n0)]
  split_ifs
  · rw [map_div₀, map_mul, h1728, e1, map_pow]; simp
  · rw [map_div₀, map_mul, h1728, e0, map_pow]; simp

private def local_curve_hypothesis_1 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (j₀ a b : ℤ) (l : ℕ)
    (θ t₀ : L) (p : ℕ) (s : Finset (weierstrass_curve_of_j_parameter j₀ (0 : L)).toAffine.Point)
    (T : (weierstrass_curve_of_j_parameter j₀ t₀).toAffine.Point), p.Prime → 5 ≤ p → weierstrass_parameter_condition p j₀ a b l θ →
    w.valuation L (6 * p : L) = 1 → w.valuation L t₀ < 1 → s.card = p ^ 2 →
    (∀ Q ∈ s, p • Q = 0) → addOrderOf T = p →
    w.valuation L ((l • T).xRep 0 - weierstrass_coordinate_1 j₀ θ (T.xRep 0)) < 1 →
      ∃ P₀ : (weierstrass_curve_of_j_parameter j₀ (0 : L)).toAffine.Point, addOrderOf P₀ = p ∧
        (l • P₀).xRep 0 = weierstrass_coordinate_1 j₀ θ (P₀.xRep 0) ∧
        (∀ k : ℕ, 0 < k → k < p → w.valuation L ((k • P₀).xRep 0) ≤ 1 ∧
          w.valuation L ((k • T).xRep 0 - (k • P₀).xRep 0) < 1) ∧
        ∀ k : ℕ, 0 < k → k < p →
          w.valuation L (((weierstrass_curve_of_j_parameter j₀ (0 : L)).preΨ p).derivative.eval ((k • P₀).xRep 0)) = 1

private def global_curve_hypothesis_1 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (j₀ a b : ℤ) (l : ℕ)
    (θ t₀ : L) (p : ℕ) (T : (weierstrass_curve_of_j_parameter j₀ t₀).toAffine.Point)
    (P₀ : (weierstrass_curve_of_j_parameter j₀ (0 : L)).toAffine.Point), p.Prime → 5 ≤ p → weierstrass_parameter_condition p j₀ a b l θ →
    w.valuation L (6 * p : L) = 1 → w.valuation L t₀ < 1 → addOrderOf T = p →
    addOrderOf P₀ = p → (l • P₀).xRep 0 = weierstrass_coordinate_1 j₀ θ (P₀.xRep 0) →
    (∀ k : ℕ, 0 < k → k < p → w.valuation L ((k • P₀).xRep 0) ≤ 1 ∧
      w.valuation L ((k • T).xRep 0 - (k • P₀).xRep 0) < 1) →
    (∀ k : ℕ, 0 < k → k < p →
      w.valuation L (((weierstrass_curve_of_j_parameter j₀ (0 : L)).preΨ p).derivative.eval ((k • P₀).xRep 0)) = 1) →
      ∃ (u : L) (φ : L⟦X⟧), prime_j_condition p j₀ u ∧ matrix_orbit_condition (j₀ : L) u φ ∧
        w.valuation L (jInv_1 (weierstrass_curve_of_j_parameter j₀ t₀) - j₀) < 1 ∧ ∀ μ : ℕ,
          w.valuation L (coeff μ φ) ≤ 1 ∧ w.valuation L (weierstrass_point_value (weierstrass_curve_of_j_parameter j₀ t₀) p T - j₀ -
            (trunc μ φ).eval (jInv_1 (weierstrass_curve_of_j_parameter j₀ t₀) - j₀)) ≤
              w.valuation L (jInv_1 (weierstrass_curve_of_j_parameter j₀ t₀) - j₀) ^ μ


private theorem height_one_combination_criterion (h_subset_27 : serre_uniformity_statement) (h_loc_3615 : division_polynomial_and_torsion_unit_conditions)
    (h_loc_9872 : local_curve_reduction_condition) : local_curve_hypothesis_1 := by
  intro L _ _ w j₀ a b l θ t₀ p s T hp five_le_prime_1 hprime h_loc_6545 ht₀ hs h_arg_8458 hT nonvanishing_on_closed_ball_of_frequently
  have hθ : j₀ = 1728 ∧ θ ^ 2 + 1 = 0 ∨ j₀ = 0 ∧ θ ^ 2 + θ + 1 = 0 := by
    rcases hprime.1 with h | h
    exacts [Or.inl ⟨h.1, h.2.1⟩, Or.inr ⟨h.1, h.2.1⟩]
  have degree_budget : j₀ = 0 ∨ j₀ = 1728 := by rcases hθ with h | h; exacts [Or.inr h.1, Or.inl h.1]
  obtain ⟨P₀, hP₀, h_loc_8553⟩ := h_loc_9872 L w j₀ t₀ p s T degree_budget hp five_le_prime_1 h_loc_6545 ht₀ hs h_arg_8458 hT
  obtain ⟨e, he⟩ := exists_special_curve_automorphism h_subset_27 j₀ θ hθ
  have mat_106 : ¬ (p : ℤ) ∣ (l : ℤ) := by
    intro hdvd
    have hp1 : (p : ℤ) ∣ 1 := by
      rcases hprime.1 with h | h
      · have := h.2.2.2
        rwa [(Int.dvd_add_right (dvd_pow hdvd two_ne_zero))] at this
      · have := h.2.2.2
        rwa [(Int.dvd_add_right (dvd_add (dvd_pow hdvd two_ne_zero) hdvd))] at this
    have := Int.eq_one_of_dvd_one (by positivity) hp1
    exact hp.one_lt.ne' (by exact_mod_cast this)
  set m := l % p with hm
  have hm0 : m ≠ 0 := by
    intro h
    exact mat_106 (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero h))
  have hmp : m < p := Nat.mod_lt _ hp.pos
  have h_loc_4601 : l • T = m • T := by rw [hm, ← hT, mod_addOrderOf_nsmul]
  have h_loc_11775 : l • P₀ = m • P₀ := by rw [hm, ← hP₀, mod_addOrderOf_nsmul]
  have h_ne_zero_724 : m • P₀ ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf hm0 (hP₀ ▸ hmp)
  have h_loc_19539 : ∀ k : ℕ, p • (k • P₀) = 0 := fun k => by
    rw [← mul_nsmul, mul_comm, mul_nsmul, ← hP₀, addOrderOf_nsmul_eq_zero, nsmul_zero]
  have h_ne_zero_874 : P₀ ≠ 0 := by
    intro h
    rw [h, addOrderOf_zero] at hP₀
    exact hp.ne_one hP₀.symm
  have h_ne_zero_368 : e P₀ ≠ 0 := (map_ne_zero_iff e e.injective).mpr h_ne_zero_874
  have hpQ : p • e P₀ = 0 := by rw [← map_nsmul, ← hP₀, addOrderOf_nsmul_eq_zero, map_zero]
  obtain ⟨-, -, hsep⟩ :=
    h_loc_3615 L w j₀ p s degree_budget hp five_le_prime_1 h_loc_6545 hs h_arg_8458 (m • P₀) (e P₀) (h_loc_19539 m) hpQ h_ne_zero_724
  have h_loc_10428 : ∀ x y : L,
      weierstrass_coordinate_1 j₀ θ x - weierstrass_coordinate_1 j₀ θ y = weierstrass_coordinate_1 j₀ θ (x - y) := by
    intro x y; unfold weierstrass_coordinate_1; split_ifs <;> ring
  have h_loc_7391 : ∀ z : L, w.valuation L (weierstrass_coordinate_1 j₀ θ z) ≤ w.valuation L z := by
    intro z
    unfold weierstrass_coordinate_1
    split_ifs with h
    · rw [Valuation.map_neg]
    · have h_loc_7856 : θ ^ 3 = 1 := by
        rcases hθ with h' | h'
        · exact absurd h'.1 h
        · linear_combination (θ - 1) * h'.2
      have h_loc_10231 : w.valuation L θ ≤ 1 := by
        refine le_of_pow_le_pow_1 (r := 3) (by norm_num) ?_
        rw [← map_pow, h_loc_7856, map_one, one_pow]
      rw [map_mul]
      calc w.valuation L θ * w.valuation L z ≤ 1 * w.valuation L z := by gcongr
        _ = w.valuation L z := one_mul _
  have hc : w.valuation L ((m • P₀).xRep 0 - (e P₀).xRep 0) < 1 := by
    have e1 := h_loc_8553 m (Nat.pos_of_ne_zero hm0) hmp
    have spe_100 : w.valuation L (weierstrass_coordinate_1 j₀ θ (T.xRep 0) - weierstrass_coordinate_1 j₀ θ (P₀.xRep 0)) < 1 := by
      rw [h_loc_10428]
      exact lt_of_le_of_lt (h_loc_7391 _) (by simpa using h_loc_8553 1 one_pos hp.one_lt)
    have hsum : (m • P₀).xRep 0 - (e P₀).xRep 0 =
        -((m • T).xRep 0 - (m • P₀).xRep 0) + ((l • T).xRep 0 - weierstrass_coordinate_1 j₀ θ (T.xRep 0)) +
          (weierstrass_coordinate_1 j₀ θ (T.xRep 0) - weierstrass_coordinate_1 j₀ θ (P₀.xRep 0)) := by
      rw [he P₀ h_ne_zero_874, h_loc_4601]; ring
    rw [hsum]
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ nonvanishing_on_closed_ball_of_frequently) spe_100
    rwa [Valuation.map_neg]
  have h_loc_23490 : e P₀ = m • P₀ ∨ e P₀ = -(m • P₀) := by
    by_contra h
    push Not at h
    have := hsep h_ne_zero_368 h.1 h.2
    rw [this] at hc
    exact lt_irrefl _ hc
  have ultrafilter_prime_weight : ∀ k : ℕ, 0 < k → k < p → k • P₀ ≠ 0 := fun k hk hkp =>
    nsmul_ne_zero_of_lt_addOrderOf hk.ne' (hP₀ ▸ hkp)
  refine ⟨P₀, hP₀, ?_, fun k hk hkp => ⟨?_, h_loc_8553 k hk hkp⟩, fun k hk hkp => ?_⟩
  · rw [h_loc_11775, ← he P₀ h_ne_zero_874]
    rcases h_loc_23490 with h | h
    · rw [h]
    · rw [h, Affine.Point.xRep_neg]
  · exact (h_loc_3615 L w j₀ p s degree_budget hp five_le_prime_1 h_loc_6545 hs h_arg_8458 (k • P₀) (k • P₀) (h_loc_19539 k) (h_loc_19539 k)
      (ultrafilter_prime_weight k hk hkp)).1
  · exact (h_loc_3615 L w j₀ p s degree_budget hp five_le_prime_1 h_loc_6545 hs h_arg_8458 (k • P₀) (k • P₀) (h_loc_19539 k) (h_loc_19539 k)
      (ultrafilter_prime_weight k hk hkp)).2.1

private theorem local_estimate_of_integrality (hDiv : odd_torsion_iff_pre_psi_vanishes) (h_le_5388 : global_curve_hypothesis)
    (h_arg_3148 : local_curve_hypothesis) (hInt : matrix_orbit_coeff_valuation_le_one) : global_curve_hypothesis_1 := by
  intro L _ _ w j₀ a b l θ t₀ p T P₀ hp five_le_prime_1 hprime h_loc_6545 ht₀ hT hP₀ h_loc_21134 hk has_deriv_at_radial_eval
  obtain ⟨u, φ, hu, hφ, hcong⟩ := dedekind_weierstrass_relation hDiv h_le_5388 h_arg_3148 hInt L w j₀ a b l θ
    t₀ p T P₀ hp five_le_prime_1 hprime h_loc_6545 ht₀ hT hP₀ h_loc_21134 hk has_deriv_at_radial_eval
  have hj : j₀ = 0 ∨ j₀ = 1728 := by
    rcases hprime.1 with h | h
    exacts [Or.inr h.1, Or.inl h.1]
  refine ⟨u, φ, hu, hφ, ?_, hcong⟩
  rw [valuation_parameterized_j_difference w j₀ t₀ hj (valuation_six_and_prime_eq_one w p h_loc_6545).1 ht₀]
  exact pow_lt_one₀ zero_le ht₀ (by split_ifs <;> norm_num)

private theorem local_bound_of_integrality (h_subset_27 : serre_uniformity_statement) (hDiv : odd_torsion_iff_pre_psi_vanishes)
    (h_loc_3615 : division_polynomial_and_torsion_unit_conditions) (h_loc_9872 : local_curve_reduction_condition) (h_le_5388 : global_curve_hypothesis)
    (h_arg_3148 : local_curve_hypothesis) (hInt : matrix_orbit_coeff_valuation_le_one) : weierstrass_unit_condition := by
  intro L _ _ w j₀ a b l θ t₀ p s T hp five_le_prime_1 hprime h_loc_6545 ht₀ hs h_arg_8458 hT nonvanishing_on_closed_ball_of_frequently
  obtain ⟨P₀, hP₀, h_loc_21134, hk, has_deriv_at_radial_eval⟩ :=
    height_one_combination_criterion h_subset_27 h_loc_3615 h_loc_9872 L w j₀ a b l θ t₀ p s T hp five_le_prime_1 hprime h_loc_6545 ht₀ hs h_arg_8458 hT nonvanishing_on_closed_ball_of_frequently
  exact local_estimate_of_integrality hDiv h_le_5388 h_arg_3148 hInt L w j₀ a b l θ t₀ p T P₀ hp five_le_prime_1 hprime h_loc_6545 ht₀
    hT hP₀ h_loc_21134 hk has_deriv_at_radial_eval

private theorem global_curve_bound_of_local_bounds (h_subset_27 : serre_uniformity_statement)
    (h_arg_7081 : matrix_orbit_elliptic_reduction_condition) (hNF : local_curve_integrality_condition) (h_le_6143 : elliptic_local_height_condition)
    (h_exists_5 : local_curve_valuation_condition) (map_product_le_add_degree_1 : weierstrass_unit_condition) : torsion_value_truncation_error_bound := by
  intro F L _ _ _ _ W p T w ξ hΔ hp five_le_prime_1 hT hξ h_loc_16116
  obtain ⟨j₀, a, b, l, θ, hprime, h_loc_8553, projective_residue_value_3⟩ := h_exists_5 F L W p T w ξ hΔ hp five_le_prime_1 hT hξ h_loc_16116
  have degree_budget : j₀ = 0 ∨ j₀ = 1728 := by
    rcases hprime.1 with h | h
    exacts [Or.inr h.1, Or.inl h.1]
  obtain ⟨h_loc_6545, h_le_6219, -⟩ := h_loc_16116
  obtain ⟨abv_100, -⟩ := valuation_six_and_prime_eq_one w p h_loc_6545
  obtain ⟨-, -, h1728⟩ := valuation_units_of_six_unit w abv_100
  have h_loc_17728 : (W.baseChange L).Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).mpr hΔ
  have h_loc_132 : jInv_1 (W.baseChange L) = algebraMap F L (W.c₄ ^ 3 / W.Δ) := j_invariant_base_change W
  have hc₄ : j₀ = 1728 → (W.baseChange L).c₄ ≠ 0 := by
    rintro rfl h0
    have : jInv_1 (W.baseChange L) = 0 := by simp [jInv_1, h0]
    rw [this] at h_loc_8553
    norm_num [h1728] at h_loc_8553
  have h_loc_21644 : j₀ = 0 → (W.baseChange L).c₆ ≠ 0 := by
    rintro rfl h0
    have : jInv_1 (W.baseChange L) = 1728 := by
      rw [jInv_1, div_eq_iff h_loc_17728]
      linear_combination ((W.baseChange L).c_relation).symm + (W.baseChange L).c₆ * h0
    rw [this] at h_loc_8553
    norm_num [h1728] at h_loc_8553
  obtain ⟨L', _, _, _, w', r, t₀, C, s, hr, com_102, ht₀, hC, hs, h_arg_8458⟩ :=
    hNF L (W.baseChange L) w j₀ p h_loc_17728 hp degree_budget hc₄ h_loc_21644 abv_100 (h_loc_132 ▸ h_le_6219) h_loc_8553
  obtain ⟨ε, hε⟩ := h_subset_27 L' ((W.baseChange L).baseChange L') C
  let IsTerm : ((W.baseChange L).baseChange L').toAffine.Point :=
    Affine.Point.map (W' := W.baseChange L) (Algebra.ofId L L') T
  have h_loc_19957 : IsTerm.xRep 0 = algebraMap L L' (T.xRep 0) := affine_point_map_base_change (W.baseChange L) T
  have h_loc_7813 : addOrderOf IsTerm = p := by
    rw [← hT]
    exact addOrderOf_injective _ (Affine.Point.map_injective _) T
  let T' := ε.symm IsTerm
  have h_loc_23203 : (ε T').xRep 0 = algebraMap L L' (T.xRep 0) := by
    simp only [T', AddEquiv.apply_symm_apply, h_loc_19957]
  have h_loc_16473 : addOrderOf T' = p := by
    rw [← h_loc_7813]
    exact addOrderOf_injective ε.symm.toAddMonoidHom ε.symm.injective IsTerm
  have nonvanishing_on_closed_ball_of_frequently := projective_residue_value_3 L' w' r t₀ C ε T' hr com_102 ht₀ hC hε h_loc_23203
  have h_loc_18358 : w'.valuation L' (6 * p : L') = 1 := by
    have := com_102 (6 * p : L)
    rw [h_loc_6545, one_pow, map_mul, map_natCast, map_ofNat] at this
    exact this
  have h_loc_24570 : weierstrass_parameter_condition p j₀ a b l (algebraMap L L' θ) := by
    obtain ⟨h1 | h2, hd⟩ := hprime
    · obtain ⟨e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff⟩ := h1
      refine ⟨Or.inl ⟨e1, ?_, spe_100, finite_prime_condition_of_max_valuation_diff⟩, hd⟩
      rw [← map_pow, ← map_one (algebraMap L L'), ← map_add, e2, map_zero]
    · obtain ⟨e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff⟩ := h2
      refine ⟨Or.inr ⟨e1, ?_, spe_100, finite_prime_condition_of_max_valuation_diff⟩, hd⟩
      rw [← map_pow, ← map_one (algebraMap L L'), ← map_add, ← map_add, e2, map_zero]
  have key := map_product_le_add_degree_1 L' w' j₀ a b l (algebraMap L L' θ) t₀ p s
  rw [← hC] at key
  obtain ⟨u', φ', hu', hφ', -, h_loc_6189⟩ := key T' hp five_le_prime_1 h_loc_24570 h_loc_18358 ht₀ hs h_arg_8458 h_loc_16473 nonvanishing_on_closed_ball_of_frequently
  have h_ne_zero_1157 : ((W.baseChange L).baseChange L').Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).mpr h_loc_17728
  have blo_104 : jInv_1 (C • (W.baseChange L).baseChange L') =
      algebraMap L L' (jInv_1 (W.baseChange L)) := by
    rw [j_invariant_variable_change, j_invariant_base_change]
  have hQ : weierstrass_point_value (C • (W.baseChange L).baseChange L') p T' =
      algebraMap L L' (weierstrass_point_value (W.baseChange L) p T) := by
    rw [h_le_6143 L' ((W.baseChange L).baseChange L') C ε p T' h_ne_zero_1157 hε hp h_loc_16473]
    simp only [T', AddEquiv.apply_symm_apply]
    exact weierstrass_point_value_base_change (W.baseChange L) p T
  obtain ⟨u, hu, is_unit_of_matrix_base_change, hu0⟩ := prime_j_parameter_descent p hp.ne_zero j₀ hξ hu'
  rw [← is_unit_of_matrix_base_change] at hφ'
  obtain ⟨φ, hφ, h_loc_229⟩ := orbit_series_descent h_arg_7081 j₀ degree_budget u hu0 φ' hφ'
  refine ⟨j₀, u, φ, hu, hφ, h_loc_8553, fun μ => ⟨?_, ?_⟩⟩
  · obtain ⟨c1, -⟩ := h_loc_6189 μ
    rw [← h_loc_229, coeff_map, com_102] at c1
    exact le_of_pow_le_pow_1 hr.ne' (by rwa [one_pow])
  · obtain ⟨-, c2⟩ := h_loc_6189 μ
    have scaled_initial_size_lt : ((j₀ : ℤ) : L') = algebraMap L L' (j₀ : L) := (map_intCast _ _).symm
    rw [hQ, blo_104, ← h_loc_229, trunc_map, scaled_initial_size_lt, ← map_sub, Polynomial.eval_map,
      ← map_sub (algebraMap L L') (jInv_1 (W.baseChange L)) (j₀ : L), Polynomial.eval₂_at_apply,
      ← map_sub, com_102, com_102, ← pow_mul, mul_comm, pow_mul] at c2
    exact le_of_pow_le_pow_1 hr.ne' c2

theorem dedekind_curve_property : curve_discriminant_condition :=
  fun h_subset_27 h_arg_7081 hNF h_le_6143 h_exists_5 hDiv h_loc_3615 h_loc_9872 h_le_5388 h_arg_3148 hInt =>
    global_curve_bound_of_local_bounds h_subset_27 h_arg_7081 hNF h_le_6143 h_exists_5
      (local_bound_of_integrality h_subset_27 hDiv h_loc_3615 h_loc_9872 h_le_5388 h_arg_3148 hInt)

end Corollaries_1
