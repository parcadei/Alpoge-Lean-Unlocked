module

public import P.RingValuationNatLeOne_M42927

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical
open Corollaries_1.WeierstrassMinimalModel


section Main

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private lemma valuation_map_eq_one {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 L)}
    (hvw : w.asIdeal.LiesOver v.asIdeal) {z : F} (hz : v.valuation F z = 1) :
    w.valuation L (algebraMap F L z) = 1 := by
  have h_loc_8439 : z ≠ 0 := by rintro rfl; simp at hz
  have h1 := (valuation_algebra_map_bounds hvw hz.le).1
  have h2 := (valuation_algebra_map_bounds hvw (z := z⁻¹) (by rw [map_inv₀, hz, inv_one])).1
  rw [map_inv₀, map_inv₀] at h2
  have eva_108 : w.valuation L (algebraMap F L z) ≠ 0 := by simpa using h_loc_8439
  exact eq_one_of_mul_eq_one h1 h2 (mul_inv_cancel₀ eva_108)

private lemma valuation_le_one_of_order_nonneg_1 {v : HeightOneSpectrum (𝓞 F)} {z : F} (hz : 0 ≤ finite_place_order v z) :
    v.valuation F z ≤ 1 := by
  by_cases h0 : z = 0
  · simp [h0]
  have eva_108 : v.valuation F z ≠ 0 := by simpa using h0
  have hz' : finite_place_order v z = -WithZero.log (v.valuation F z) := rfl
  rw [← WithZero.exp_log eva_108, ← WithZero.exp_zero, WithZero.exp_le_exp]
  omega

private lemma dvd_order_of_valuation_eq_pow {v : HeightOneSpectrum (𝓞 F)} {a b : F} {n : ℕ}
    (h : v.valuation F (a ^ n) = v.valuation F b) : (n : ℤ) ∣ finite_place_order v b := by
  refine ⟨-WithZero.log (v.valuation F a), ?_⟩
  show -WithZero.log (v.valuation F b) = _
  rw [← h, map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

private lemma exists_exact_pow_dvd (q : ℕ) (hq : 2 ≤ q) {n : ℤ} (hn : n ≠ 0) :
    ∃ a : ℕ, (q : ℤ) ^ a ∣ n ∧ ¬ (q : ℤ) ^ (a + 1) ∣ n := by
  induction hm : n.natAbs using Nat.strong_induction_on generalizing n with
  | _ m ih =>
    by_cases module_condition_of_extension : (q : ℤ) ∣ n
    · obtain ⟨n', rfl⟩ := module_condition_of_extension
      have hn' : n' ≠ 0 := by rintro rfl; simp at hn
      have hlt : n'.natAbs < m := by
        rw [← hm, Int.natAbs_mul]
        have : 0 < n'.natAbs := Int.natAbs_pos.mpr hn'
        have : (q : ℤ).natAbs = q := Int.natAbs_natCast q
        nlinarith
      obtain ⟨a, ha, harnack_imaginary_part⟩ := ih _ hlt hn' rfl
      refine ⟨a + 1, ?_, ?_⟩
      · rw [pow_succ, mul_comm]; exact mul_dvd_mul_left _ ha
      · rw [pow_succ, mul_comm (_ ^ _) (q : ℤ)]
        intro hd
        exact harnack_imaginary_part ((mul_dvd_mul_iff_left (by exact_mod_cast (show q ≠ 0 by omega))).mp hd)
    · exact ⟨0, by simp, by simpa using module_condition_of_extension⟩

end Main

theorem dedekind_curve_valuation_criterion : curve_valuation_hypothesis := by
  intro hInt hInj h_loc_14658 F L _ _ _ _ _ _ W p e S v w hΔ hp five_le_prime_1 he hS hvw h_loc_11939 hj height_ratio_le
  have h_loc_17728 : (W.baseChange L).Δ = algebraMap F L W.Δ := map_Δ W (algebraMap F L)
  have h_mem_1854 : (W.baseChange L).c₄ = algebraMap F L W.c₄ := map_c₄ W (algebraMap F L)
  have h_mem_1653 : (W.baseChange L).c₆ = algebraMap F L W.c₆ := map_c₆ W (algebraMap F L)
  have h_loc_3047 : (W.baseChange L).b₂ = algebraMap F L W.b₂ := map_b₂ W (algebraMap F L)
  have h_loc_8215 : (W.baseChange L).a₁ = algebraMap F L W.a₁ := rfl
  have h_loc_6846 : (W.baseChange L).a₃ = algebraMap F L W.a₃ := rfl
  have h_ne_zero_538 : (W.baseChange L).Δ ≠ 0 := by rw [h_loc_17728]; exact (map_ne_zero _).mpr hΔ
  have h_loc_6545 : w.valuation L (6 * p : L) = 1 := by
    have := valuation_map_eq_one hvw h_loc_11939
    simpa [map_ofNat] using this
  have hD0 : w.valuation L (W.baseChange L).Δ ≠ 0 := by simpa using h_ne_zero_538
  have h_ne_41 : v.valuation F (W.c₄ ^ 3 / W.Δ) ≤ 1 := valuation_le_one_of_order_nonneg_1 hj
  have h1728 : w.valuation L (1728 : L) = 1 := by
    obtain ⟨h2, h3⟩ := valuation_two_three_eq_one w h_loc_6545
    rw [show (1728 : L) = 2 ^ 6 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, h2, h3]
    simp
  have hrel := c_relation (W.baseChange L)
  have hcases : (w.valuation L ((W.baseChange L).c₆ ^ 2) < w.valuation L (W.baseChange L).Δ ∧
        w.valuation L ((W.baseChange L).c₄ ^ 3) = w.valuation L (W.baseChange L).Δ) ∨
      (w.valuation L ((W.baseChange L).c₄ ^ 3) < w.valuation L (W.baseChange L).Δ ∧
        w.valuation L ((W.baseChange L).c₆ ^ 2) = w.valuation L (W.baseChange L).Δ) := by
    have hstrict : ∀ z : F, v.valuation F z ≤ 1 → v.valuation F z ≠ 1 → ∀ a : F,
        a = z * W.Δ → w.valuation L (algebraMap F L a) < w.valuation L (W.baseChange L).Δ := by
      intro z coordinate_height_bound_one h_loc_6599 a ha
      have hlt := (valuation_algebra_map_bounds hvw coordinate_height_bound_one).2 (lt_of_le_of_ne coordinate_height_bound_one h_loc_6599)
      rw [ha, map_mul, map_mul, ← h_loc_17728, mul_comm]
      simpa using mul_lt_mul_right_of_ne_zero_3 hD0 hlt
    rcases he with rfl | rfl
    · left
      have coordinate_height_bound_one : v.valuation F (W.c₆ ^ 2 / W.Δ) ≤ 1 := by
        have e1 : W.c₆ ^ 2 / W.Δ = W.c₄ ^ 3 / W.Δ - 1728 := by
          have := c_relation W
          field_simp
          linear_combination this
        rw [e1]
        refine Valuation.map_sub_le _ h_ne_41 ?_
        have := ring_valuation_nat_le_one v 1728
        exact_mod_cast this
      have h_loc_6599 : v.valuation F (W.c₆ ^ 2 / W.Δ) ≠ 1 := by
        intro h1
        apply height_ratio_le
        have : v.valuation F (W.c₆ ^ 2) = v.valuation F W.Δ := by
          have h_loc_17584 : v.valuation F W.Δ ≠ 0 := by simpa using hΔ
          rw [map_div₀, div_eq_one_iff_eq h_loc_17584] at h1
          exact h1
        exact_mod_cast dvd_order_of_valuation_eq_pow this
      have abv_100 := hstrict _ coordinate_height_bound_one h_loc_6599 (W.c₆ ^ 2) (by field_simp)
      have h_ne_zero_575 : w.valuation L ((W.baseChange L).c₆ ^ 2) < w.valuation L (W.baseChange L).Δ := by
        rw [h_mem_1653, ← map_pow]; exact abv_100
      refine ⟨h_ne_zero_575, ?_⟩
      have e2 : (W.baseChange L).c₄ ^ 3 = 1728 * (W.baseChange L).Δ + (W.baseChange L).c₆ ^ 2 := by
        linear_combination -hrel
      rw [e2, Valuation.map_add_eq_of_lt_left _ (by rw [map_mul, h1728, one_mul]; exact h_ne_zero_575),
        map_mul, h1728,
        one_mul]
    · right
      have h_loc_6599 : v.valuation F (W.c₄ ^ 3 / W.Δ) ≠ 1 := by
        intro h1
        apply height_ratio_le
        have : v.valuation F (W.c₄ ^ 3) = v.valuation F W.Δ := by
          have h_loc_17584 : v.valuation F W.Δ ≠ 0 := by simpa using hΔ
          rw [map_div₀, div_eq_one_iff_eq h_loc_17584] at h1
          exact h1
        exact_mod_cast dvd_order_of_valuation_eq_pow this
      have h4 := hstrict _ h_ne_41 h_loc_6599 (W.c₄ ^ 3) (by field_simp)
      have h_loc_2751 : w.valuation L ((W.baseChange L).c₄ ^ 3) < w.valuation L (W.baseChange L).Δ := by
        rw [h_mem_1854, ← map_pow]; exact h4
      refine ⟨h_loc_2751, ?_⟩
      have e2 : (W.baseChange L).c₆ ^ 2 =
          -(1728 * (W.baseChange L).Δ - (W.baseChange L).c₄ ^ 3) := by
        linear_combination hrel
      rw [e2, Valuation.map_neg,
        Valuation.map_sub_eq_of_lt_left _ (by rw [map_mul, h1728, one_mul]; exact h_loc_2751),
        map_mul, h1728, one_mul]
  have h_le_4530 : w.valuation L ((W.baseChange L).c₄ ^ 3) ≤ w.valuation L (W.baseChange L).Δ := by
    rcases hcases with ⟨-, h⟩ | ⟨h, -⟩
    · exact h.le
    · exact h.le

  have h_loc_11950 : ∀ (x y : L) (h : (W.baseChange L).toAffine.Nonsingular x y),
      p • (Affine.Point.some x y h : (W.baseChange L).toAffine.Point) = 0 →
      w.valuation L ((12 * x + (W.baseChange L).b₂) ^ 6) = w.valuation L (W.baseChange L).Δ ∧
        w.valuation L ((2 * y + (W.baseChange L).a₁ * x + (W.baseChange L).a₃) ^ 4) =
          w.valuation L (W.baseChange L).Δ :=
    fun x y h hR => ⟨curve_valuation_of_unit w hInt hInj _ h_ne_zero_538 hp five_le_prime_1 h_loc_6545 hcases h hR,
      good_reduction_point_estimate w hInt hInj _ h_ne_zero_538 hp five_le_prime_1 h_loc_6545 h_le_4530 h hR⟩
  have hpS : p • S = 0 := by rw [← hS]; exact addOrderOf_nsmul_eq_zero S
  obtain ⟨row_state_condition, self_adjoint_lie_projection_sum, h_arg_11664, rfl⟩ : ∃ x y h, S = Affine.Point.some x y h := by
    cases S with
    | zero => rw [← Affine.Point.zero_def, addOrderOf_zero] at hS; omega
    | some x y h => exact ⟨x, y, h, rfl⟩
  set D := w.valuation L (W.baseChange L).Δ with h_arg_1973
  have h_loc_14182 : ∀ (t : L) (n : ℕ), n ≠ 0 → w.valuation L (t ^ n) = D → t ≠ 0 ∧
      (n : ℤ) * WithZero.log (w.valuation L t) = WithZero.log D := by
    intro t n hn ht
    refine ⟨fun h0 => ?_, ?_⟩
    · rw [h0, zero_pow hn, map_zero] at ht
      exact hD0 ht.symm
    · rw [← ht, map_pow, WithZero.log_pow, nsmul_eq_mul]
  obtain ⟨h_le_6370, h_lt_904⟩ := h_loc_11950 row_state_condition self_adjoint_lie_projection_sum h_arg_11664 hpS
  obtain ⟨-, h_diff_62⟩ := h_loc_14182 _ 6 (by norm_num) h_le_6370
  obtain ⟨-, h_loc_2689⟩ := h_loc_14182 _ 4 (by norm_num) h_lt_904
  push_cast at h_diff_62 h_loc_2689
  set c : ℤ := -(WithZero.log (w.valuation L (12 * row_state_condition + (W.baseChange L).b₂)) / 2) with h_arg_12545
  have hk : WithZero.log D = -12 * c := by omega
  have hD1 : D ≠ 1 := by
    intro hD1
    have hδ : finite_place_order v W.Δ ≠ 0 := fun h0 => height_ratio_le (h0 ▸ dvd_zero _)
    have hv1 : v.valuation F W.Δ ≠ 1 := fun h1 => hδ (by
      show -WithZero.log (v.valuation F W.Δ) = 0
      rw [h1]; rfl)
    rcases lt_or_gt_of_ne hv1 with hlt | hgt
    · have := (valuation_algebra_map_bounds hvw hlt.le).2 hlt
      rw [← h_loc_17728] at this
      exact lt_irrefl _ (hD1 ▸ this)
    · have hinv : v.valuation F W.Δ⁻¹ < 1 := by
        rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
      have := (valuation_algebra_map_bounds hvw hinv.le).2 hinv
      rw [map_inv₀, map_inv₀, ← h_loc_17728] at this
      rw [← h_arg_1973, hD1, inv_one] at this
      exact lt_irrefl _ this
  have hc0 : c ≠ 0 := by
    intro h0
    apply hD1
    rw [← WithZero.exp_log hD0, hk, h0]
    rfl
  obtain ⟨ϖ, hϖ⟩ := w.valuation_exists_uniformizer (K := L)
  have h_ne_zero_1094 : ϖ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hϖ
    exact WithZero.zero_ne_coe hϖ
  have h_loc_11704 : finite_place_order w ϖ = 1 := by
    show -WithZero.log (w.valuation L ϖ) = 1
    rw [hϖ, WithZero.log_exp]
    rfl
  have ten_101 : ∀ (t : L) (m : ℤ), t ≠ 0 → WithZero.log (w.valuation L t) = -m →
      w.valuation L t = w.valuation L ϖ ^ m := by
    intro t m ht hm
    rw [hϖ, ← WithZero.exp_zsmul, ← WithZero.exp_log (show w.valuation L t ≠ 0 by simpa using ht),
      hm]
    congr 1
    simp
  have hXY : ∀ (x y : L) (h : (W.baseChange L).toAffine.Nonsingular x y),
      p • (Affine.Point.some x y h : (W.baseChange L).toAffine.Point) = 0 →
      12 * x + (W.baseChange L).b₂ ≠ 0 ∧
        w.valuation L (12 * x + (W.baseChange L).b₂) = w.valuation L ϖ ^ (2 * c) ∧
        2 * y + (W.baseChange L).a₁ * x + (W.baseChange L).a₃ ≠ 0 ∧
        w.valuation L (2 * y + (W.baseChange L).a₁ * x + (W.baseChange L).a₃) =
          w.valuation L ϖ ^ (3 * c) := by
    intro x y h hR
    obtain ⟨hX, hY⟩ := h_loc_11950 x y h hR
    obtain ⟨h_loc_24386, h_loc_23968⟩ := h_loc_14182 _ 6 (by norm_num) hX
    obtain ⟨h_mem_1528, h_lt_1024⟩ := h_loc_14182 _ 4 (by norm_num) hY
    push_cast at h_loc_23968 h_lt_1024
    exact ⟨h_loc_24386, ten_101 _ _ h_loc_24386 (by omega), h_mem_1528, ten_101 _ _ h_mem_1528 (by omega)⟩
  have intertwine_transformed_operator : 2 ≤ e := by rcases he with rfl | rfl <;> norm_num
  obtain ⟨a, hda, h_arg_1586⟩ := exists_exact_pow_dvd e intertwine_transformed_operator (show (12 * c : ℤ) ≠ 0 by omega)
  have has_matrix_derivative_at_ratio : 0 < e ^ a := pow_pos (by omega) a
  have h_loc_17015 : w.valuation L ((e ^ a : ℕ) : L) = 1 := by
    obtain ⟨h2, h3⟩ := valuation_two_three_eq_one w h_loc_6545
    push_cast
    rw [map_pow]
    rcases he with rfl | rfl
    · simp [h2]
    · simp [h3]
  have hdk : ((e ^ a : ℕ) : ℤ) ∣ finite_place_order w (algebraMap F L W.Δ) := by
    rw [← h_loc_17728]
    show ((e ^ a : ℕ) : ℤ) ∣ -WithZero.log D
    rw [hk]
    push_cast
    simpa using hda
  have hcop : IsCoprime ((e ^ a : ℕ) : ℤ) (finite_place_order v W.Δ) := by
    push_cast
    apply IsCoprime.pow_left
    rcases he with rfl | rfl
    · exact (Prime.coprime_iff_not_dvd Int.prime_two).mpr (by exact_mod_cast height_ratio_le)
    · exact (Prime.coprime_iff_not_dvd Int.prime_three).mpr (by exact_mod_cast height_ratio_le)
  obtain ⟨σ, ζ, hσ, h_diff_4, hprim, h_loc_10394⟩ :=
    h_loc_14658 F L v w (e ^ a) W.Δ ϖ hvw has_matrix_derivative_at_ratio h_loc_17015 hΔ hdk hcop h_loc_11704
  have hζ := (root_of_unity_valuation_cases w has_matrix_derivative_at_ratio h_diff_4 hprim 0).1
  have scaled_root_bound := root_of_unity_valuation_cases w has_matrix_derivative_at_ratio h_diff_4 hprim

  have h_loc_13288 : ((e ^ a : ℕ) : ℤ) = (e : ℤ) ^ a := by push_cast; rfl
  refine ⟨σ, hσ, ?_, ?_⟩
  · obtain ⟨h_loc_24386, h_loc_5661, -, -⟩ := hXY row_state_condition self_adjoint_lie_projection_sum h_arg_11664 hpS
    have key := uniformizer_action_estimate w hσ h_ne_zero_1094 hζ h_loc_10394 1 (2 * c) _ h_loc_24386 h_loc_5661
    have hnd : ¬ ((e ^ a : ℕ) : ℤ) ∣ 2 * c := by
      rw [h_loc_13288]
      intro h_lt_1297
      apply h_arg_1586
      rcases he with rfl | rfl
      · rw [pow_succ]
        exact dvd_trans (mul_dvd_mul h_lt_1297 (dvd_refl _)) ⟨3, by push_cast; ring⟩
      · rw [pow_succ]
        exact dvd_trans (mul_dvd_mul h_lt_1297 (dvd_refl _)) ⟨2, by push_cast; ring⟩
    have hu := (scaled_root_bound (2 * c)).2.2 hnd
    obtain ⟨h_loc_21802, is_unit_of_matrix_base_change⟩ : ∃ h_loc_21802 : (W.baseChange L).toAffine.Nonsingular (σ row_state_condition) (σ self_adjoint_lie_projection_sum),
        Affine.Point.map (W' := W) (σ : L →ₐ[F] L) (Affine.Point.some row_state_condition self_adjoint_lie_projection_sum h_arg_11664) =
          Affine.Point.some (σ row_state_condition) (σ self_adjoint_lie_projection_sum) h_loc_21802 := ⟨_, Affine.Point.map_some _ h_arg_11664⟩
    rw [is_unit_of_matrix_base_change, Affine.Point.xRep_some, Affine.Point.xRep_some]
    intro heq
    have hx : σ row_state_condition = row_state_condition := by simpa using congrFun heq 0
    have h_loc_23703 : (σ ^ 1) (12 * row_state_condition + (W.baseChange L).b₂) = 12 * row_state_condition + (W.baseChange L).b₂ := by
      rw [pow_one, map_add, map_mul, hx, h_loc_3047, AlgEquiv.commutes, map_ofNat]
    rw [h_loc_23703, Nat.cast_one, one_mul] at key
    have e1 : 12 * row_state_condition + (W.baseChange L).b₂ - ζ ^ (2 * c) * (12 * row_state_condition + (W.baseChange L).b₂) =
        -(ζ ^ (2 * c) - 1) * (12 * row_state_condition + (W.baseChange L).b₂) := by ring
    rw [e1, map_mul, Valuation.map_neg, hu, one_mul] at key
    exact lt_irrefl _ key
  · intro R hR
    cases R with
    | zero => rfl
    | some x y h =>
      obtain ⟨h_loc_24386, h_loc_5661, h_mem_1528, h_loc_2056⟩ := hXY x y h hR
      have kX := uniformizer_action_estimate w hσ h_ne_zero_1094 hζ h_loc_10394 e (2 * c) _ h_loc_24386 h_loc_5661
      have kY := uniformizer_action_estimate w hσ h_ne_zero_1094 hζ h_loc_10394 e (3 * c) _ h_mem_1528 h_loc_2056
      obtain ⟨h_loc_21802, is_unit_of_matrix_base_change⟩ : ∃ h_loc_21802 : (W.baseChange L).toAffine.Nonsingular ((σ ^ e) x) ((σ ^ e) y),
          Affine.Point.map (W' := W) ((σ ^ e : L ≃ₐ[F] L) : L →ₐ[F] L) (Affine.Point.some x y h) =
            Affine.Point.some ((σ ^ e) x) ((σ ^ e) y) h_loc_21802 := ⟨_, Affine.Point.map_some _ h⟩
      have h_loc_1203 : p • (Affine.Point.some ((σ ^ e) x) ((σ ^ e) y) h_loc_21802 :
          (W.baseChange L).toAffine.Point) = 0 := by
        rw [← is_unit_of_matrix_base_change, ← map_nsmul, hR, map_zero]
      rw [is_unit_of_matrix_base_change, Affine.Point.xRep_some, Affine.Point.xRep_some]
      suffices h_le_367 : (σ ^ e) x = x by rw [h_le_367]
      have h_loc_22393 : (σ ^ e) (12 * x + (W.baseChange L).b₂) = 12 * (σ ^ e) x + (W.baseChange L).b₂ := by
        rw [map_add, map_mul, h_loc_3047, AlgEquiv.commutes, map_ofNat]
      have h_le_990 : (σ ^ e) (2 * y + (W.baseChange L).a₁ * x + (W.baseChange L).a₃) =
          2 * (σ ^ e) y + (W.baseChange L).a₁ * (σ ^ e) x + (W.baseChange L).a₃ := by
        rw [map_add, map_add, map_mul, map_mul, h_loc_8215, h_loc_6846, AlgEquiv.commutes, AlgEquiv.commutes,
          map_ofNat]
      rw [h_loc_22393] at kX
      rw [h_le_990] at kY
      have h_loc_20453 := (h_loc_11950 x y h hR).1
      have h_loc_16712 := (h_loc_11950 x y h hR).2
      have h_ne_zero_1251 : w.valuation L (12 * x + (W.baseChange L).b₂) ≠ 0 := by simpa using h_loc_24386
      rcases he with rfl | rfl
      ·
        have h_loc_18144 : IsCoprime ((2 : ℤ) ^ a) 3 := IsCoprime.pow_left ⟨-1, 1, by norm_num⟩
        have h_loc_2117 : (2 : ℤ) ^ a ∣ 4 * c * 3 := by
          have : (4 * c * 3 : ℤ) = 12 * c := by ring
          rw [this]; exact_mod_cast hda
        have h_loc_19758 : (2 : ℤ) ^ a ∣ 4 * c := h_loc_18144.dvd_of_dvd_mul_right h_loc_2117
        have h_loc_7307 : ¬ (2 : ℤ) ^ a ∣ 6 * c := fun abv_100 => h_arg_1586 (by
          rw [pow_succ]
          exact dvd_trans (mul_dvd_mul abv_100 (dvd_refl _)) ⟨1, by push_cast; ring⟩)
        have hX1 : w.valuation L (ζ ^ ((2 : ℕ) * (2 * c) : ℤ) - 1) < 1 :=
          (scaled_root_bound _).2.1 (by rw [h_loc_13288]; push_cast; convert h_loc_19758 using 1; ring)
        have h12 : w.valuation L (ζ ^ (12 * c) - 1) < 1 :=
          (scaled_root_bound _).2.1 (by rw [h_loc_13288]; exact_mod_cast hda)
        have abv_100 : w.valuation L (ζ ^ (6 * c) - 1) = 1 :=
          (scaled_root_bound _).2.2 (by rw [h_loc_13288]; exact_mod_cast h_loc_7307)
        have h_le_6454 : w.valuation L (ζ ^ ((2 : ℕ) * (3 * c) : ℤ) - (-1)) < 1 := by
          have e2 : ζ ^ (12 * c) - 1 =
              (ζ ^ (6 * c) - 1) * (ζ ^ ((2 : ℕ) * (3 * c) : ℤ) - (-1)) := by
            have : ζ ^ (12 * c) = ζ ^ (6 * c) * ζ ^ (6 * c) := by
              rw [← zpow_add₀ (by rintro rfl; simp at hζ)]; ring_nf
            rw [this]; push_cast; ring_nf
          rw [e2, map_mul, abv_100, one_mul] at h12
          exact h12
        have total_degree_X_and_coeff_le_one := valuation_approximation_trans w h_loc_24386 kX hX1
        have weierstrass_coordinate_data := valuation_approximation_trans w h_mem_1528 kY h_le_6454
        have h' : (W.baseChange L).toAffine.Nonsingular x ((W.baseChange L).toAffine.negY x y) :=
          (Affine.nonsingular_neg x y).mpr h
        have hR' : p • (Affine.Point.some x ((W.baseChange L).toAffine.negY x y) h' :
            (W.baseChange L).toAffine.Point) = 0 := by
          rw [← Affine.Point.neg_some h, smul_neg, hR, neg_zero]
        refine (hInj L (W.baseChange L) w p _ _ _ _ h_loc_21802 h' h_ne_zero_538 hp h_loc_6545 h_le_4530 h_loc_1203 hR' ?_ ?_).1
        · have spe_100 : 12 * ((σ ^ 2) x - x) = 12 * (σ ^ 2) x + (W.baseChange L).b₂ -
              1 * (12 * x + (W.baseChange L).b₂) := by ring
          have hlt := pow_lt_pow_of_ne_zero total_degree_X_and_coeff_le_one 6 (by norm_num)
          rw [← map_pow, ← map_pow, h_loc_20453] at hlt
          rw [spe_100]
          exact hlt
        · have spe_100 : 2 * ((σ ^ 2) y - (W.baseChange L).toAffine.negY x y) +
              (W.baseChange L).a₁ * ((σ ^ 2) x - x) =
              2 * (σ ^ 2) y + (W.baseChange L).a₁ * (σ ^ 2) x + (W.baseChange L).a₃ -
                (-1) * (2 * y + (W.baseChange L).a₁ * x + (W.baseChange L).a₃) := by
            simp only [Affine.negY]; ring
          have hlt := pow_lt_pow_of_ne_zero weierstrass_coordinate_data 4 (by norm_num)
          rw [← map_pow, ← map_pow, h_loc_16712] at hlt
          rw [spe_100]
          exact hlt
      ·
        have h_loc_22032 : IsCoprime ((3 : ℤ) ^ a) 4 := IsCoprime.pow_left ⟨-1, 1, by norm_num⟩
        have h_loc_2117 : (3 : ℤ) ^ a ∣ 3 * c * 4 := by
          have : (3 * c * 4 : ℤ) = 12 * c := by ring
          rw [this]; exact_mod_cast hda
        have hlo_173 : (3 : ℤ) ^ a ∣ 3 * c := h_loc_22032.dvd_of_dvd_mul_right h_loc_2117
        have hX1 : w.valuation L (ζ ^ ((3 : ℕ) * (2 * c) : ℤ) - 1) < 1 :=
          (scaled_root_bound _).2.1 (by rw [h_loc_13288]; push_cast; exact dvd_trans hlo_173 ⟨2, by ring⟩)
        have h_le_6454 : w.valuation L (ζ ^ ((3 : ℕ) * (3 * c) : ℤ) - 1) < 1 :=
          (scaled_root_bound _).2.1 (by rw [h_loc_13288]; push_cast; exact dvd_trans hlo_173 ⟨3, by ring⟩)
        have total_degree_X_and_coeff_le_one := valuation_approximation_trans w h_loc_24386 kX hX1
        have weierstrass_coordinate_data := valuation_approximation_trans w h_mem_1528 kY h_le_6454
        refine (hInj L (W.baseChange L) w p _ _ _ _ h_loc_21802 h h_ne_zero_538 hp h_loc_6545 h_le_4530 h_loc_1203 hR ?_ ?_).1
        · have spe_100 : 12 * ((σ ^ 3) x - x) = 12 * (σ ^ 3) x + (W.baseChange L).b₂ -
              1 * (12 * x + (W.baseChange L).b₂) := by ring
          have hlt := pow_lt_pow_of_ne_zero total_degree_X_and_coeff_le_one 6 (by norm_num)
          rw [← map_pow, ← map_pow, h_loc_20453] at hlt
          rw [spe_100]
          exact hlt
        · have spe_100 : 2 * ((σ ^ 3) y - y) + (W.baseChange L).a₁ * ((σ ^ 3) x - x) =
              2 * (σ ^ 3) y + (W.baseChange L).a₁ * (σ ^ 3) x + (W.baseChange L).a₃ -
                1 * (2 * y + (W.baseChange L).a₁ * x + (W.baseChange L).a₃) := by ring
          have hlt := pow_lt_pow_of_ne_zero weierstrass_coordinate_data 4 (by norm_num)
          rw [← map_pow, ← map_pow, h_loc_16712] at hlt
          rw [spe_100]
          exact hlt

end Corollaries_1
