module
public import P.TorsionValue_M53530

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm

private lemma exists_torsion_bound_parameters (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∃ n s k, torsion_bound_condition_1 p n s k ∧ k = if p % 3 = 2 then 2 else 10 := by
  have h3 : p % 3 = 1 ∨ p % 3 = 2 := by
    have : p % 3 ≠ 0 := by
      intro h
      have := (Nat.Prime.eq_one_or_self_of_dvd hp 3 (Nat.dvd_of_mod_eq_zero h))
      omega
    omega
  have h2 : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  obtain ⟨n, hn, h_loc_9582⟩ : ∃ n, (n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) ∧ 8 ∣ n + p := by
    have : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
    rcases this with h | h | h | h
    · exact ⟨7, by omega, by omega⟩
    · exact ⟨13, by omega, by omega⟩
    · exact ⟨19, by omega, by omega⟩
    · exact ⟨1, by omega, by omega⟩
  rcases h3 with h | h
  · exact ⟨n, 17, 10, ⟨hn, h_loc_9582, Or.inr ⟨h, rfl, rfl⟩⟩, by simp [h]⟩
  · exact ⟨n, 1, 2, ⟨hn, h_loc_9582, Or.inl ⟨h, rfl, rfl⟩⟩, by simp [h]⟩

private lemma exists_absolute_value_extension {F : Type} [Field F] (φ : F →+* ℂ) :
    ∃ ι : AlgebraicClosure F →+* ℂ, ∀ x, ι (algebraMap F _ x) = φ x := by
  let _ : Algebra F ℂ := φ.toAlgebra
  refine ⟨(IsAlgClosed.lift : AlgebraicClosure F →ₐ[F] ℂ).toRingHom, fun x => ?_⟩
  exact (IsAlgClosed.lift : AlgebraicClosure F →ₐ[F] ℂ).commutes x

private lemma map_j_invariants {F : Type} [Field F] (W : WeierstrassCurve F) (φ : F →+* ℂ) (hΔ : W.Δ ≠ 0) :
    φ W.c₄ ^ 3 ≠ φ W.c₆ ^ 2 ∧
      φ (jInv_1 W) = 1728 * φ W.c₄ ^ 3 / (φ W.c₄ ^ 3 - φ W.c₆ ^ 2) := by
  have hrel : 1728 * W.Δ = W.c₄ ^ 3 - W.c₆ ^ 2 := W.c_relation
  have h_loc_22248 : 1728 * φ W.Δ = φ W.c₄ ^ 3 - φ W.c₆ ^ 2 := by
    have := congrArg φ hrel
    simp only [map_mul, map_sub, map_pow, map_ofNat] at this
    exact this
  have hD : φ W.Δ ≠ 0 := (map_ne_zero φ).mpr hΔ
  have eva_108 : φ W.c₄ ^ 3 - φ W.c₆ ^ 2 ≠ 0 := by
    rw [← h_loc_22248]; exact mul_ne_zero (by norm_num) hD
  refine ⟨fun h => eva_108 (by rw [h, sub_self]), ?_⟩
  rw [← h_loc_22248, jInv_1, map_div₀, map_pow]
  field_simp

private lemma quadratic_root_cases {r u v : ℂ} (h : r ^ 2 - (u + v) * r + u * v = 0) :
    r = u ∨ r = v := by
  have : (r - u) * (r - v) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

private def weierstrass_index (k : ℕ) : ℕ := 2 ^ 2 ^ k

private lemma weierstrass_degree_bound_eq_index : weierstrass_degree_bound_1 = weierstrass_index 160 := rfl

private lemma weierstrass_index_ge_twenty (k : ℕ) (hk : 3 ≤ k) : 20 ≤ weierstrass_index k := by
  unfold weierstrass_index
  have h1 : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have h2 : 2 ^ 2 ^ 3 ≤ 2 ^ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h1
  calc 20 ≤ 2 ^ 2 ^ 3 := by norm_num
    _ ≤ 2 ^ 2 ^ k := h2

private lemma twenty_le_of_weierstrass_degree_bound {p : ℕ} (h : weierstrass_degree_bound_1 ≤ p) : 20 ≤ p := by
  rw [weierstrass_degree_bound_eq_index] at h
  have := weierstrass_index_ge_twenty 160 (by norm_num)
  omega

private lemma log_pow_ge_hundred {p : ℕ} (h : 20 ≤ p) : (100 : ℝ) ≤ log p ^ 20 := by
  have h2 : (2 : ℝ) ≤ log p := by
    have h_lt_382 : log (16 : ℝ) ≤ log p :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 16 ≤ p))
    have : log (16 : ℝ) = 4 * log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_gt_d9
    linarith
  calc (100 : ℝ) ≤ 2 ^ 20 := by norm_num
    _ ≤ log p ^ 20 := pow_le_pow_left₀ (by norm_num) h2 20

private lemma neg_one_action_on_period_coordinates (h_le_1485 : weierstrass_character_condition_1) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (h_le_6587 : 20 ≤ p)
    (h_loc_3528 : torsion_bound_condition_1 p n s k) (hκ : modular_weight_condition_1 n κ) (hρ : representation_condition ρ) (τ : ℍ) :
    tensor_action_1 ρ (-1) (period_coordinate_value κ τ) = period_coordinate_value κ τ := by
  have hk : Even k := by
    rcases h_loc_3528.2.2 with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> decide
  have hT := (h_le_1485 p n s k κ ρ h_le_6587 h_loc_3528 hκ hρ).1 (-1) τ
  have is_unit_of_matrix_base_change : SpecialLinearGroup.map (Int.castRingHom (ZMod p)) (-1 : SL(2, ℤ)) = -1 := by
    simp
  have h_le_8739 : ModularForm.eta (τ : ℂ) ^ s ≠ 0 := pow_ne_zero _ (ModularForm.eta_ne_zero τ.im_pos)
  funext x
  have h := hT x
  rw [is_unit_of_matrix_base_change, ModularForm.SL_slash_apply] at h
  have eval2_smul_of_is_homogeneous : ((-1 : SL(2, ℤ)) • τ) = τ := by
    rw [show (-1 : SL(2, ℤ)) = -(1 : SL(2, ℤ)) by rfl, ModularGroup.SL_neg_smul, one_smul]
  have hden : UpperHalfPlane.denom ((-1 : SL(2, ℤ)) : GL (Fin 2) ℝ) τ = -1 := by
    simp [UpperHalfPlane.denom]
  rw [eval2_smul_of_is_homogeneous, hden] at h
  have ten_101 : ((-1 : ℂ)) ^ (-(k : ℤ)) = 1 := by
    rw [_root_.zpow_neg, Even.neg_one_zpow (by exact_mod_cast hk), inv_one]
  rw [ten_101, mul_one] at h
  have coefficient_linear_map_3 : tensor_action_1 ρ (-1) (torsion_coordinate_value κ s τ) x =
      tensor_action_1 ρ (-1) (period_coordinate_value κ τ) x * ModularForm.eta (τ : ℂ) ^ s := by
    simp only [tensor_action_1, torsion_coordinate_value, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [coefficient_linear_map_3, torsion_coordinate_value] at h
  exact (mul_right_cancel₀ h_le_8739 h).symm

theorem dedekind_curve_relation_1 : modular_arithmetic_condition_1 := by
  intro h_loc_24298 h_arg_8610 h_le_1485 h_arg_12541 h_loc_6447 h_loc_2605 filtered_interpolant h_loc_24474 h_loc_16694 h_loc_18763 h_arg_5375 h_loc_23090 F _ _ W p T hΔ hp h_le_2507
    hd h_loc_11950 hnot h_le_562
  have : Fact p.Prime := ⟨hp⟩
  have h_le_6587 : 20 ≤ p := twenty_le_of_weierstrass_degree_bound h_le_2507
  have h5 : 5 ≤ p := by omega
  obtain ⟨n, s, k, h_loc_3528, hk⟩ := exists_torsion_bound_parameters p hp h5
  have hn := h_loc_3528.1
  obtain ⟨κ, hκ⟩ := h_loc_24298 n hn
  obtain ⟨ρ, hρ⟩ := h_arg_8610 p h5
  have h_le_7061 : torsion_pair_condition W p T := ⟨h_loc_11950, hnot, h_le_562⟩
  obtain ⟨x, y, hxy⟩ := h_loc_6447 F W p T hΔ hp h5 h_le_7061
  rcases h_loc_2605 F W p n s k κ ρ T hΔ h_le_2507 h_loc_3528 hκ hρ h_le_7061 with hθ | house_zero_2
  · right
    rw [← hk]
    exact hθ
  left
  have place : ∀ φ : F →+* ℂ, ∃ (τ : ℍ) (μ : ℂ) (J : Matrix (Fin 2) (Fin 2) (ZMod p))
      (a b : Fin 2 → ZMod p) (c : ZMod p), τ ∈ ModularGroup.fd ∧ vojta_estimate_condition (φ W.c₄) (φ W.c₆) τ μ ∧
      log (max 1 ‖φ (jInv_1 W)‖) ≤ 7 * τ.im + 100 ∧ c ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧ a ᵥ* J = c • a ∧
      b ᵥ* J = -c • b ∧ φ x = torsion_value τ a + torsion_value τ b ∧ φ y = torsion_value τ a * torsion_value τ b ∧
      representation_transform ρ J (period_coordinate_value κ τ) = 0 := by
    intro φ
    obtain ⟨ι, hι⟩ := exists_absolute_value_extension φ
    obtain ⟨eva_108, hj⟩ := map_j_invariants W φ hΔ
    obtain ⟨τ, μ, hfd, orbit_height, -, exh_100⟩ := h_arg_12541 (φ W.c₄) (φ W.c₆) eva_108
    have h_loc_19431 : vojta_estimate_condition (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ := by
      rw [hι, hι]; exact orbit_height
    obtain ⟨J, a, b, c, hc, ha, hb, haJ, h_loc_21236, hra, computability_principle_3, hs0⟩ := house_zero_2 ι τ μ h_loc_19431
    refine ⟨τ, μ, J, a, b, c, hfd, orbit_height, by rw [hj]; exact exh_100, hc, ha, hb, haJ, h_loc_21236, ?_, ?_, hs0⟩
    · rw [← hι, hxy.1, map_add, hra, computability_principle_3]
    · rw [← hι, hxy.2, map_mul, hra, computability_principle_3]
  apply h_loc_23090 F W p T x y hΔ hp h_le_2507 h_le_7061 hxy
  · rintro w hw hwp ⟨hx, hy⟩
    obtain ⟨φ⟩ := (inferInstance : Nonempty (F →+* ℂ))
    obtain ⟨τ, μ, J, a, b, c, -, orbit_height, -, hc, ha, hb, haJ, h_loc_21236, hsx, hsy, hs0⟩ := place φ
    exact filtered_interpolant p n s k κ ρ J a b c F W φ τ μ x y w h_le_2507 h_loc_3528 hκ hρ hΔ hc ha hb haJ h_loc_21236 orbit_height hsx hsy
      hw hwp hx hy hs0
  · intro w hw hwp
    exact h_loc_24474 F W p T x y w hΔ hp h_le_6587 hd h_le_7061 hxy hw hwp
  · intro φ r hr
    obtain ⟨τ, μ, J, a, b, c, hfd, orbit_height, -, hc, ha, hb, -, -, hsx, hsy, -⟩ := place φ
    obtain ⟨eva_108, hj⟩ := map_j_invariants W φ hΔ
    rw [hsx, hsy] at hr
    rw [hj]
    rcases quadratic_root_cases hr with rfl | rfl
    · exact h_arg_5375 p τ _ _ μ _ h5 hfd orbit_height eva_108 ha
    · exact h_arg_5375 p τ _ _ μ _ h5 hfd orbit_height eva_108 hb
  · intro φ
    obtain ⟨τ, μ, J, a, b, c, hfd, orbit_height, exh_100, hc, ha, hb, haJ, h_loc_21236, hsx, hsy, hs0⟩ := place φ
    obtain ⟨eva_108, hj⟩ := map_j_invariants W φ hΔ
    by_cases hy : log p ^ 20 ≤ τ.im
    · right
      by_cases ha0 : a 0 = 0
      · refine ⟨torsion_value τ a, by rw [hsx, hsy]; ring, ?_⟩
        have hl : torsion_value τ a = torsion_value τ (![0, 1] : Fin 2 → ZMod p) := by
          simp [torsion_value, ha0]
        rw [hl, hj]
        exact h_loc_18763 p τ _ _ μ h5 hfd orbit_height eva_108
      by_cases analytic_polynomial_condition_of_special_linear : b 0 = 0
      · refine ⟨torsion_value τ b, by rw [hsx, hsy]; ring, ?_⟩
        have hl : torsion_value τ b = torsion_value τ (![0, 1] : Fin 2 → ZMod p) := by
          simp [torsion_value, analytic_polynomial_condition_of_special_linear]
        rw [hl, hj]
        exact h_loc_18763 p τ _ _ μ h5 hfd orbit_height eva_108
      have hneg : ρ (-1) * ρ (-1) = 1 := by rw [← map_mul]; simp
      exact absurd hs0 (h_loc_16694 p n κ ρ J a b c τ h_le_2507 hn hκ hρ hneg
        (neg_one_action_on_period_coordinates h_le_1485 p n s k κ ρ h_le_6587 h_loc_3528 hκ hρ τ) hc ha hb haJ h_loc_21236 ha0 analytic_polynomial_condition_of_special_linear hfd hy)
    · left
      push Not at hy
      have := log_pow_ge_hundred h_le_6587
      linarith

end Corollaries_1
