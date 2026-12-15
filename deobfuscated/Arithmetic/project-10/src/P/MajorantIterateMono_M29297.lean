module
public import P.NumberFieldPolynomialCondition_M04412

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.FiniteIndexData
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.V.ArithmeticReduction

variable {G : ℕ → ℕ}

private theorem prime_power_window_bounds_1 (hG : Num_100 G) (b : ℕ) : b ≤ G b :=
  calc b ≤ b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

private theorem maj_100 (hG : Num_100 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' :=
  (Function.monotone_iterate_of_id_le (fun b => prime_power_window_bounds_1 hG b) hij b).trans (hG.1.iterate j hb)

private theorem le_iterate_of_le_of_le (hG : Num_100 G) {i j b b' x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j)
    (hb : b ≤ b') : x ≤ G^[j] b' :=
  hx.trans (maj_100 hG hij hb)

private theorem iterate_add_two_sq_le_next (hG : Num_100 G) (i b : ℕ) : (G^[i] b + 2) ^ 2 ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 _)

private theorem add_le_iterate_succ_of_le_iterate_2 (hG : Num_100 G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x + y ≤ G^[max i j + 1] b := by
  have hx' := le_iterate_of_le_of_le hG hx (le_max_left i j) le_rfl
  have hy' := le_iterate_of_le_of_le hG hy (le_max_right i j) le_rfl
  have := iterate_add_two_sq_le_next hG (max i j) b
  nlinarith

private theorem iterate_mul_iterate_le_succ (hG : Num_100 G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x * y ≤ G^[max i j + 1] b := by
  have hx' := le_iterate_of_le_of_le hG hx (le_max_left i j) le_rfl
  have hy' := le_iterate_of_le_of_le hG hy (le_max_right i j) le_rfl
  have := iterate_add_two_sq_le_next hG (max i j) b
  nlinarith [Nat.mul_le_mul hx' hy']

private theorem common_iterate_bound (hG : Num_100 G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x ^ y ≤ G^[max i j + 1] b := by
  have hx' := le_iterate_of_le_of_le hG hx (le_max_left i j) le_rfl
  have hy' := le_iterate_of_le_of_le hG hy (le_max_right i j) le_rfl
  rw [Function.iterate_succ_apply']
  calc x ^ y ≤ (G^[max i j] b + 2) ^ y := Nat.pow_le_pow_left (by omega) y
    _ ≤ (G^[max i j] b + 2) ^ (G^[max i j] b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ _ := hG.2 _

private theorem max_le_iterate_max_1 (hG : Num_100 G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    max x y ≤ G^[max i j] b :=
  max_le (le_iterate_of_le_of_le hG hx (le_max_left i j) le_rfl)
    (le_iterate_of_le_of_le hG hy (le_max_right i j) le_rfl)

private theorem weighted_sum_le_second_iterate (hG : Num_100 G) {k : ℕ} (hk : k ≤ 6 ^ 6) (b : ℕ) : k ≤ G^[2] b := by
  have h4 : 4 ≤ G b :=
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G b := hG.2 b
  exact hk.trans ((hG.2 4).trans (hG.1 h4))

private theorem mem_binary_padic_weight_filtration_of_le {p : ℕ} {ι K : Type} [CommRing K] {dep : ι → ℕ} {ω : ι → ℝ} {x y : ℝ}
    {Q : Pol_101 K dep} (hQ : Q ∈ weight_filtration_1 p dep K ω x) (h : x ≤ y) : Q ∈ weight_filtration_1 p dep K ω y := by
  rw [weight_filtration_1, mem_restrictSupport_iff] at hQ ⊢
  exact fun a ha => le_trans (hQ ha) h

private theorem not_dvd_of_nat_abs_lt {p : ℕ} {z : ℤ} (hz : z ≠ 0) (h : z.natAbs < p) :
    ¬ (p : ℤ) ∣ z := by
  intro hd
  have hd' := Int.natAbs_dvd_natAbs.2 hd
  rw [Int.natAbs_natCast] at hd'
  exact absurd (Nat.le_of_dvd (Int.natAbs_pos.2 hz) hd') (not_le.2 h)

theorem arithmetic_coeff_bound_holds : arithmetic_vanishing_of_lift_and_relation := by
  intro hom loc G G' hGG' univ γ Φ B _ _ _ s 𝓜 g hs h_arg_14705
  classical
  have hG := hGG'.1
  obtain ⟨g₁, ρ, h_loc_5280, hU⟩ := univ γ Φ B s 𝓜 g h_arg_14705
  have hsg : s ≤ G^[0] g := by have := h_arg_14705.1; simp only [Function.iterate_zero_apply]; omega
  have hBg : Fintype.card B ≤ G^[0] g := by
    have := h_arg_14705.1; simp only [Function.iterate_zero_apply]; omega
  have hg₁ : g₁ ≤ G^[1] g := (Nat.le_add_right _ _).trans h_loc_5280
  have hρ : ρ ≤ G^[1] g := (Nat.le_add_left _ _).trans h_loc_5280
  have hE := iterate_mul_iterate_le_succ hG (iterate_mul_iterate_le_succ hG (iterate_mul_iterate_le_succ hG
    (weighted_sum_le_second_iterate hG (k := 100) (by norm_num) g) hBg) (iterate_mul_iterate_le_succ hG (add_le_iterate_succ_of_le_iterate_2 hG hρ
      (weighted_sum_le_second_iterate hG (k := 1) (by norm_num) g)) (common_iterate_bound hG hg₁ hsg)))
    (common_iterate_bound hG (iterate_mul_iterate_le_succ hG (iterate_mul_iterate_le_succ hG
      (weighted_sum_le_second_iterate hG (k := 2000) (by norm_num) g) hg₁)
      (common_iterate_bound hG hsg (weighted_sum_le_second_iterate hG (k := 3) (by norm_num) g))) hsg)
  have hc' : 100 * Fintype.card B * ((ρ + 1) * g₁ ^ s) * (2000 * g₁ * s ^ 3) ^ s < 2 ^ G^[6] g :=
    (le_iterate_of_le_of_le hG hE (by norm_num) le_rfl).trans_lt Nat.lt_two_pow_self
  generalize h_loc_13171 : G^[6] g = C at hc'
  have hD {b : ℕ} (hb : g ≤ b) := iterate_mul_iterate_le_succ hG (iterate_mul_iterate_le_succ hG (iterate_mul_iterate_le_succ hG
    (weighted_sum_le_second_iterate hG (k := 27) (by norm_num) b) (le_iterate_of_le_of_le hG hg₁ le_rfl hb))
    (common_iterate_bound hG (le_iterate_of_le_of_le hG hsg le_rfl hb) (weighted_sum_le_second_iterate hG (k := 2)
      (by norm_num) b)))
    (iterate_mul_iterate_le_succ hG (weighted_sum_le_second_iterate hG (k := 4) (by norm_num) b)
      (le_iterate_of_le_of_le hG h_loc_13171.ge le_rfl hb))
  refine ⟨27 * g₁ * s ^ 2 * (4 * C), 4 * C, ?_, fun l => ?_⟩
  · have h_loc_1476 := add_le_iterate_succ_of_le_iterate_2 hG (hD le_rfl) (iterate_mul_iterate_le_succ hG
      (weighted_sum_le_second_iterate hG (k := 4) (by norm_num) g) h_loc_13171.ge)
    exact (le_iterate_of_le_of_le hG h_loc_1476 (by norm_num) le_rfl).trans (hGG'.2 g)
  have hl : g ≤ g + l := Nat.le_add_right g l
  have hll : l ≤ G^[0] (g + l) := by simp only [Function.iterate_zero_apply]; omega
  have exists_bounded_automorphy_factor_1 := le_iterate_of_le_of_le hG hsg le_rfl hl
  have h_le_1259 := le_iterate_of_le_of_le hG h_loc_13171.ge le_rfl hl
  have h1 := weighted_sum_le_second_iterate hG (k := 1) (by norm_num) (g + l)
  have h2 := weighted_sum_le_second_iterate hG (k := 2) (by norm_num) (g + l)
  have h_loc_22351 := iterate_mul_iterate_le_succ hG (weighted_sum_le_second_iterate hG (k := 4) (by norm_num) (g + l)) h_le_1259
  have h_loc_3173 := common_iterate_bound hG h2 hll
  have hW := add_le_iterate_succ_of_le_iterate_2 hG (iterate_mul_iterate_le_succ hG (iterate_mul_iterate_le_succ hG h_loc_3173 exists_bounded_automorphy_factor_1)
    (add_le_iterate_succ_of_le_iterate_2 hG hll h_loc_22351)) h_loc_22351
  have hK := max_le_iterate_max_1 hG (iterate_mul_iterate_le_succ hG exists_bounded_automorphy_factor_1 (add_le_iterate_succ_of_le_iterate_2 hG (add_le_iterate_succ_of_le_iterate_2 hG hll h_loc_22351)
    h1)) (max_le_iterate_max_1 hG (add_le_iterate_succ_of_le_iterate_2 hG (hD hl) (iterate_mul_iterate_le_succ hG
      (weighted_sum_le_second_iterate hG (k := 4) (by norm_num) (g + l)) hW)) (iterate_mul_iterate_le_succ hG h2 h_loc_3173))
  have h_loc_18800 := add_le_iterate_succ_of_le_iterate_2 hG (add_le_iterate_succ_of_le_iterate_2 hG (add_le_iterate_succ_of_le_iterate_2 hG h_loc_3173 h1) hW) hK
  refine ⟨2 ^ l + 1, 2 ^ l * s * (l + 4 * C) + 4 * C,
    max (s * (l + 4 * C + 1))
      (max (27 * g₁ * s ^ 2 * (4 * C) + 4 * (2 ^ l * s * (l + 4 * C) + 4 * C)) (2 * 2 ^ l)),
    (le_iterate_of_le_of_le hG h_loc_18800 (by norm_num) le_rfl).trans (hGG'.2 _), Nat.succ_pos _,
    fun A I hI p _ hp c hc => ?_⟩
  have hk := lt_of_le_of_lt (le_max_left _ _) hp
  have h_loc_15843 := lt_of_le_of_lt (le_max_right _ _) hp
  have hp2 : 2 * 2 ^ l ≤ p := ((le_max_right _ _).trans (le_max_right _ _)).trans hk.le
  obtain ⟨𝒜, h_arg_12985, h_arg_6332, M, hM⟩ := hU I hI (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) c hc
  obtain ⟨Q, h_ne_zero_368, h_loc_7783, hQ⟩ :=
    loc p (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) 𝒜 Φ B s g₁ ρ l C M (RingHom.id _) hs hp2 hc'
  have hR : ((27 * g₁ * s ^ 2 * (4 * C) + 4 * (2 ^ l * s * (l + 4 * C) + 4 * C) : ℕ) : ℝ) ≤
      ((max (s * (l + 4 * C + 1))
        (max (27 * g₁ * s ^ 2 * (4 * C) + 4 * (2 ^ l * s * (l + 4 * C) + 4 * C)) (2 * 2 ^ l)) : ℕ) :
        ℝ) :=
    Nat.cast_le.2 ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨Q, h_ne_zero_368, mem_binary_padic_weight_filtration_of_le h_loc_7783 (Nat.cast_le.2 (le_max_left _ _)), fun κ hκ => ?_⟩
  have form := hom γ Φ B s 𝓜 I hI p c hc 𝒜 g₁ ρ M hM l (2 ^ l) (27 * g₁ * s ^ 2 * (4 * C))
    (4 * (2 ^ l * s * (l + 4 * C) + 4 * C)) Q κ
  obtain ⟨hA, ⟨he, hε, hN⟩ | ⟨he, hε, hN⟩ | ⟨hε, hN⟩⟩ := hκ
  · obtain ⟨R, h_loc_13445, hF⟩ := form (by rw [he, hε, hN, zero_mul]; exact (hQ κ.frame).1)
    exact ⟨R, mem_binary_padic_weight_filtration_of_le h_loc_13445 hR, hF⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 he
    have hpi : ¬ (p : ℤ) ∣ κ.e i := not_dvd_of_nat_abs_lt hi (lt_of_le_of_lt (hA i) h_loc_15843)
    obtain ⟨R, h_loc_13445, hF⟩ := form (by rw [hε, hN]; exact (hQ κ.frame).2.1 κ.e ⟨i, hpi⟩)
    exact ⟨R, mem_binary_padic_weight_filtration_of_le h_loc_13445 hR, hF⟩
  · obtain ⟨R, h_loc_13445, hF⟩ := form (by rw [hε, hN]; exact (hQ κ.frame).2.2 κ.e)
    exact ⟨R, mem_binary_padic_weight_filtration_of_le h_loc_13445 hR, hF⟩

end w_arith.V.EffectiveForm_1.FiniteIndexData
