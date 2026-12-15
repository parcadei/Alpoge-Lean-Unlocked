module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100.valuation_extension_property_5


theorem small_parameter_product_bound {G A ρ o extension_set_of_finset θ e κ c : ℝ} (hG : 7 ≤ G) (hA : 1 ≤ A) (h_subset_71 : A ≤ G) (hρ : 2 ≤ ρ)
    (h_le_3600 : ρ ≤ G) (ho : 0 < o) (h_le_5981 : G⁻¹ ≤ o) (h_arg_4190 : o ≤ ρ⁻¹) (extension_size_le : 100 ≤ extension_set_of_finset) (hθ : 0 < θ)
    (h_lt_3 : θ ≤ ρ) (h_loc_96 : θ ≤ 4 * extension_set_of_finset * o) (he : 0 ≤ e) (hκ : 0 ≤ κ)
    (hX : e + 2 * κ ≤ ((200 * G ^ 9)⁻¹) ^ 4) (hc : 300 ≤ c) :
    let t := G ^ 6; let r := 2 * G ^ 2; let r' := 4 * G ^ 7; let ε := (100 * G ^ 3)⁻¹
    let γ := c * extension_set_of_finset * ρ ^ 2 * o
    (A * ρ) ^ 2 / (2 * t) + (e + κ) + 8 * A * ρ * θ ≤ A * γ ∧
    r * √(2 * (e + κ)) + ε + A * θ * (10 * ρ + 5 * θ) ≤ A * γ ∧
    2 * (r' + 1) * √(e + 2 * κ) + κ + r' * √(2 * (e + κ)) + A * θ * (10 * ρ + 5 * θ) ≤ A * γ ∧
    (A * (ρ + θ) + r) ^ 2 / (2 * t) + 4 * ε + 5 * r * √(r' + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ) + κ +
      (r + 2 * (ρ + θ)) * √(2 * (e + κ)) + A * θ * (20 * ρ + 10 * θ) ≤ A * γ ∧
    2 * ρ * (e + 2 * θ) ≤ γ ∧
    2 * ρ * ((ρ + θ + r) ^ 2 / (2 * t) + 4 * ε + 5 * r * √(r' + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ) + κ +
      (r + 2 * (ρ + θ)) * √(2 * (e + κ)) + 10 * θ * (ρ + θ + 1)) ≤ γ := by
  intro t r r' ε γ
  have ht : t = G ^ 6 := rfl
  have hr : r = 2 * G ^ 2 := rfl
  have hr' : r' = 4 * G ^ 7 := rfl
  have hε : ε = (100 * G ^ 3)⁻¹ := rfl
  have hγ : γ = c * extension_set_of_finset * ρ ^ 2 * o := rfl
  clear_value t r r' ε γ
  subst ht hr hr' hε hγ
  have hne_106 : 0 < G := by linarith
  have h_ne_zero_861 : 0 < A := by linarith
  have h_lt_505 : 0 < ρ := by linarith
  have h_loc_15926 : 0 < extension_set_of_finset := by linarith
  have h_le_5313 : θ ≤ G := h_lt_3.trans h_le_3600
  have intermediate_field_integrality_33 : 0 < 2 * G ^ 6 := by have := pow_pos hne_106 6; linarith
  have h7 : 1 ≤ G ^ 7 := one_le_pow₀ (by linarith)
  have h_le_5658 : 7 * G ≤ G ^ 2 := by linarith [mul_le_mul_of_nonneg_right hG hne_106.le]
  obtain ⟨u, h_arg_9824⟩ : ∃ u : ℝ, u = G⁻¹ := ⟨_, rfl⟩
  rw [← h_arg_9824] at h_le_5981
  have hu0 : 0 < u := by rw [h_arg_9824]; exact inv_pos.mpr hne_106
  have hu : G * u = 1 := by rw [h_arg_9824]; exact mul_inv_cancel₀ hne_106.ne'
  have ten_101 : ∀ n : ℕ, (G * u) ^ n = 1 := fun n => by rw [hu, one_pow]
  have h_loc_24676 : 7 * u ≤ 1 := by linarith [mul_le_mul_of_nonneg_right hG hu0.le]
  have hu1 : u ≤ 1 := by linarith
  have hu2 : u ^ 2 ≤ u := by linarith [mul_le_mul_of_nonneg_left hu1 hu0.le]
  have hu3 : u ^ 3 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
  have h_loc_13539 : 0 < u ^ 3 := pow_pos hu0 3
  have h_loc_24981 : (100 * G ^ 3)⁻¹ = u ^ 3 / 100 := by rw [h_arg_9824]; ring
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = u ^ 9 / 200 := ⟨_, rfl⟩
  have h_loc_21446 : (200 * G ^ 9)⁻¹ = δ := by rw [hδ, h_arg_9824]; ring
  rw [h_loc_21446] at hX
  have prime_bound_le : 0 < δ := by rw [hδ]; exact div_pos (pow_pos hu0 9) (by norm_num)
  have hδ1 : δ ≤ 1 := by
    have := pow_le_one₀ (n := 9) hu0.le hu1
    rw [hδ]; linarith
  have h_le_4667 : δ ≤ u ^ 2 := by
    have := pow_le_pow_of_le_one hu0.le hu1 (by norm_num : 2 ≤ 9)
    rw [hδ]; linarith [pow_pos hu0 9]
  have hδ2 : δ ^ 2 ≤ δ := by linarith [mul_le_mul_of_nonneg_left hδ1 prime_bound_le.le]
  have h_le_7184 : δ ^ 4 ≤ δ ^ 2 := pow_le_pow_of_le_one prime_bound_le.le hδ1 (by norm_num)
  have h_loc_24386 : 0 ≤ e + 2 * κ := by linarith
  have h_le_5798 : e + 2 * κ ≤ δ ^ 2 := hX.trans h_le_7184
  have h_loc_678 : G * δ = u ^ 8 / 200 := by rw [hδ]; linear_combination u ^ 8 / 200 * ten_101 1
  have h_loc_21014 : G ^ 2 * δ = u ^ 7 / 200 := by rw [hδ]; linear_combination u ^ 7 / 200 * ten_101 2
  have h_loc_3010 : G ^ 6 * δ = u ^ 3 / 200 := by rw [hδ]; linear_combination u ^ 3 / 200 * ten_101 6
  have h_loc_25226 : G ^ 7 * δ = u ^ 2 / 200 := by rw [hδ]; linear_combination u ^ 2 / 200 * ten_101 7
  have h_le_5565 : u ^ 7 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
  have h_le_3291 : u ^ 8 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
  have hS0 : 0 ≤ √(2 * (e + κ)) := Real.sqrt_nonneg _
  have hlo_118 : 0 ≤ √(e + 2 * κ) := Real.sqrt_nonneg _
  have hR : √(e + 2 * κ) ≤ δ :=
    calc √(e + 2 * κ) ≤ √(δ ^ 2) := Real.sqrt_le_sqrt h_le_5798
      _ = δ := Real.sqrt_sq prime_bound_le.le
  have hS : √(2 * (e + κ)) ≤ 2 * δ :=
    calc √(2 * (e + κ)) ≤ √((2 * δ) ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
      _ = 2 * δ := Real.sqrt_sq (by linarith)
  have h_mem_1528 : 0 ≤ (e + 2 * κ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg h_loc_24386 _
  have hY : (e + 2 * κ) ^ (1 / 4 : ℝ) ≤ δ :=
    calc (e + 2 * κ) ^ (1 / 4 : ℝ) ≤ (δ ^ 4) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow h_loc_24386 hX (by norm_num)
      _ = δ := by rw [← Real.rpow_natCast, ← Real.rpow_mul prime_bound_le.le]; norm_num
  have hQ : √(4 * G ^ 7 + 1) ≤ 3 * G ^ 4 :=
    calc √(4 * G ^ 7 + 1) ≤ √((3 * G ^ 4) ^ 2) := Real.sqrt_le_sqrt (by
          linarith [mul_le_mul_of_nonneg_left hG (by linarith : (0:ℝ) ≤ G ^ 7)])
      _ = 3 * G ^ 4 := Real.sqrt_sq (by positivity)
  have eval_to_adjoin : (A * ρ) ^ 2 / (2 * G ^ 6) ≤ u ^ 2 / 2 := by
    have h_le_5217 : A * ρ ≤ G * G := mul_le_mul h_subset_71 h_le_3600 h_lt_505.le hne_106.le
    have h := mul_le_mul h_le_5217 h_le_5217 (mul_pos h_ne_zero_861 h_lt_505).le (mul_pos hne_106 hne_106).le
    rw [div_le_iff₀ intermediate_field_integrality_33, show u ^ 2 / 2 * (2 * G ^ 6) = G ^ 4 by
      linear_combination G ^ 4 * ten_101 2]
    linarith
  have h_le_2142 : e + κ ≤ u ^ 2 := by linarith
  have h_le_3623 : κ ≤ u ^ 2 := by linarith
  have h_le_5371 : u ^ 3 / 100 ≤ u ^ 2 := by linarith
  have h_le_3294 : 2 * G ^ 2 * √(2 * (e + κ)) ≤ u ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hS (by positivity : (0:ℝ) ≤ 2 * G ^ 2)
    linarith
  have differential_matrix_identity_1 : 2 * (4 * G ^ 7 + 1) * √(e + 2 * κ) ≤ u ^ 2 := by
    have h := mul_le_mul (show 4 * G ^ 7 + 1 ≤ 5 * G ^ 7 by linarith) hR hlo_118 (by linarith)
    linarith
  have h_le_7107 : 4 * G ^ 7 * √(2 * (e + κ)) ≤ u ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hS (show (0:ℝ) ≤ 4 * G ^ 7 by linarith)
    linarith
  have h_loc_12167 : (A * (ρ + θ) + 2 * G ^ 2) ^ 2 / (2 * G ^ 6) ≤ 8 * u ^ 2 := by
    have h1 : A * (ρ + θ) ≤ G * (2 * G) := mul_le_mul h_subset_71 (by linarith) (by linarith) hne_106.le
    have h0 : 0 ≤ A * (ρ + θ) + 2 * G ^ 2 := by
      linarith [mul_nonneg h_ne_zero_861.le (by linarith : (0:ℝ) ≤ ρ + θ), sq_nonneg G]
    have hb : A * (ρ + θ) + 2 * G ^ 2 ≤ 4 * G ^ 2 := by linarith
    have h := mul_le_mul hb hb h0 (by positivity)
    rw [div_le_iff₀ intermediate_field_integrality_33, show 8 * u ^ 2 * (2 * G ^ 6) = 16 * G ^ 4 by
      linear_combination 16 * G ^ 4 * ten_101 2]
    linarith
  have complex_differential_factor : (ρ + θ + 2 * G ^ 2) ^ 2 / (2 * G ^ 6) ≤ 8 * u ^ 2 := by
    have h0 : 0 ≤ ρ + θ + 2 * G ^ 2 := by linarith [sq_nonneg G]
    have hb : ρ + θ + 2 * G ^ 2 ≤ 4 * G ^ 2 := by linarith
    have h := mul_le_mul hb hb h0 (by positivity)
    rw [div_le_iff₀ intermediate_field_integrality_33, show 8 * u ^ 2 * (2 * G ^ 6) = 16 * G ^ 4 by
      linear_combination 16 * G ^ 4 * ten_101 2]
    linarith
  have h_loc_9949 : 5 * (2 * G ^ 2) * √(4 * G ^ 7 + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ) ≤ u ^ 2 := by
    have h := mul_le_mul hQ hY h_mem_1528 (by positivity)
    have h' := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 10 * G ^ 2 by positivity)
    linarith
  have h_le_2653 : (2 * G ^ 2 + 2 * (ρ + θ)) * √(2 * (e + κ)) ≤ u ^ 2 := by
    have hb : 2 * G ^ 2 + 2 * (ρ + θ) ≤ 3 * G ^ 2 := by linarith
    have h := mul_le_mul hb hS hS0 (by positivity)
    linarith
  have map_mul_epsilon_eq : 2 * ρ * e ≤ u ^ 2 := by
    have h := mul_le_mul h_le_3600 (show e ≤ δ by linarith) he hne_106.le
    linarith
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = extension_set_of_finset * ρ ^ 2 * o := ⟨_, rfl⟩
  have h_mem_88 : c * extension_set_of_finset * ρ ^ 2 * o = c * K := by rw [hK]; ring
  rw [h_loc_24981, h_mem_88]
  have h_loc_8826 : 400 ≤ extension_set_of_finset * ρ ^ 2 := by
    linarith [mul_le_mul extension_size_le (show (4:ℝ) ≤ ρ ^ 2 by linarith [mul_le_mul hρ hρ (by norm_num) h_lt_505.le]) (by norm_num) h_loc_15926.le]
  have hKu : 400 * u ≤ K := by
    have h1 := mul_le_mul_of_nonneg_right h_loc_8826 hu0.le
    have h2 := mul_le_mul_of_nonneg_left h_le_5981 (mul_nonneg h_loc_15926.le (sq_nonneg ρ))
    rw [hK]; linarith
  have hK0 : 0 ≤ K := by linarith
  have h_le_7314 : ρ * θ ≤ 2 * K := by
    have h1 := mul_le_mul_of_nonneg_left h_loc_96 h_lt_505.le
    have h2 := mul_le_mul_of_nonneg_right hρ (mul_nonneg (mul_nonneg h_loc_15926.le h_lt_505.le) ho.le)
    rw [hK]; linarith
  have h_le_2074 : ρ ^ 2 * θ ≤ 4 * K := by
    have h1 := mul_le_mul_of_nonneg_left h_loc_96 (sq_nonneg ρ)
    rw [hK]; linarith
  have h_le_2020 : θ ^ 2 ≤ ρ * θ := by linarith [mul_le_mul_of_nonneg_right h_lt_3 hθ.le]
  have h_le_1519 : ρ * θ ^ 2 ≤ ρ ^ 2 * θ := by linarith [mul_le_mul_of_nonneg_left h_le_2020 h_lt_505.le]
  have h_le_4048 : A * (ρ * θ) ≤ A * (2 * K) := mul_le_mul_of_nonneg_left h_le_7314 h_ne_zero_861.le
  have h_le_1762 : A * θ ^ 2 ≤ A * (2 * K) := mul_le_mul_of_nonneg_left (h_le_2020.trans h_le_7314) h_ne_zero_861.le
  have hAK : K ≤ A * K := by linarith [mul_le_mul_of_nonneg_right hA hK0]
  have h_le_8713 : 300 * K ≤ c * K := mul_le_mul_of_nonneg_right hc hK0
  have h_le_5859 : 300 * (A * K) ≤ A * (c * K) := by
    linarith [mul_le_mul_of_nonneg_right hc (mul_nonneg h_ne_zero_861.le hK0)]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, ?_⟩
  have hB : (ρ + θ + 2 * G ^ 2) ^ 2 / (2 * G ^ 6) + 4 * (u ^ 3 / 100) +
      5 * (2 * G ^ 2) * √(4 * G ^ 7 + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ) + κ +
      (2 * G ^ 2 + 2 * (ρ + θ)) * √(2 * (e + κ)) + 10 * θ * (ρ + θ + 1) ≤
      15 * u ^ 2 + 10 * θ * (ρ + θ + 1) := by linarith
  have abv_100 := mul_le_mul_of_nonneg_left hB (by linarith : (0:ℝ) ≤ 2 * ρ)
  have h_loc_20264 : ρ * u ^ 2 ≤ u := by
    have h := mul_le_mul_of_nonneg_right h_le_3600 (sq_nonneg u)
    linarith [show G * u ^ 2 = u by linear_combination u * hu]
  linarith

end ExtendedRiemannHypothesis_1.Sub_100.valuation_extension_property_5
