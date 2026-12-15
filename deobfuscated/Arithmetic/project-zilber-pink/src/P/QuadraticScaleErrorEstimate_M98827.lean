module
public import Mathlib
public import P.ExistsIterateCloseToConstant_M47972
public import P.SevenLeScale_M02033

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

namespace com_125.FinitePrimeSets_1

theorem qua_103 {N hlo_116 T T' β ε z Λ M ana_102 int_104 fib_100 tra_130 rel_101 root_span_mod UniformBounds_1 Sym_100 fin_108 B₁ W b₁ b₂ h_arg_3051 exists_ring_maps_with_nilpotent_images err E E' δ : ℝ}
    (hN : 1 ≤ N) (hn : 1 ≤ hlo_116) (hT : 100 ≤ T) (hT' : 256 * T ^ 2 ≤ T')
    (hε : 0 ≤ ε) (hz : 0 ≤ z) (h_loc_16434 : z ≤ T) (hΛ : 0 ≤ Λ) (hM : 0 ≤ M) (hβ : 0 ≤ β)
    (h0 : 0 ≤ root_span_mod + UniformBounds_1 + 2 * B₁ - 2 * b₂ + b₁ + W + (2 * E + E' + 60 * δ) * exists_ring_maps_with_nilpotent_images)
    (hme_110 : root_span_mod ≤ N * ana_102 - N * fib_100 + N * hlo_116 * (Λ * (β / T') + 100 * ε * √z * M) + Sym_100)
    (h_loc_2730 : UniformBounds_1 ≤ N * int_104 - N * tra_130 + N * hlo_116 * (Λ * (β / T') + 100 * ε * √z * M) + fin_108)
    (hp : b₁ - 2 * b₂ ≤ N * rel_101 + hlo_116 * N * M * err + 2 * h_arg_3051 * Λ)
    (hY : h_arg_3051 ≤ 10 * T ^ 4 * (hlo_116 * N)) (hlo_166 : exists_ring_maps_with_nilpotent_images ≤ M * √(hlo_116 * N * z))
    (hE : E = 2 * (ε + 1 / T') * √(hlo_116 * N)) (hle_121 : E' = (T ^ 3)⁻¹ * √(hlo_116 * N)) (hδ : δ = T'⁻¹)
    (hlo_101 : err ≤ 1 / (4 * T)) (hle_115 : 20 * T ^ 4 * Λ ≤ β / 2) (hX : Sym_100 + fin_108 + 2 * B₁ + W ≤ N * β / 2) :
    fib_100 + tra_130 - rel_101 ≤ ana_102 + int_104 + hlo_116 * (Λ * (β / T) + 300 * ε * √z * M + M / T) + hlo_116 * β := by
  have adj_101 : 0 < T := by linarith
  have hlo_132 : 0 < T' := by have : 0 < 256 * T ^ 2 := by positivity
                              linarith
  have ha : 1 ≤ hlo_116 * N := one_le_mul_of_one_le_of_one_le hn hN
  have ha0 : 0 ≤ hlo_116 * N := by linarith
  set s := √(hlo_116 * N) with hs
  have hss : s * s = hlo_116 * N := Real.mul_self_sqrt ha0
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsa : s ≤ hlo_116 * N := by nlinarith only [hss, hs0, ha]
  have log_height_le_of_size_bound : √(hlo_116 * N * z) = s * √z := Real.sqrt_mul ha0 z
  have h_loc_8439 : 0 ≤ √z := Real.sqrt_nonneg z
  have hle_100 : √z ≤ T := Real.sqrt_le_iff.mpr ⟨adj_101.le, by nlinarith only [h_loc_16434, hT, hz]⟩
  have h_loc_16179 : 0 ≤ 2 * E + E' + 60 * δ := by rw [hE, hle_121, hδ]; positivity
  have h1 : (2 * E + E' + 60 * δ) * exists_ring_maps_with_nilpotent_images ≤ (2 * E + E' + 60 * δ) * (M * √(hlo_116 * N * z)) :=
    mul_le_mul_of_nonneg_left hlo_166 h_loc_16179
  have h_le_2297 : 60 * (s / T') ≤ 60 * ((hlo_116 * N) / T') := by
    have := div_le_div_of_nonneg_right hsa hlo_132.le
    linarith
  have h_loc_5860 : 0 ≤ M * √z := mul_nonneg hM h_loc_8439
  have h2 : (2 * E + E' + 60 * δ) * (M * √(hlo_116 * N * z)) ≤
      hlo_116 * N * (M * √z * (4 * ε + 64 / T' + (T ^ 3)⁻¹)) := by
    rw [hE, hle_121, hδ, log_height_le_of_size_bound]
    have e1 : (2 * (2 * (ε + 1 / T') * s) + (T ^ 3)⁻¹ * s + 60 * T'⁻¹) * (M * (s * √z)) =
        M * √z * ((4 * ε + 4 / T' + (T ^ 3)⁻¹) * (s * s) + 60 * (s / T')) := by ring
    rw [e1, hss]
    calc M * √z * ((4 * ε + 4 / T' + (T ^ 3)⁻¹) * (hlo_116 * N) + 60 * (s / T'))
        ≤ M * √z * ((4 * ε + 4 / T' + (T ^ 3)⁻¹) * (hlo_116 * N) + 60 * ((hlo_116 * N) / T')) :=
          mul_le_mul_of_nonneg_left (by linarith) h_loc_5860
      _ = hlo_116 * N * (M * √z * (4 * ε + 64 / T' + (T ^ 3)⁻¹)) := by ring
  have h_le_4272 : 2 * h_arg_3051 * Λ ≤ hlo_116 * N * (β / 2) := by
    have h3 : 2 * h_arg_3051 * Λ ≤ 2 * (10 * T ^ 4 * (hlo_116 * N)) * Λ :=
      mul_le_mul_of_nonneg_right (by linarith) hΛ
    have h4 : 2 * (10 * T ^ 4 * (hlo_116 * N)) * Λ = hlo_116 * N * (20 * T ^ 4 * Λ) := by ring
    have h5 : hlo_116 * N * (20 * T ^ 4 * Λ) ≤ hlo_116 * N * (β / 2) := mul_le_mul_of_nonneg_left hle_115 ha0
    linarith
  have h_loc_5238 : N * β / 2 ≤ hlo_116 * N * (β / 2) := by
    have : N * β / 2 = 1 * N * (β / 2) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn (by linarith)) (by linarith)
  have hsum : N * (fib_100 + tra_130 - rel_101) ≤ N * (ana_102 + int_104) + N * hlo_116 * (2 * (Λ * (β / T')) +
      M * (200 * ε * √z + err + √z * (4 * ε + 64 / T' + (T ^ 3)⁻¹))) + hlo_116 * N * β := by
    have h_le_5382 : hlo_116 * N * M * err = N * hlo_116 * (M * err) := by ring
    have hM2 : hlo_116 * N * (M * √z * (4 * ε + 64 / T' + (T ^ 3)⁻¹)) =
        N * hlo_116 * (M * (√z * (4 * ε + 64 / T' + (T ^ 3)⁻¹))) := by ring
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : N * hlo_116 * (2 * (Λ * (β / T')) + M * (200 * ε * √z + err + √z * (4 * ε + 64 / T' + (T ^ 3)⁻¹))) =
        2 * (N * hlo_116 * (Λ * (β / T') + 100 * ε * √z * M)) + N * hlo_116 * (M * err) +
          N * hlo_116 * (M * (√z * (4 * ε + 64 / T' + (T ^ 3)⁻¹))) := by ring
    have hnb : hlo_116 * N * β = hlo_116 * N * (β / 2) + hlo_116 * N * (β / 2) := by ring
    rw [parabolic_lie_automorphism_exp_of_nilpotent_ad, hnb]
    linarith [h0, hme_110, h_loc_2730, hp, h1, h2, h_le_4272, hX, h_loc_5238, h_le_5382, hM2]
  have h_loc_19016 : 2 * (Λ * (β / T')) + M * (200 * ε * √z + err + √z * (4 * ε + 64 / T' + (T ^ 3)⁻¹)) ≤
      Λ * (β / T) + 300 * ε * √z * M + M / T := by
    have h_loc_10516 : T ≤ T ^ 2 := by nlinarith only [hT]
    have hb1 : β / T' ≤ β / (2 * T) := div_le_div_of_nonneg_left hβ (by positivity) (by linarith)
    have hb2 : 2 * (Λ * (β / T')) ≤ Λ * (β / T) := by
      have : β / (2 * T) = β / T / 2 := by field_simp
      have h' := mul_le_mul_of_nonneg_left hb1 hΛ
      rw [this] at h'
      linarith
    have tangent_size_one_of_height_axioms : √z * (64 / T') ≤ 1 / (4 * T) := by
      have : 64 / T' ≤ 64 / (256 * T ^ 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hT'
      have h_le_83 : 64 / (256 * T ^ 2) = 1 / (4 * T) / T := by field_simp; ring
      calc √z * (64 / T') ≤ T * (64 / (256 * T ^ 2)) := mul_le_mul hle_100 this (by positivity) adj_101.le
        _ = 1 / (4 * T) := by rw [h_le_83]; field_simp
    have rat_norm_inv_two_le_one : √z * (T ^ 3)⁻¹ ≤ 1 / (4 * T) := by
      have h3 : √z * (T ^ 3)⁻¹ ≤ T * (T ^ 3)⁻¹ := mul_le_mul_of_nonneg_right hle_100 (by positivity)
      have h4 : T * (T ^ 3)⁻¹ = 1 / T / T := by field_simp
      have h5 : 1 / T / T ≤ 1 / (4 * T) := by
        rw [div_div, one_div_le_one_div (by positivity) (by positivity)]; nlinarith only [hT]
      linarith
    have hq : err + √z * (64 / T' + (T ^ 3)⁻¹) ≤ 1 / T := by
      have : 1 / T = 1 / (4 * T) + 1 / (4 * T) + 1 / (4 * T) + 1 / (4 * T) := by field_simp; ring
      have : 0 < 1 / (4 * T) := by positivity
      linarith
    have hMq : M * (err + √z * (64 / T' + (T ^ 3)⁻¹)) ≤ M * (1 / T) := mul_le_mul_of_nonneg_left hq hM
    have h_le_2164 : 0 ≤ ε * √z * M := by positivity
    have e2 : M * (200 * ε * √z + err + √z * (4 * ε + 64 / T' + (T ^ 3)⁻¹)) =
        204 * (ε * √z * M) + M * (err + √z * (64 / T' + (T ^ 3)⁻¹)) := by ring
    have spe_100 : M / T = M * (1 / T) := by ring
    rw [e2, spe_100]
    linarith
  have lie_103 : 0 < N := by linarith
  have hfin : N * (fib_100 + tra_130 - rel_101) ≤ N * (ana_102 + int_104 + hlo_116 * (Λ * (β / T) + 300 * ε * √z * M + M / T) + hlo_116 * β) := by
    have := mul_le_mul_of_nonneg_left h_loc_19016 (by positivity : (0 : ℝ) ≤ N * hlo_116)
    linarith
  exact le_of_mul_le_mul_left hfin lie_103

theorem deg_100 {T T' N R β G G₁ hlo_116 z r : ℝ} {tot_100 c : ℕ} (hT : 100 ≤ T) (hT' : T' = T ^ 20)
    (hN1 : 1 ≤ N) (hN2 : N ≤ T' ^ tot_100 + 1) (hR : 1 ≤ R) (h_le_7125 : R ^ c ≤ β) (hme_102 : T ^ c ≤ β)
    (hc : 200 * (tot_100 + 3) * (tot_100 + 3) ≤ c) (hne_106 : 0 ≤ Real.log (β * G)) (hG : Real.log (β * G) ≤ 2 * T')
    (h_arg_1420 : 0 ≤ Real.log (β * G₁)) (hG₁ : Real.log (β * G₁) ≤ 2 * T') (form_nonneg_of_mem : 0 ≤ hlo_116) (hn : hlo_116 ≤ T)
    (h_loc_8439 : 0 ≤ z) (h_loc_16434 : z ≤ T) (hr0 : 0 ≤ r) (hr : r ≤ 2 * T ^ 3) :
    (N * R * T' * Real.log (β * G₁)) ^ tot_100 + (N * R * T' * Real.log (β * G)) ^ tot_100 +
        2 * (r * (2000 * (√(hlo_116 * N * z) + 2))) +
        10 ^ 6 * (N * R * T') ^ (tot_100 + 2) * Real.log (100 * (N * R * T') ^ (tot_100 + 2) / T'⁻¹) ≤ N * β / 2 := by
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have adj_101 : (0 : ℝ) < T := by linarith
  have continuous_matrix_eq_2 : T ^ 5 ≤ T' := by rw [hT']; exact pow_le_pow_right₀ pol_110 (by norm_num)
  have h_loc_23567 : T ≤ T' := by rw [hT']; exact le_self_pow₀ pol_110 (by norm_num)
  have h_le_6995 : (1 : ℝ) ≤ T' := by linarith
  set Q := N * R * T' with hQ
  have h_loc_19003 : 1 ≤ N * R := one_le_mul_of_one_le_of_one_le hN1 hR
  have h_le_6725 : T' ≤ Q := by rw [hQ]; nlinarith only [h_loc_19003, h_le_6995]
  have h_loc_1709 : N ≤ Q := by
    rw [hQ]
    have : N ≤ N * R := le_mul_of_one_le_right (by linarith) hR
    nlinarith only [this, h_le_6995, h_loc_19003]
  have h_loc_3705 : 1 ≤ Q := by linarith
  have h_ne_zero_368 : 0 ≤ Q := by linarith
  set m := 3 * tot_100 + 5 with hm
  have ten_101 : ∀ k : ℕ, k ≤ m → Q ^ k ≤ Q ^ m := fun k hk => pow_le_pow_right₀ h_loc_3705 hk
  have hX : ∀ G' : ℝ, 0 ≤ Real.log (β * G') → Real.log (β * G') ≤ 2 * T' →
      (N * R * T' * Real.log (β * G')) ^ tot_100 ≤ Q ^ m := by
    intro G' h0 h1
    have hb : N * R * T' * Real.log (β * G') ≤ Q ^ 3 := by
      have h2 : 2 * T' ≤ Q ^ 2 := by
        calc 2 * T' ≤ T' * T' := by nlinarith only [h_loc_23567, hT]
          _ ≤ Q ^ 2 := by rw [sq]; exact mul_le_mul h_le_6725 h_le_6725 (by linarith) h_ne_zero_368
      calc N * R * T' * Real.log (β * G') ≤ Q * (2 * T') := mul_le_mul_of_nonneg_left h1 h_ne_zero_368
        _ ≤ Q * Q ^ 2 := mul_le_mul_of_nonneg_left h2 h_ne_zero_368
        _ = Q ^ 3 := by ring
    calc (N * R * T' * Real.log (β * G')) ^ tot_100 ≤ (Q ^ 3) ^ tot_100 := pow_le_pow_left₀ (by positivity) hb tot_100
      _ = Q ^ (3 * tot_100) := by rw [← pow_mul]
      _ ≤ Q ^ m := ten_101 _ (by omega)
  have h_loc_12507 := hX G₁ h_arg_1420 hG₁
  have hXB := hX G hne_106 hG
  have hB : 2 * (r * (2000 * (√(hlo_116 * N * z) + 2))) ≤ 32000 * Q ^ m := by
    have hx0 : 0 ≤ hlo_116 * N * z := by positivity
    have hsq : √(hlo_116 * N * z) ≤ hlo_116 * N * z + 1 := by
      rw [Real.sqrt_le_left] <;> nlinarith [hx0]
    have hnz : hlo_116 * z ≤ T ^ 2 := by nlinarith
    have h1 : hlo_116 * N * z ≤ T ^ 2 * N := by nlinarith
    have h2 : √(hlo_116 * N * z) + 2 ≤ 4 * T ^ 2 * N := by nlinarith
    have h3 : 2 * (r * (2000 * (√(hlo_116 * N * z) + 2))) ≤ 2 * (2 * T ^ 3 * (2000 * (4 * T ^ 2 * N))) := by
      have : 0 ≤ √(hlo_116 * N * z) + 2 := by positivity
      gcongr
    have h4 : 2 * (2 * T ^ 3 * (2000 * (4 * T ^ 2 * N))) = 32000 * (T ^ 5 * N) := by ring
    have h5 : T ^ 5 * N ≤ Q * Q := mul_le_mul (continuous_matrix_eq_2.trans h_le_6725) h_loc_1709 (by linarith) h_ne_zero_368
    have abv_100 : Q * Q ≤ Q ^ m := by rw [← sq]; exact ten_101 2 (by omega)
    linarith
  have hW : 10 ^ 6 * Q ^ (tot_100 + 2) * Real.log (100 * Q ^ (tot_100 + 2) / T'⁻¹) ≤ 10 ^ 8 * Q ^ m := by
    have hl : Real.log (100 * Q ^ (tot_100 + 2) / T'⁻¹) ≤ 100 * Q ^ (tot_100 + 3) := by
      rw [div_inv_eq_mul]
      have hpos : 0 ≤ 100 * Q ^ (tot_100 + 2) * T' := by positivity
      calc Real.log (100 * Q ^ (tot_100 + 2) * T') ≤ 100 * Q ^ (tot_100 + 2) * T' := Real.log_le_self hpos
        _ ≤ 100 * Q ^ (tot_100 + 2) * Q := mul_le_mul_of_nonneg_left h_le_6725 (by positivity)
        _ = 100 * Q ^ (tot_100 + 3) := by ring
    calc 10 ^ 6 * Q ^ (tot_100 + 2) * Real.log (100 * Q ^ (tot_100 + 2) / T'⁻¹)
        ≤ 10 ^ 6 * Q ^ (tot_100 + 2) * (100 * Q ^ (tot_100 + 3)) := mul_le_mul_of_nonneg_left hl (by positivity)
      _ = 10 ^ 8 * Q ^ (2 * tot_100 + 5) := by ring
      _ ≤ 10 ^ 8 * Q ^ m := mul_le_mul_of_nonneg_left (ten_101 _ (by omega)) (by norm_num)
  have hQb : Q ≤ 2 * R * T ^ (20 * tot_100 + 20) := by
    have h1 : Q ≤ (T' ^ tot_100 + 1) * R * T' := by
      rw [hQ]; gcongr
    have h2 : (T' ^ tot_100 + 1) * R * T' ≤ 2 * R * T' ^ (tot_100 + 1) := by
      have : 1 ≤ T' ^ tot_100 := one_le_pow₀ h_le_6995
      have e : 2 * R * T' ^ (tot_100 + 1) = (T' ^ tot_100 + T' ^ tot_100) * R * T' := by ring
      rw [e]; gcongr
    have e2 : T' ^ (tot_100 + 1) = T ^ (20 * tot_100 + 20) := by rw [hT', ← pow_mul]; ring_nf
    linarith [e2 ▸ h2]
  set a := 5 + m + (20 * tot_100 + 20) * m with ha
  have h_monic_31 : 2 * 10 ^ 9 * Q ^ m ≤ T ^ a * R ^ m := by
    have h1 : Q ^ m ≤ (2 * R * T ^ (20 * tot_100 + 20)) ^ m := pow_le_pow_left₀ h_ne_zero_368 hQb m
    have h2 : (2 * R * T ^ (20 * tot_100 + 20)) ^ m = 2 ^ m * R ^ m * T ^ ((20 * tot_100 + 20) * m) := by
      rw [mul_pow, mul_pow, ← pow_mul]
    have h3 : (2 : ℝ) ^ m ≤ T ^ m := pow_le_pow_left₀ (by norm_num) (by linarith) m
    have h4 : (2 * 10 ^ 9 : ℝ) ≤ T ^ 5 := by
      calc (2 * 10 ^ 9 : ℝ) ≤ 100 ^ 5 := by norm_num
        _ ≤ T ^ 5 := pow_le_pow_left₀ (by norm_num) hT 5
    have e : T ^ a = T ^ 5 * T ^ m * T ^ ((20 * tot_100 + 20) * m) := by rw [ha, pow_add, pow_add]
    rw [e]
    calc 2 * 10 ^ 9 * Q ^ m ≤ 2 * 10 ^ 9 * (2 ^ m * R ^ m * T ^ ((20 * tot_100 + 20) * m)) := by
          rw [← h2]; gcongr
      _ ≤ T ^ 5 * (T ^ m * R ^ m * T ^ ((20 * tot_100 + 20) * m)) := by gcongr
      _ = T ^ 5 * T ^ m * T ^ ((20 * tot_100 + 20) * m) * R ^ m := by ring
  have hab : 2 * a ≤ c ∧ 2 * m ≤ c := by
    constructor <;> nlinarith [hc]
  have h_loc_2926 : (T ^ a * R ^ m) ^ 2 ≤ β ^ 2 := by
    have h1 : (T ^ a * R ^ m) ^ 2 = T ^ (2 * a) * R ^ (2 * m) := by ring
    rw [h1, sq β]
    exact mul_le_mul ((pow_le_pow_right₀ pol_110 hab.1).trans hme_102) ((pow_le_pow_right₀ hR hab.2).trans h_le_7125)
      (by positivity) (le_trans (by positivity) hme_102)
  have h_ne_zero_1056 : 0 ≤ β := le_trans (by positivity) hme_102
  have h_mem_770 : T ^ a * R ^ m ≤ β := (pow_le_pow_iff_left₀ (by positivity) h_ne_zero_1056 two_ne_zero).mp h_loc_2926
  have h_ne_zero_1004 : 0 ≤ Q ^ m := by positivity
  have h_loc_5238 : β ≤ N * β := le_mul_of_one_le_left h_ne_zero_1056 hN1
  linarith

theorem rat_102 {σ : Type} [Fintype σ] [Nonempty σ] {Ps : Finset Nat.Primes} {N tot_100 c : ℕ}
    {eventually_eq_chart_transition chart_repr_eventually_eq_comp s : σ → Nat.Primes → ℝ} {valuation_weight_1 : Nat.Primes → ℝ}
    {T T' β ε z R ana_102 int_104 r b₁ b₂ exists_ring_maps_with_nilpotent_images h_arg_3051 : ℝ} {sc' rational_scale : RationalUltrascale}
    (hT : 100 ≤ T) (hT' : T' = T ^ 20) (h_loc_17465 : T' ^ tot_100 ≤ N) (hN2 : (N : ℝ) ≤ T' ^ tot_100 + 1) (hR : 1 ≤ R)
    (h_le_7125 : R ^ c ≤ β) (hme_102 : T ^ c ≤ β) (hc : 200 * (tot_100 + 3) * (tot_100 + 3) ≤ c)
    (h_le_1699 : 1 ≤ β) (h_le_2928 : Real.log β ≤ T) (h_ne_zero_706 : sc'.T = T') (h_arg_8171 : rational_scale.T = T')
    (h_loc_23734 : (Fintype.card σ : ℝ) ≤ T) (h_loc_8439 : 0 ≤ z) (h_loc_16434 : z ≤ T) (hε : 0 ≤ ε) (hr1 : 1 ≤ r)
    (hr : r ≤ 2 * T ^ 3) (hPs : ∀ P ∈ Ps, (P : ℝ) ≤ T) (h_arg_4051 : ∀ P, 0 ≤ valuation_weight_1 P)
    (h0 : 0 ≤ N * (ana_102 - ∑ P ∈ Ps, Real.log P * ∑ α, (eventually_eq_chart_transition α P - β / T' - 100 * ε * valuation_weight_1 P * Real.sqrt z)) +
        (N * R * T' * Real.log (β * rational_scale.G)) ^ tot_100 +
      (N * (int_104 - ∑ P ∈ Ps, Real.log P * ∑ α, (chart_repr_eventually_eq_comp α P - β / T' - 100 * ε * valuation_weight_1 P * Real.sqrt z)) +
        (N * R * T' * Real.log (β * sc'.G)) ^ tot_100) +
      2 * (r * (2000 * (Real.sqrt (Fintype.card σ * N * z) + 2))) - 2 * b₂ + b₁ +
      10 ^ 6 * (N * R * T') ^ (tot_100 + 2) * Real.log (100 * (N * R * T') ^ (tot_100 + 2) / T'⁻¹) +
      (2 * (2 * (ε + 1 / T') * Real.sqrt (Fintype.card σ * N)) +
        (T ^ 3)⁻¹ * Real.sqrt (Fintype.card σ * N) + 60 * T'⁻¹) * exists_ring_maps_with_nilpotent_images)
    (hp : b₁ - 2 * b₂ ≤ ∑ P ∈ Ps, Real.log P *
      (∑ transfer_of_algebraic_independent_images : σ × Fin N, s transfer_of_algebraic_independent_images.1 P * Real.log P + valuation_weight_1 P * (Fintype.card (σ × Fin N) *
        (3 * (T ^ 20)⁻¹ + 4 * (2 * T) / (2 * ⌈T ^ 3⌉₊ : ℕ) + 10 * (2 * ⌈T ^ 3⌉₊ : ℕ) * (2 * T) *
          ((T ^ 20)⁻¹ + 2 * exists_uniform_approximation_exponent (2 * (T ^ 40)⁻¹) (2 * T)))) + 2 * h_arg_3051))
    (hY : h_arg_3051 ≤ 10 * T ^ 4 * (Fintype.card σ * N))
    (hlo_101 : 3 * (T ^ 20)⁻¹ + 4 * (2 * T) / (2 * ⌈T ^ 3⌉₊ : ℕ) + 10 * (2 * ⌈T ^ 3⌉₊ : ℕ) * (2 * T) *
      ((T ^ 20)⁻¹ + 2 * exists_uniform_approximation_exponent (2 * (T ^ 40)⁻¹) (2 * T)) ≤ 1 / (4 * T))
    (h_le_861 : ∑ P ∈ Ps, Real.log P ≤ 2 * T ^ 2)
    (hlo_166 : exists_ring_maps_with_nilpotent_images ≤ ∑ P ∈ Ps, Real.log P * (valuation_weight_1 P * Real.sqrt (Fintype.card (σ × Fin N) * z))) :
    ∑ P ∈ Ps, Real.log P * ∑ α, (eventually_eq_chart_transition α P + chart_repr_eventually_eq_comp α P - s α P * Real.log P) ≤
      ana_102 + int_104 + Fintype.card σ * ∑ P ∈ Ps, Real.log P *
        (β / T + 300 * ε * valuation_weight_1 P * Real.sqrt z + valuation_weight_1 P / T) + Fintype.card σ * β := by
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have h_le_6995 : (1 : ℝ) ≤ T' := by rw [hT']; exact one_le_pow₀ pol_110
  have hN : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ h_le_6995) h_loc_17465
  have hn : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have h_le_8411 : 256 * T ^ 2 ≤ T' := by
    rw [hT']
    have h_le_5742 : (256 : ℝ) ≤ T ^ 18 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 18)
    have e : T ^ 20 = T ^ 18 * T ^ 2 := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right h_le_5742 (by positivity)
  have hβ : 0 ≤ β := le_trans (by positivity) hme_102
  have hle_124 : ∀ P : Nat.Primes, 0 ≤ Real.log P := fun P =>
    Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have hΛ : 0 ≤ ∑ P ∈ Ps, Real.log P := Finset.sum_nonneg fun P _ => hle_124 P
  have hM : 0 ≤ ∑ P ∈ Ps, Real.log P * valuation_weight_1 P := Finset.sum_nonneg fun P _ => mul_nonneg (hle_124 P) (h_arg_4051 P)
  have hcard : (Fintype.card (σ × Fin N) : ℝ) = Fintype.card σ * N := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have h_loc_24232 : ∀ g' : σ → Nat.Primes → ℝ, ∑ P ∈ Ps, Real.log P * ∑ α, (g' α P - β / T' - 100 * ε * valuation_weight_1 P * Real.sqrt z) =
      ∑ P ∈ Ps, Real.log P * ∑ α, g' α P - Fintype.card σ * ((∑ P ∈ Ps, Real.log P) * (β / T') +
        100 * ε * Real.sqrt z * ∑ P ∈ Ps, Real.log P * valuation_weight_1 P) := by
    intro g'
    calc ∑ P ∈ Ps, Real.log P * ∑ α, (g' α P - β / T' - 100 * ε * valuation_weight_1 P * Real.sqrt z)
        = ∑ P ∈ Ps, (Real.log P * ∑ α, g' α P - Fintype.card σ * (Real.log P * (β / T') +
            100 * ε * Real.sqrt z * (Real.log P * valuation_weight_1 P))) := by
          refine Finset.sum_congr rfl fun P _ => ?_
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
      _ = _ := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
            ← Finset.mul_sum]
  have hme_110 : (N : ℝ) * (ana_102 - ∑ P ∈ Ps, Real.log P * ∑ α, (eventually_eq_chart_transition α P - β / T' - 100 * ε * valuation_weight_1 P * Real.sqrt z)) +
        (N * R * T' * Real.log (β * rational_scale.G)) ^ tot_100 ≤
      N * ana_102 - N * ∑ P ∈ Ps, Real.log P * ∑ α, eventually_eq_chart_transition α P + N * Fintype.card σ * ((∑ P ∈ Ps, Real.log P) * (β / T') +
        100 * ε * Real.sqrt z * ∑ P ∈ Ps, Real.log P * valuation_weight_1 P) + (N * R * T' * Real.log (β * rational_scale.G)) ^ tot_100 := by
    rw [h_loc_24232 eventually_eq_chart_transition]; ring_nf; exact le_rfl
  have h_loc_2730 : (N : ℝ) * (int_104 - ∑ P ∈ Ps, Real.log P * ∑ α, (chart_repr_eventually_eq_comp α P - β / T' - 100 * ε * valuation_weight_1 P * Real.sqrt z)) +
        (N * R * T' * Real.log (β * sc'.G)) ^ tot_100 ≤
      N * int_104 - N * ∑ P ∈ Ps, Real.log P * ∑ α, chart_repr_eventually_eq_comp α P + N * Fintype.card σ * ((∑ P ∈ Ps, Real.log P) * (β / T') +
        100 * ε * Real.sqrt z * ∑ P ∈ Ps, Real.log P * valuation_weight_1 P) + (N * R * T' * Real.log (β * sc'.G)) ^ tot_100 := by
    rw [h_loc_24232 chart_repr_eventually_eq_comp]; ring_nf; exact le_rfl
  have hp' : b₁ - 2 * b₂ ≤ N * ∑ P ∈ Ps, Real.log P * ∑ α, s α P * Real.log P +
      Fintype.card σ * N * (∑ P ∈ Ps, Real.log P * valuation_weight_1 P) *
        (3 * (T ^ 20)⁻¹ + 4 * (2 * T) / (2 * ⌈T ^ 3⌉₊ : ℕ) + 10 * (2 * ⌈T ^ 3⌉₊ : ℕ) * (2 * T) *
          ((T ^ 20)⁻¹ + 2 * exists_uniform_approximation_exponent (2 * (T ^ 40)⁻¹) (2 * T))) + 2 * h_arg_3051 * ∑ P ∈ Ps, Real.log P := by
    refine le_trans hp (le_of_eq ?_)
    have h_le_515 : ∀ P : Nat.Primes, ∑ transfer_of_algebraic_independent_images : σ × Fin N, s transfer_of_algebraic_independent_images.1 P * Real.log P =
        N * ∑ α, s α P * Real.log P := by
      intro P
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc ∑ P ∈ Ps, Real.log P * (∑ transfer_of_algebraic_independent_images : σ × Fin N, s transfer_of_algebraic_independent_images.1 P * Real.log P + valuation_weight_1 P * (Fintype.card (σ × Fin N) *
          (3 * (T ^ 20)⁻¹ + 4 * (2 * T) / (2 * ⌈T ^ 3⌉₊ : ℕ) + 10 * (2 * ⌈T ^ 3⌉₊ : ℕ) * (2 * T) *
            ((T ^ 20)⁻¹ + 2 * exists_uniform_approximation_exponent (2 * (T ^ 40)⁻¹) (2 * T)))) + 2 * h_arg_3051)
        = ∑ P ∈ Ps, ((N : ℝ) * (Real.log P * ∑ α, s α P * Real.log P) +
            Fintype.card σ * N * (3 * (T ^ 20)⁻¹ + 4 * (2 * T) / (2 * ⌈T ^ 3⌉₊ : ℕ) +
              10 * (2 * ⌈T ^ 3⌉₊ : ℕ) * (2 * T) * ((T ^ 20)⁻¹ + 2 * exists_uniform_approximation_exponent (2 * (T ^ 40)⁻¹) (2 * T))) *
              (Real.log P * valuation_weight_1 P) + 2 * h_arg_3051 * Real.log P) := by
          refine Finset.sum_congr rfl fun P _ => ?_
          rw [h_le_515 P, hcard]
          ring
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.mul_sum]
          ring
  have h_le_1402 : exists_ring_maps_with_nilpotent_images ≤ (∑ P ∈ Ps, Real.log P * valuation_weight_1 P) * Real.sqrt (Fintype.card σ * N * z) := by
    refine le_trans hlo_166 (le_of_eq ?_)
    rw [hcard, Finset.sum_mul]
    refine Finset.sum_congr rfl fun P _ => ?_
    ring
  have hle_115 : 20 * T ^ 4 * ∑ P ∈ Ps, Real.log P ≤ β / 2 := by
    have h1 := h_le_861
    have h_le_6282 : 7 ≤ c := le_trans (by nlinarith only [Nat.zero_le tot_100]) hc
    have h7 : T ^ 7 ≤ β := le_trans (pow_le_pow_right₀ pol_110 h_le_6282) hme_102
    have h2 : 20 * T ^ 4 * ∑ P ∈ Ps, Real.log P ≤ 20 * T ^ 4 * (2 * T ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 40 * T ^ 6 ≤ T ^ 7 / 2 := by
      have e : T ^ 7 = T * T ^ 6 := by ring
      have abv_100 : 0 < T ^ 6 := by positivity
      rw [e]; nlinarith only [abv_100, hT]
    linarith
  have h_loc_1919 : ∀ ultrascale : RationalUltrascale, ultrascale.T = T' → 0 ≤ Real.log (β * ultrascale.G) ∧ Real.log (β * ultrascale.G) ≤ 2 * T' := by
    intro ultrascale hs
    have continuous_matrix_eq : 1 ≤ ultrascale.G := by linarith [ultrascale.hundred_le_thirtieth_power, ultrascale.cubic_splitting_bound]
    refine ⟨Real.log_nonneg (one_le_mul_of_one_le_of_one_le h_le_1699 continuous_matrix_eq), ?_⟩
    rw [Real.log_mul (by linarith) (by linarith)]
    have he1 : ultrascale.e ≤ 1 := le_trans ultrascale.linear_count_le_log_cube (by rw [div_le_one (by linarith [ultrascale.hundred_le_thirtieth_power])]; linarith [ultrascale.hundred_le_thirtieth_power])
    have h_loc_10555 : Real.log ultrascale.G ≤ Real.log (ultrascale.G / ultrascale.e) :=
      Real.log_le_log (by linarith) (le_div_self (by linarith) ultrascale.ramification_index_pos he1)
    have hTT' : T ≤ T' := by rw [hT']; exact le_self_pow₀ pol_110 (by norm_num)
    linarith [ultrascale.log_scale_ratio_le_1]
  have hX := deg_100 (N := (N : ℝ)) (hlo_116 := (Fintype.card σ : ℝ)) hT hT' hN hN2 hR h_le_7125 hme_102 hc (h_loc_1919 sc' h_ne_zero_706).1
    (h_loc_1919 sc' h_ne_zero_706).2 (h_loc_1919 rational_scale h_arg_8171).1 (h_loc_1919 rational_scale h_arg_8171).2 (by positivity) h_loc_23734 h_loc_8439 h_loc_16434 (by linarith) hr
  have hfin := qua_103 hN hn hT h_le_8411 hε h_loc_8439 h_loc_16434 hΛ hM hβ h0 hme_110 h_loc_2730 hp' hY h_le_1402 rfl rfl rfl
    hlo_101 hle_115 hX
  have eL : ∑ P ∈ Ps, Real.log P * ∑ α, (eventually_eq_chart_transition α P + chart_repr_eventually_eq_comp α P - s α P * Real.log P) =
      ∑ P ∈ Ps, Real.log P * ∑ α, eventually_eq_chart_transition α P + ∑ P ∈ Ps, Real.log P * ∑ α, chart_repr_eventually_eq_comp α P -
        ∑ P ∈ Ps, Real.log P * ∑ α, s α P * Real.log P := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  have projection_relations_vanish : ∑ P ∈ Ps, Real.log P * (β / T + 300 * ε * valuation_weight_1 P * Real.sqrt z + valuation_weight_1 P / T) =
      (∑ P ∈ Ps, Real.log P) * (β / T) + 300 * ε * Real.sqrt z * (∑ P ∈ Ps, Real.log P * valuation_weight_1 P) +
        (∑ P ∈ Ps, Real.log P * valuation_weight_1 P) / T := by
    calc ∑ P ∈ Ps, Real.log P * (β / T + 300 * ε * valuation_weight_1 P * Real.sqrt z + valuation_weight_1 P / T)
        = ∑ P ∈ Ps, (Real.log P * (β / T) + 300 * ε * Real.sqrt z * (Real.log P * valuation_weight_1 P) +
            Real.log P * valuation_weight_1 P / T) := Finset.sum_congr rfl fun P _ => by ring
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
            ← Finset.sum_div]
  rw [eL, projection_relations_vanish]
  exact hfin

end com_125.FinitePrimeSets_1
