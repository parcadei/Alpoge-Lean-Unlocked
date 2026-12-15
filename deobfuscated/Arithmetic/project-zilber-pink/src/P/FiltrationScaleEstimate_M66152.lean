module
public import P.RationalUltrascale_M24752

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
namespace com_125

theorem power_error_absorption {c c' h_le_4317 : ℕ} {u T E triple_iterate_le_of_ack_bound ℓ : ℝ} (hu0 : 0 ≤ u) (h_loc_1774 : u ≤ T) (hT : 4 ≤ T)
    (h_loc_1940 : 0 ≤ E) (h_le_4120 : E ≤ T) (h_le_7963 : 0 ≤ triple_iterate_le_of_ack_bound) (h_le_8488 : triple_iterate_le_of_ack_bound ≤ T) (h_ne_zero_134 : 0 ≤ ℓ) (h_arg_1229 : ℓ ^ c ≤ T) :
    2 * u ^ c' * (u ^ 2 * (T ^ h_le_4317 * E * u ^ c)) * triple_iterate_le_of_ack_bound + u ^ c' * (u ^ 2 * (T ^ h_le_4317 * E * u ^ c)) * ℓ ^ c +
      u ^ c' * u * (u * (T ^ h_le_4317 * E * u ^ c)) * ℓ ^ c ≤ T ^ (c' + h_le_4317 + c + 5) := by
  have adj_101 : 0 < T := by linarith
  have h_loc_19295 : u ^ c' ≤ T ^ c' := pow_le_pow_left₀ hu0 h_loc_1774 c'
  have parabolic_automorphism_and_mul_inv : u ^ c ≤ T ^ c := pow_le_pow_left₀ hu0 h_loc_1774 c
  have par_101 : u ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hu0 h_loc_1774 2
  have h_loc_25018 : 0 ≤ ℓ ^ c := pow_nonneg h_ne_zero_134 c
  calc _ ≤ 2 * T ^ c' * (T ^ 2 * (T ^ h_le_4317 * T * T ^ c)) * T +
        T ^ c' * (T ^ 2 * (T ^ h_le_4317 * T * T ^ c)) * T + T ^ c' * T * (T * (T ^ h_le_4317 * T * T ^ c)) * T := by
        gcongr
    _ = 4 * T ^ (c' + h_le_4317 + c + 4) := by ring
    _ ≤ T * T ^ (c' + h_le_4317 + c + 4) := mul_le_mul_of_nonneg_right hT (pow_pos adj_101 _).le
    _ = T ^ (c' + h_le_4317 + c + 5) := by ring

theorem scaled_product_le_mul {c a : ℕ} {u T β E : ℝ} (hu : 2 * (c : ℝ) ≤ u) (hu0 : 0 < u) (hβ : 0 ≤ β)
    (h_loc_1940 : 0 ≤ E) (hE : E ≤ 2 * u ^ a) (hT : u ^ (a + c + 2) ≤ T) :
    (c : ℝ) * (u * (β * E * u ^ c)) ≤ β * T := by
  have h1 : 2 * (c : ℝ) * u ^ (a + c + 1) ≤ u ^ (a + c + 2) := by
    have := mul_le_mul_of_nonneg_left hu (pow_pos hu0 (a + c + 1)).le
    rw [pow_succ u (a + c + 1)]; linarith
  calc (c : ℝ) * (u * (β * E * u ^ c)) ≤ (c : ℝ) * (u * (β * (2 * u ^ a) * u ^ c)) := by gcongr
    _ = β * (2 * (c : ℝ) * u ^ (a + c + 1)) := by ring
    _ ≤ β * T := mul_le_mul_of_nonneg_left (h1.trans hT) hβ

theorem scaled_square_le_pow {a : ℕ} {u E : ℝ} (hu : 2 ≤ u) (h_loc_1940 : 0 ≤ E) (hE : E ≤ 2 * u ^ a) :
    (E * u ^ 2) ^ 2 ≤ u ^ (2 * a + 6) := by
  have hu0 : 0 < u := by linarith
  have h4 : (4 : ℝ) ≤ u ^ 2 := by nlinarith
  calc (E * u ^ 2) ^ 2 ≤ (2 * u ^ a * u ^ 2) ^ 2 := by gcongr
    _ = 4 * u ^ (2 * a + 4) := by ring
    _ ≤ u ^ 2 * u ^ (2 * a + 4) := mul_le_mul_of_nonneg_right h4 (pow_pos hu0 _).le
    _ = u ^ (2 * a + 6) := by ring

theorem mul_le_pow_of_scale_identity {B W M : ℕ} {T u q Y X : ℝ} (pol_110 : 1 ≤ T) (hu0 : 0 ≤ u) (hq : u ≤ q)
    (hY : Y ≤ T ^ B) (h_le_1485 : T ^ (B + W) = u ^ M) (h_loc_24386 : 0 ≤ X) (hX : X ≤ T ^ W) : Y * X ≤ q ^ M := by
  calc Y * X ≤ T ^ B * T ^ W := mul_le_mul hY hX h_loc_24386 (pow_nonneg (by linarith) _)
    _ = u ^ M := by rw [← pow_add, h_le_1485]
    _ ≤ q ^ M := pow_le_pow_left₀ hu0 hq M

theorem mul_le_pow_of_exponent_bound {B W M k n : ℕ} {T u q Y X : ℝ} (pol_110 : 1 ≤ T) (hu0 : 0 ≤ u) (hq : u ≤ q)
    (tangent_size_one_of_height_axioms : 1 ≤ q) (h_mem_1528 : 0 ≤ Y) (hY : Y ≤ T ^ B) (h_le_1485 : T ^ (B + W) = u ^ M) (h_loc_24386 : 0 ≤ X)
    (hX : X ≤ (T ^ W) ^ (n + 1)) (hk : M * (n + 1) ≤ k) : Y ^ n * X ≤ q ^ k := by
  have h_le_6454 : Y ^ n ≤ (T ^ B) ^ (n + 1) :=
    (pow_le_pow_left₀ h_mem_1528 hY n).trans (pow_le_pow_right₀ (one_le_pow₀ pol_110) (Nat.le_succ n))
  calc Y ^ n * X ≤ (T ^ B) ^ (n + 1) * (T ^ W) ^ (n + 1) :=
        mul_le_mul h_le_6454 hX h_loc_24386 (pow_nonneg (pow_nonneg (by linarith) _) _)
    _ = (u ^ M) ^ (n + 1) := by rw [← mul_pow, ← pow_add, h_le_1485]
    _ ≤ (q ^ M) ^ (n + 1) := pow_le_pow_left₀ (pow_nonneg hu0 _) (pow_le_pow_left₀ hu0 hq M) _
    _ = q ^ (M * (n + 1)) := (pow_mul _ _ _).symm
    _ ≤ q ^ k := pow_le_pow_right₀ tangent_size_one_of_height_axioms hk

theorem filtration_scale_estimate (ω : indexed_polynomial_family_parameter_condition) {n : ℕ} {T e τ G lo Y : ℝ} (hw : ω.BoundedFiltration lo Y) (hn : 1 ≤ n)
    (h_loc_24771 : n * Real.log Y ≤ T) (hT : 100 ≤ T) (hle_120 : T ≤ G) (he : 0 < e) (h_loc_6344 : e ≤ 1 / T) (hτ : 0 < τ)
    (h_loc_487 : τ ≤ (e / T) ^ 4) (hΛ : (G / e) ^ 20 ≤ ω.Λ) :
    ∃ sc : RationalUltrascale, sc.ω = ω ∧ sc.n = n ∧ sc.T = T ∧ sc.e = e ∧ sc.τ = τ ∧ sc.G = G ∧ sc.lo = lo ∧ sc.Y = Y :=
  ⟨⟨ω, n, T, e, τ, G, lo, Y, hw, hn, h_loc_24771, hT, hle_120, he, h_loc_6344, hτ, h_loc_487, hΛ⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end com_125
