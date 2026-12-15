module

public import P.ExistsHermitianQuadraticPotential_M37047

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteProduct_1

theorem deviation_le_of_triangle_excess {α β L t δ ρ : ℝ} (hL : 0 < L) (hs : L ≤ α + β) (ht : t * (α + β) = α) (hρ : 0 < ρ)
    (hδ : δ ^ 2 ≤ (1 - t) * α ^ 2 + t * β ^ 2 - t * (1 - t) * L ^ 2) :
    δ ≤ ρ + (L / (4 * ρ) + 1 / 2) * (α + β - L) := by
  obtain ⟨ξ, hξ⟩ : ∃ ξ, α + β = L + ξ := ⟨α + β - L, by ring⟩
  have h_ne_zero_246 : 0 ≤ ξ := by linarith
  have hα : α = t * (L + ξ) := by rw [← hξ, ht]
  have hβ : β = (1 - t) * (L + ξ) := by linarith
  have h1 : (1 - t) * α ^ 2 + t * β ^ 2 - t * (1 - t) * L ^ 2 = t * (1 - t) * (ξ * (2 * L + ξ)) := by
    rw [hα, hβ]; ring
  have h2 : t * (1 - t) * (ξ * (2 * L + ξ)) ≤ 1 / 4 * (ξ * (2 * L + ξ)) :=
    mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (t - 1 / 2)]) (by positivity)
  obtain ⟨k, hk⟩ : ∃ k, L / (4 * ρ) = k := ⟨_, rfl⟩
  have matrix_comparison_of_local_data : 0 ≤ k := hk ▸ by positivity
  have h_loc_15566 : L = 4 * ρ * k := by rw [← hk]; field_simp
  rw [hk, hξ, add_sub_cancel_left]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  have h3 : (ρ + (k + 1 / 2) * ξ) ^ 2 =
      1 / 4 * (ξ * (2 * L + ξ)) + (ρ ^ 2 + ρ * ξ + (k ^ 2 + k) * ξ ^ 2) := by rw [h_loc_15566]; ring
  have h4 : 0 ≤ ρ ^ 2 + ρ * ξ + (k ^ 2 + k) * ξ ^ 2 := by positivity
  linarith

theorem weighted_triangle_excess_bound {α β L t δ ρ a M c lam η : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hL : 0 < L) (hs : L ≤ α + β)
    (exc_101 : 0 ≤ t) (ht : t * (α + β) = α) (hρ : 0 < ρ)
    (hδ : δ ^ 2 ≤ (1 - t) * α ^ 2 + t * β ^ 2 - t * (1 - t) * L ^ 2) (ha : M + c / L - η ≤ a) (hc : 0 ≤ c)
    (hη : 0 ≤ η) (homogeneous_pred : 0 ≤ lam) (hM : η + lam * (L / (4 * ρ) + 1 / 2) ≤ M) :
    M * L + t * c - (η * L + lam * ρ) + lam * δ ≤ α * a + β * M := by
  have h1 := mul_le_mul_of_nonneg_left (deviation_le_of_triangle_excess hL hs ht hρ hδ) homogeneous_pred
  have h2 := mul_le_mul_of_nonneg_left ha hα
  have h3 : t * c ≤ α * (c / L) := by
    have : t * L ≤ α := (mul_le_mul_of_nonneg_left hs exc_101).trans_eq ht
    calc t * c = t * L * (c / L) := by field_simp
      _ ≤ α * (c / L) := mul_le_mul_of_nonneg_right this (by positivity)
  have h4 := mul_le_mul_of_nonneg_right hM (sub_nonneg.2 hs)
  have h5 := mul_nonneg hη hβ
  linarith

theorem integrality_of_valuation_bound {α β L : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hL : 0 < L) (hs : L ≤ α + β) :
    ∃ t : Set.Icc (0 : ℝ) 1, t * (α + β) = α := by
  have h : 0 < α + β := hL.trans_le hs
  exact ⟨⟨α / (α + β), by positivity, (div_le_one h).2 (by linarith)⟩, div_mul_cancel₀ _ h.ne'⟩

theorem geodesic_functional_estimate {P : Type} (F : MonotoneTensorFunctional P) (k w x : P) (pt : Set.Icc (0 : ℝ) 1 → P) {L ρ a M c lam η : ℝ}
    (hL : 0 < L) (hkx : F.d k x = L) (exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ t, F.d k (pt t) = t * L ∧ F.d (pt t) x = (1 - t) * L) (hρ : 0 < ρ)
    (ha : M + c / L - η ≤ a) (hc : 0 ≤ c) (hη : 0 ≤ η) (homogeneous_pred : 0 ≤ lam) (hM : η + lam * (L / (4 * ρ) + 1 / 2) ≤ M) :
    ∃ t : Set.Icc (0 : ℝ) 1,
      M * L + t * c - (η * L + lam * ρ) + lam * F.d w (pt t) ≤ F.d k w * a + F.d w x * M := by
  have hs : L ≤ F.d k w + F.d w x := hkx ▸ F.dist_triangle_1 k w x
  obtain ⟨t, ht⟩ := integrality_of_valuation_bound (F.degree_nonneg_of_frame k w) (F.degree_nonneg_of_frame w x) hL hs
  have uniform_point_valuation_bound := F.common_zero_iff_of_span_eq t.2 (hkx ▸ (exists_ad_nilpotent_eigenvector_of_row_pairings t).1) (hkx ▸ (exists_ad_nilpotent_eigenvector_of_row_pairings t).2) w
  rw [hkx, F.dist_comm_1 (pt t), F.dist_comm_1 x] at uniform_point_valuation_bound
  exact ⟨t, weighted_triangle_excess_bound (F.degree_nonneg_of_frame k w) (F.degree_nonneg_of_frame w x) hL hs t.2.1 ht hρ uniform_point_valuation_bound ha hc hη homogeneous_pred hM⟩

theorem eventually_exists_nat_log_in_interval {η : ℝ} (hη : 0 < η) : ∀ᶠ m : ℕ in atTop, ∀ s : ℝ, 0 ≤ s → ∃ d : ℕ, 0 < d ∧
    Real.log m + s - η ≤ Real.log d ∧ Real.log d ≤ Real.log m + s := by
  have hlt : Real.exp (-η) < 1 := (Real.exp_lt_exp.2 (neg_lt_zero.2 hη)).trans_eq Real.exp_zero
  have exi_115 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1 / (1 - Real.exp (-η)))
  filter_upwards [exi_115, eventually_gt_atTop 0] with m hm hm0 s hs
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
  have hx : (m : ℝ) ≤ m * Real.exp s := le_mul_of_one_le_right (by positivity) (Real.one_le_exp hs)
  have hd : 0 < ⌊m * Real.exp s⌋₊ := Nat.floor_pos.2 (hm1.trans hx)
  have exh_100 : Real.log (m * Real.exp s) = Real.log m + s := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp]
  refine ⟨_, hd, ?_, exh_100 ▸ Real.log_le_log (by exact_mod_cast hd) (Nat.floor_le (by positivity))⟩
  rw [← exh_100, sub_eq_add_neg, ← Real.log_exp (-η), ← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) ?_
  have h1 := (div_le_iff₀ (sub_pos.2 hlt)).1 (hm.trans hx)
  linarith [Nat.lt_floor_add_one (m * Real.exp s)]

end Ari_102.FiniteConfigurations.FiniteProduct_1
