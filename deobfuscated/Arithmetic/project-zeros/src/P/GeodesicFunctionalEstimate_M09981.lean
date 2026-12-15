module

public import P.ExistsHermitianQuadraticPotential_M37047

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteProduct_1

theorem deviation_le_of_triangle_excess {α β L t δ ρ : ℝ} (hL : 0 < L) (hs : L ≤ α + β) (ht : t * (α + β) = α)
    (hρ : 0 < ρ) (hδ : δ ^ 2 ≤ (1 - t) * α ^ 2 + t * β ^ 2 - t * (1 - t) * L ^ 2) :
    δ ≤ ρ + (L / (4 * ρ) + 1 / 2) * (α + β - L) := by
  obtain ⟨k, rfl⟩ : ∃ k, L = 4 * ρ * k := ⟨L / (4 * ρ), by field_simp⟩
  have hk : 4 * ρ * k / (4 * ρ) = k := by field_simp
  rw [hk]
  have matrix_comparison_of_local_data : 0 ≤ k := by nlinarith
  have hξ : 0 ≤ α + β - 4 * ρ * k := by linarith
  have h1 : (1 - t) * α ^ 2 + t * β ^ 2 - t * (1 - t) * (4 * ρ * k) ^ 2
      = t * (1 - t) * ((α + β) ^ 2 - (4 * ρ * k) ^ 2) := by
    linear_combination (t * (α + β) - α) * ht
  have h2 := mul_le_mul_of_nonneg_right
    (show t * (1 - t) ≤ 1 / 4 by nlinarith [sq_nonneg (2 * t - 1)])
    (show 0 ≤ (α + β) ^ 2 - (4 * ρ * k) ^ 2 by nlinarith)
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  nlinarith [mul_nonneg hρ.le hξ,
    mul_nonneg (mul_nonneg matrix_comparison_of_local_data (by linarith : (0 : ℝ) ≤ k + 1)) (sq_nonneg (α + β - 4 * ρ * k))]

theorem weighted_triangle_excess_bound {α β L t δ ρ a M c lam η : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hL : 0 < L)
    (hs : L ≤ α + β) (exc_101 : 0 ≤ t) (ht : t * (α + β) = α) (hρ : 0 < ρ)
    (hδ : δ ^ 2 ≤ (1 - t) * α ^ 2 + t * β ^ 2 - t * (1 - t) * L ^ 2) (ha : M + c / L - η ≤ a)
    (hc : 0 ≤ c) (hη : 0 ≤ η) (homogeneous_pred : 0 ≤ lam) (hM : η + lam * (L / (4 * ρ) + 1 / 2) ≤ M) :
    M * L + t * c - (η * L + lam * ρ) + lam * δ ≤ α * a + β * M := by
  have htc : t * c ≤ α * (c / L) := by
    have h : t * L * (c / L) ≤ α * (c / L) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    rwa [mul_assoc, mul_div_cancel₀ _ hL.ne'] at h
  nlinarith [mul_le_mul_of_nonneg_left (deviation_le_of_triangle_excess hL hs ht hρ hδ) homogeneous_pred,
    mul_le_mul_of_nonneg_left ha hα, mul_le_mul_of_nonneg_left hM (by linarith : 0 ≤ α + β - L),
    mul_nonneg hβ hη]

theorem geodesic_functional_estimate {P : Type} (F : MonotoneTensorFunctional P) (k w x : P) (pt : Set.Icc (0 : ℝ) 1 → P)
    {L ρ a M c lam η : ℝ} (hL : 0 < L) (hkx : F.d k x = L)
    (exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ t, F.d k (pt t) = t * L ∧ F.d (pt t) x = (1 - t) * L) (hρ : 0 < ρ)
    (ha : M + c / L - η ≤ a) (hc : 0 ≤ c) (hη : 0 ≤ η) (homogeneous_pred : 0 ≤ lam)
    (hM : η + lam * (L / (4 * ρ) + 1 / 2) ≤ M) :
    ∃ t : Set.Icc (0 : ℝ) 1,
      M * L + t * c - (η * L + lam * ρ) + lam * F.d w (pt t) ≤ F.d k w * a + F.d w x * M := by
  have hs : L ≤ F.d k w + F.d w x := hkx ▸ F.dist_triangle_1 k w x
  have hr : F.d k w / (F.d k w + F.d w x) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (F.degree_nonneg_of_frame k w) (by linarith),
      (div_le_one (by linarith)).2 (by linarith [F.degree_nonneg_of_frame w x])⟩
  obtain ⟨h1, h2⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings ⟨_, hr⟩
  have uniform_point_valuation_bound := F.common_zero_iff_of_span_eq (x := k) (v := x) (c := pt ⟨_, hr⟩) hr (by rw [h1, hkx]) (by rw [h2, hkx]) w
  rw [F.dist_comm_1 x w, hkx] at uniform_point_valuation_bound
  refine ⟨⟨_, hr⟩, ?_⟩
  rw [F.dist_comm_1 w (pt _)]
  exact weighted_triangle_excess_bound (F.degree_nonneg_of_frame k w) (F.degree_nonneg_of_frame w x) hL hs hr.1 (div_mul_cancel₀ _ (by linarith))
    hρ uniform_point_valuation_bound ha hc hη homogeneous_pred hM

theorem eventually_exists_nat_log_in_interval {η : ℝ} (hη : 0 < η) : ∀ᶠ m : ℕ in atTop, ∀ s : ℝ, 0 ≤ s → ∃ d : ℕ, 0 < d ∧
    Real.log m + s - η ≤ Real.log d ∧ Real.log d ≤ Real.log m + s := by
  have hq : 0 < 1 - Real.exp (-η) := by
    have := Real.exp_lt_exp.2 (neg_lt_zero.2 hη)
    rw [Real.exp_zero] at this
    linarith
  filter_upwards [eventually_ge_atTop (max 1 ⌈1 / (1 - Real.exp (-η))⌉₊)] with m hm s hs
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (le_max_left _ _).trans hm
  have parabolic_lie_automorphism_iff_real : 1 ≤ (m : ℝ) * (1 - Real.exp (-η)) := by
    rw [← div_le_iff₀ hq]
    exact (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hm)
  have uniform_points_of_dehomogenization := Real.one_le_exp hs
  have hy : 1 ≤ (m : ℝ) * Real.exp s := by nlinarith
  have hd : (0 : ℝ) < ⌊(m : ℝ) * Real.exp s⌋₊ := by exact_mod_cast Nat.floor_pos.2 hy
  have exh_100 : Real.log m + s = Real.log ((m : ℝ) * Real.exp s) := by
    rw [Real.log_mul (by positivity) (Real.exp_pos s).ne', Real.log_exp]
  refine ⟨_, Nat.floor_pos.2 hy, ?_, exh_100 ▸ Real.log_le_log hd (Nat.floor_le (by linarith))⟩
  calc Real.log m + s - η = Real.log ((m : ℝ) * Real.exp s * Real.exp (-η)) := by
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', ← exh_100, Real.log_exp]; ring
    _ ≤ _ := Real.log_le_log (by positivity) (by
        nlinarith [Nat.lt_floor_add_one ((m : ℝ) * Real.exp s),
          mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ m) hq.le) (sub_nonneg.2 uniform_points_of_dehomogenization)])

end Ari_102.FiniteConfigurations.FiniteProduct_1
