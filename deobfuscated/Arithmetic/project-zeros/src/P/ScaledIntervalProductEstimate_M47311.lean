module

public import P.FiniteApproximationBound_M48169
public import P.IntervalLogIntegralConstMul_M30337

@[expose] public section

namespace ExtendedRiemannHypothesis_1.IntegrableSums

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

theorem scaled_interval_product_estimate {φ : G → ℕ → ℕ → ℕ → ℝ} {η β ε T Δ c1 γ : ℝ} {ψ : G → ℂ} {m R : ℕ}
    (hm : 4 ≤ m) (hΔ : Δ = 1 / (m : ℝ)) (hη : 0 < η) (h_le_2958 : η ≤ β) (h_mem_307 : β ≤ 1 / (4 * m))
    (hRT : (R : ℝ) * Δ ≤ T) :
    weighted_finite_sum η φ (fun i : G × Fin R => i.1) (fun i : G × Fin R => finite_approximation_bound_1 ε T Δ i.2) (fun i : G × Fin R => admissible_scales η β ((i.2 : ℕ) * Δ) Δ) (fun (i : G × Fin R) (s : ℕ) => weighted_group_error φ η β ε T Δ γ ψ i.1 i.2 * finite_error_bound ε T Δ c1 * Real.exp ((s : ℝ) * η / 2)) =
      fun τ u => finite_error_bound ε T Δ c1 * integral_transform_1 (weighted_group_profile φ η β ε T Δ γ ψ R) τ u := by
  classical
  funext τ u
  have hfl : ∀ r : ℕ, ∀ s ∈ admissible_scales η β ((r : ℝ) * Δ) Δ, ⌊(s : ℝ) * η⌋₊ = ⌊(r : ℝ) * Δ⌋₊ := by
    intro r s hs
    unfold admissible_scales at hs
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hs
    rw [hΔ] at h1 h2 ⊢
    refine floor_constant_on_grid_cell (by omega) h1 ?_
    have : (0 : ℝ) ≤ β := by linarith
    nlinarith
  have he : ∀ u : ℝ, Real.exp (u / 2) * Real.exp (-(u / 2)) = 1 := fun u => by
    rw [← Real.exp_add]; simp
  calc weighted_finite_sum η φ (fun i : G × Fin R => i.1) (fun i : G × Fin R => finite_approximation_bound_1 ε T Δ i.2) (fun i : G × Fin R => admissible_scales η β ((i.2 : ℕ) * Δ) Δ) (fun (i : G × Fin R) (s : ℕ) => weighted_group_error φ η β ε T Δ γ ψ i.1 i.2 * finite_error_bound ε T Δ c1 * Real.exp ((s : ℝ) * η / 2)) τ u
      = ∑ r : Fin R, ∑ s ∈ admissible_scales η β (((r : ℕ) : ℝ) * Δ) Δ,
          weighted_group_error φ η β ε T Δ γ ψ τ r * finite_error_bound ε T Δ c1 * Real.exp ((s : ℝ) * η / 2) *
            distance_sq_extrapolation_bound η (φ τ ⌊(s : ℝ) * η⌋₊ (finite_approximation_bound_1 ε T Δ r)) s u := by
        unfold weighted_finite_sum
        rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single τ]
        · simp
        · intro τ' _ h
          simp [h]
        · simp
    _ = ∑ r ∈ Finset.range R, ∑ s ∈ admissible_scales η β ((r : ℝ) * Δ) Δ,
          weighted_group_error φ η β ε T Δ γ ψ τ r * finite_error_bound ε T Δ c1 * Real.exp ((s : ℝ) * η / 2) *
            distance_sq_extrapolation_bound η (φ τ ⌊(s : ℝ) * η⌋₊ (finite_approximation_bound_1 ε T Δ r)) s u :=
        Fin.sum_univ_eq_sum_range (fun r : ℕ => ∑ s ∈ admissible_scales η β ((r : ℝ) * Δ) Δ,
          weighted_group_error φ η β ε T Δ γ ψ τ r * finite_error_bound ε T Δ c1 * Real.exp ((s : ℝ) * η / 2) *
            distance_sq_extrapolation_bound η (φ τ ⌊(s : ℝ) * η⌋₊ (finite_approximation_bound_1 ε T Δ r)) s u) R
    _ = ∑ r ∈ Finset.range R, finite_error_bound ε T Δ c1 * (Real.exp (u / 2) *
          (weighted_group_error φ η β ε T Δ γ ψ τ r * group_scale_profile φ η β ε T Δ τ r u)) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        unfold group_scale_profile profile_kernel group_profile_sequence
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [hfl r s hs]
        calc _ = weighted_group_error φ η β ε T Δ γ ψ τ r * finite_error_bound ε T Δ c1 * Real.exp ((s : ℝ) * η / 2) *
              distance_sq_extrapolation_bound η (φ τ ⌊(r : ℝ) * Δ⌋₊ (finite_approximation_bound_1 ε T Δ r)) s u *
                (Real.exp (u / 2) * Real.exp (-(u / 2))) := by rw [he, mul_one]
          _ = _ := by ring
    _ = finite_error_bound ε T Δ c1 * integral_transform_1 (weighted_group_profile φ η β ε T Δ γ ψ R) τ u := by
        unfold integral_transform_1 weighted_group_profile
        rw [Finset.mul_sum, Finset.mul_sum]

end ExtendedRiemannHypothesis_1.IntegrableSums
