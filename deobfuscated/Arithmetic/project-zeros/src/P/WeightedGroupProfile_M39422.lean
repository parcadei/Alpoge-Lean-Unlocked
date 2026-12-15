module

public import P.PairedIntegralsEqDiagonal_M45704
public import P.WeightedNormMulLe_M04716

@[expose] public section

namespace ExtendedRiemannHypothesis_1.IntegrableSums

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

noncomputable def admissible_scales (η β a Δ : ℝ) : Finset ℕ :=
  (Finset.range (⌈(a + Δ) / η⌉₊ + 1)).filter fun s => a ≤ (s : ℝ) * η ∧ (s : ℝ) * η + β + η ≤ a + Δ

noncomputable def profile_kernel (η β a Δ : ℝ) (ψ : ℕ → ℝ) (u : ℝ) : ℝ :=
  Real.exp (-(u / 2)) * ∑ s ∈ admissible_scales η β a Δ, Real.exp ((s : ℝ) * η / 2) * distance_sq_extrapolation_bound η ψ s u

noncomputable def weighted_sequence_bound_1 (η β : ℝ) (ψ : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1), ψ k

open scoped Classical in
noncomputable def weighted_finite_sum {κ : Type*} [Fintype κ] (η : ℝ) (φ : G → ℕ → ℕ → ℕ → ℝ)
    (scaled_pair_sum : κ → G) (num : κ → ℕ) (S : κ → Finset ℕ) (w : κ → ℕ → ℝ) : G → ℝ → ℝ :=
  fun τ u => ∑ i with scaled_pair_sum i = τ, ∑ s ∈ S i,
    w i s * distance_sq_extrapolation_bound η (φ τ ⌊(s : ℝ) * η⌋₊ (num i)) s u

open scoped Classical in
noncomputable def scaled_family_function (η : ℝ) (φ : G → ℕ → ℕ → ℕ → ℝ) (h_lt_532 : G) (n s : ℕ) :
    G → ℝ → ℝ :=
  fun τ u => if h_lt_532 = τ then distance_sq_extrapolation_bound η (φ τ ⌊(s : ℝ) * η⌋₊ n) s u else 0

noncomputable def weighted_group_profile_1 (γ : ℝ) (ψ : G → ℂ) (u0 T Δ : ℝ) (R : ℕ) (τ : G) (u : ℝ) : ℝ :=
  ∑ r ∈ Finset.range R, if (r : ℝ) * Δ ≤ u ∧ u < ((r : ℝ) + 1) * Δ then
    (∫ v in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ v) / Δ else 0

end ExtendedRiemannHypothesis_1.IntegrableSums
