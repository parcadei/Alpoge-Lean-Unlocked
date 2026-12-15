module
public import P.ComplSubsetOfCountableBoundary_M81287
public import P.PeriodFiberConditionOfEncard_M60707
public import P.FourierPeriodFiberEstimate_M30294

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

theorem matrix_differential_condition_1 : derivative_continuity_estimate := by
  intro hE hO hC hA hL hT M f a c L hM hc ha hf hP
  obtain ⟨B, hBc, hB⟩ := hC M f a c L hM hc ha hf hP
  set K : ℝ := 4 * π ^ 2 * (c : ℝ) ^ 2 * cusp_form_size f with hK
  have h_loc_876 : 0 < period_pair_height L := (hL L (fun _ => 0) 0 aemeasurable_const).2.2
  have key : ∀ (k : ℕ) (w₀ : ℂ), period_expansion_condition M a c L k w₀ → (k : ℝ) * period_pair_height L ≤ K := by
    intro k w₀ h₀
    have hsub : Bᶜ ⊆ {w | period_expansion_condition M a c L k w} :=
      compl_subset_of_countable_boundary (hO M f a c L k hM hc ha hf) ⟨w₀, h₀⟩ hBc
        (hB k)
    exact fourier_period_fiber_estimate hE hA hL hT f hM hc ha hf hP hBc fun w hw => hsub hw
  have hK0 : 0 ≤ K / period_pair_height L := by
    have h0 : period_expansion_condition M a c L 0 0 := ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
    have := key 0 0 h0
    simp only [Nat.cast_zero, zero_mul] at this
    positivity
  set N : ℕ := ⌊K / period_pair_height L⌋₊ with hN
  have hle : ∀ w : ℂ, {x : MulAction.orbitRel.Quotient (Gamma0 M) ℍ |
      ∃ τ : ℍ, Quotient.mk'' τ = x ∧ c * integral_fourier_series a τ - w ∈ L.lattice}.encard ≤ N := by
    intro w
    by_contra hlt
    rw [not_le] at hlt
    have h1 : ((N + 1 : ℕ) : ℕ∞) ≤ {x : MulAction.orbitRel.Quotient (Gamma0 M) ℍ |
        ∃ τ : ℍ, Quotient.mk'' τ = x ∧ c * integral_fourier_series a τ - w ∈ L.lattice}.encard := by
      rw [Nat.cast_add, Nat.cast_one]
      exact Order.add_one_le_of_lt hlt
    have h2 := key (N + 1) w (period_fiber_condition_of_encard h1)
    have h3 : ((N + 1 : ℕ) : ℝ) ≤ K / period_pair_height L := by
      rw [le_div_iff₀ h_loc_876]
      exact h2
    have h4 := Nat.lt_floor_add_one (K / period_pair_height L)
    push_cast at h3 h4
    linarith
  have hD : period_vanishing_order (Gamma0 M) a c L ≤ N := iSup_le hle
  have htop : period_vanishing_order (Gamma0 M) a c L ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top N) hD
  refine ⟨(period_vanishing_order (Gamma0 M) a c L).toNat, (ENat.natCast_toNat htop).symm, ?_⟩
  have hDN : (period_vanishing_order (Gamma0 M) a c L).toNat ≤ N := by
    rw [← ENat.natCast_le_natCast, ENat.natCast_toNat htop]
    exact hD
  calc ((period_vanishing_order (Gamma0 M) a c L).toNat : ℝ) * period_pair_height L
      ≤ (N : ℝ) * period_pair_height L := by gcongr
    _ ≤ K / period_pair_height L * period_pair_height L := by
      gcongr
      exact Nat.floor_le hK0
    _ = K := div_mul_cancel₀ K h_loc_876.ne'

end Corollaries_1
