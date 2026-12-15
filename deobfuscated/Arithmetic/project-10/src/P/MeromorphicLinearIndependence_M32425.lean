module

public import P.WeierstrassUniformizationCoordinate_M78254

@[expose] public section

namespace Corollaries_1

private noncomputable def scale_period_pair_1 (L : PeriodPair) {c : ℂ} (hc : c ≠ 0) : PeriodPair where
  ω₁ := L.ω₁ / c
  ω₂ := L.ω₂ / c
  indep := LinearIndependent.pair_iff.mpr fun s t h ↦
    LinearIndependent.pair_iff.mp L.indep s t <| by
      rwa [← smul_div_assoc, ← smul_div_assoc, ← add_div, div_eq_zero_iff, or_iff_left hc]
        at h

private lemma mem_scaled_lattice_iff_mul_mem {L : PeriodPair} {c : ℂ} (hc : c ≠ 0) {z : ℂ} :
    z ∈ (scale_period_pair_1 L hc).lattice ↔ c * z ∈ L.lattice := by
  simp only [PeriodPair.mem_lattice, scale_period_pair_1]
  refine exists₂_congr fun m n ↦ ?_
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hc, mul_comm z]

private lemma eisenstein_sum_rescale (L : PeriodPair) {c : ℂ} (hc : c ≠ 0) (n : ℕ) :
    (scale_period_pair_1 L hc).G n = c ^ n * L.G n := by
  let e : L.lattice ≃ (scale_period_pair_1 L hc).lattice :=
    { toFun l := ⟨l / c, (mem_scaled_lattice_iff_mul_mem hc).mpr <| by
        rw [mul_div_cancel₀ _ hc]; exact l.2⟩
      invFun l := ⟨c * l, (mem_scaled_lattice_iff_mul_mem hc).mp l.2⟩
      left_inv l := Subtype.ext <| mul_div_cancel₀ _ hc
      right_inv l := Subtype.ext <| mul_div_cancel_left₀ _ hc }
  rw [PeriodPair.G, PeriodPair.G, ← e.tsum_eq, ← tsum_mul_left]
  congr with l
  change ((l / c : ℂ) ^ n)⁻¹ = c ^ n * ((l : ℂ) ^ n)⁻¹
  rw [div_pow, inv_div, div_eq_mul_inv]

theorem meromorphic_linear_independence : weierstrass_meromorphic_condition_5 := by
  intro L c hc
  refine ⟨scale_period_pair_1 L hc, fun z ↦ mem_scaled_lattice_iff_mul_mem hc, ?_⟩
  simp only [period_invariant, PeriodPair.g₂, PeriodPair.g₃, eisenstein_sum_rescale]
  ring

end Corollaries_1
