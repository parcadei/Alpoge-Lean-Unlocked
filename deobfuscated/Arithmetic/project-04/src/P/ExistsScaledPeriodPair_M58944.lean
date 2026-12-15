module
public import P.WeierstrassUniformizationPoint_M37826

@[expose] public section

namespace Corollaries_1

private noncomputable def rescale_period_pair (L : PeriodPair) {c : ℂ} (hc : c ≠ 0) : PeriodPair where
  ω₁ := L.ω₁ / c
  ω₂ := L.ω₂ / c
  indep := LinearIndependent.pair_iff.mpr fun s t h ↦
    LinearIndependent.pair_iff.mp L.indep s t <| by
      rwa [← smul_div_assoc, ← smul_div_assoc, ← add_div, div_eq_zero_iff, or_iff_left hc]
        at h

private lemma mem_rescaled_lattice_iff_mul_mem {L : PeriodPair} {c : ℂ} (hc : c ≠ 0) {z : ℂ} :
    z ∈ (rescale_period_pair L hc).lattice ↔ c * z ∈ L.lattice := by
  simp only [PeriodPair.mem_lattice, rescale_period_pair]
  refine exists₂_congr fun m n ↦ ?_
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hc, mul_comm z]

private noncomputable def scaled_lattice_equiv_1 (L : PeriodPair) {c : ℂ} (hc : c ≠ 0) :
    L.lattice ≃ (rescale_period_pair L hc).lattice where
  toFun l := ⟨l / c, (mem_rescaled_lattice_iff_mul_mem hc).mpr <| by
    rw [mul_div_cancel₀ _ hc]; exact l.2⟩
  invFun l := ⟨c * l, (mem_rescaled_lattice_iff_mul_mem hc).mp l.2⟩
  left_inv l := Subtype.ext <| mul_div_cancel₀ _ hc
  right_inv l := Subtype.ext <| mul_div_cancel_left₀ _ hc

private lemma coe_scaled_lattice_map (L : PeriodPair) {c : ℂ} (hc : c ≠ 0) (l : L.lattice) :
    ((scaled_lattice_equiv_1 L hc l : ℂ)) = l / c := rfl

private lemma eisenstein_rescale (L : PeriodPair) {c : ℂ} (hc : c ≠ 0) (n : ℕ) :
    (rescale_period_pair L hc).G n = c ^ n * L.G n := by
  rw [PeriodPair.G, PeriodPair.G, ← (scaled_lattice_equiv_1 L hc).tsum_eq, ← tsum_mul_left]
  congr with l
  rw [coe_scaled_lattice_map, div_pow, inv_div, div_eq_mul_inv]

private lemma weierstrass_p_rescale (L : PeriodPair) {c : ℂ} (hc : c ≠ 0) (z : ℂ) :
    (rescale_period_pair L hc).weierstrassP z = c ^ 2 * L.weierstrassP (c * z) := by
  rw [PeriodPair.weierstrassP, PeriodPair.weierstrassP, ← (scaled_lattice_equiv_1 L hc).tsum_eq,
    ← tsum_mul_left]
  congr with l
  rw [coe_scaled_lattice_map]
  have h : z - (l : ℂ) / c = (c * z - l) / c := by field_simp
  rw [h, div_pow, div_pow, one_div_div, one_div_div, mul_sub, div_eq_mul_one_div (c ^ 2),
    div_eq_mul_one_div (c ^ 2) ((l : ℂ) ^ 2)]

private lemma deriv_weierstrass_p_rescale (L : PeriodPair) {c : ℂ} (hc : c ≠ 0) (z : ℂ) :
    (rescale_period_pair L hc).derivWeierstrassP z = c ^ 3 * L.derivWeierstrassP (c * z) := by
  rw [PeriodPair.derivWeierstrassP, PeriodPair.derivWeierstrassP,
    ← (scaled_lattice_equiv_1 L hc).tsum_eq, mul_neg, ← tsum_mul_left]
  congr 1
  congr with l
  rw [coe_scaled_lattice_map]
  have h : z - (l : ℂ) / c = (c * z - l) / c := by field_simp
  rw [h, div_pow, div_div_eq_mul_div, mul_comm 2, mul_div_assoc]

theorem exists_scaled_period_pair (L : PeriodPair) {c : ℂ} (hc : c ≠ 0) :
    ∃ L' : PeriodPair, (∀ z, z ∈ L'.lattice ↔ c * z ∈ L.lattice) ∧ L'.g₂ = c ^ 4 * L.g₂ ∧
      L'.g₃ = c ^ 6 * L.g₃ ∧ ∀ z, L'.weierstrassP z = c ^ 2 * L.weierstrassP (c * z) ∧
        L'.derivWeierstrassP z = c ^ 3 * L.derivWeierstrassP (c * z) := by
  refine ⟨rescale_period_pair L hc, fun z ↦ mem_rescaled_lattice_iff_mul_mem hc, ?_, ?_,
    fun z ↦ ⟨weierstrass_p_rescale L hc z, deriv_weierstrass_p_rescale L hc z⟩⟩
  · rw [PeriodPair.g₂, PeriodPair.g₂, eisenstein_rescale]
    ring
  · rw [PeriodPair.g₃, PeriodPair.g₃, eisenstein_rescale]
    ring

end Corollaries_1
