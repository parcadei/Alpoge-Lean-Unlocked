module
public import P.FiberCountLeLatticeCosetSum_M22304
public import P.AeMeasurableFundamentalDomainFiberCoun_M23551

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal
theorem fourier_period_fiber_estimate (hE : weierstrass_period_condition_1) (hA : complex_derivative_area_formula) (hL : lattice_periodization_integral_bounds)
    (hT : continuous_derivative_condition_2) {M : ℕ} (f : CuspForm (Gamma0 M) 2) {a : ℕ → ℤ} {c : ℕ} {L : PeriodPair}
    {k : ℕ} {B : Set ℂ} (hM : 1 ≤ M) (hc : 1 ≤ c) (ha : a 1 ≠ 0) (hf : has_fourier_coefficients f a)
    (hP : period_pair_condition_1 (Gamma0 M) a c L) (hB : B.Countable) (hk : ∀ w ∉ B, period_expansion_condition M a c L k w) :
    (k : ℝ) * period_pair_height L ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 * cusp_form_size f := by
  have : NeZero M := ⟨by omega⟩
  set s : Set ℂ := ((↑) : ℍ → ℂ) '' ModularGroup.fd
  set S : SL(2, ℤ) ⧸ Gamma0 M → ℂ → ℝ≥0∞ := fun σ w =>
    ((s ∩ (fun z : ℂ => (c : ℂ) * integral_fourier_series a ((σ.out)⁻¹ • ofComplex z)) ⁻¹' {w}).encard : ℝ≥0∞)
  have hlo_133 := fun σ : SL(2, ℤ) ⧸ Gamma0 M =>
    ae_measurable_fundamental_domain_fiber_count hE hA f hM hc ha hf ((σ.out)⁻¹)
  have hmeas : AEMeasurable (fun w => ∑' σ, S σ w) :=
    AEMeasurable.tsum fun σ => (hlo_133 σ).1
  have hae : ∀ᵐ w : ℂ, (k : ℝ≥0∞) ≤ ∑' l : L.lattice, ∑' σ, S σ (w + l) := by
    have h0 : volume B = 0 := hB.measure_zero volume
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with w hw
    exact fiber_count_le_lattice_coset_sum hP (hk w hw)
  have h_loc_10758 := (hL L (fun w => ∑' σ, S σ w) k hmeas).1 hae
  have hint : ∫⁻ w, ∑' σ, S σ w =
      ENNReal.ofReal (4 * π ^ 2 * (c : ℝ) ^ 2) * ENNReal.ofReal (cusp_form_size f) := by
    rw [lintegral_tsum fun σ => (hlo_133 σ).1, (hT M f hM).1, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun σ => (hlo_133 σ).2
  have hP0 : 0 ≤ cusp_form_size f :=
    finsum_nonneg fun σ => integral_nonneg fun z => sq_nonneg _
  have analytic_geometry : 0 ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 := by positivity
  rw [hint, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k),
    ← ENNReal.ofReal_mul analytic_geometry, ENNReal.ofReal_le_ofReal_iff (mul_nonneg analytic_geometry hP0)] at h_loc_10758
  exact h_loc_10758

end Corollaries_1
