module
public import P.AevalPreservesCongruence_M85574

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition.FiniteWeights_8
variable {R : UltrafilterScale} (S : ResidueDerivationData R)

theorem eventually_lambda_pos : ∀ᶠ i in (R.U : Filter ℕ), (0 : ℝ) < S.lam i :=
  ((S.tendsto_lambda_at_top_1.mono_left R.hU).eventually_gt_atTop 0).mono fun _ h => by exact_mod_cast h

theorem scale_ratio_tends_to_zero : Tendsto (fun i => (S.lam i : ℝ) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have blo_104 := R.blo_104.mono_left R.hU
  refine squeeze_zero' ?_ ?_ ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 19 / 20)).comp blo_104)
  · filter_upwards [blo_104.eventually_gt_atTop 0] with i hi
    positivity
  · filter_upwards [R.hU S.bounded_basis_of_large_gap, blo_104.eventually_gt_atTop 0] with i hl hi
    rw [Function.comp_apply, div_le_iff₀ hi, ← Real.rpow_add_one hi.ne']
    exact hl.trans_eq (by norm_num)

variable {S} {ρ : ℕ → ℕ} {c : ℝ}

theorem bounded_scale_ratio_has_limit (h : ∀ᶠ i in (R.U : Filter ℕ), (ρ i : ℝ) ≤ c * S.lam i) :
    ∃ q, Tendsto (fun i => (ρ i : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 q) := by
  have hs : ∀ᶠ i in (R.U : Filter ℕ), (ρ i : ℝ) / S.lam i ∈ Set.Icc 0 c := by
    filter_upwards [h, eventually_lambda_pos S] with i hi hl
    exact ⟨by positivity, (div_le_iff₀ hl).2 hi⟩
  obtain ⟨q, -, hq⟩ := isCompact_Icc.ultrafilter_le_nhds
    (R.U.map fun i => (ρ i : ℝ) / S.lam i) (le_principal_iff.2 (Filter.mem_map.2 hs))
  exact ⟨q, hq⟩

theorem log_ratio_tends_to_zero (h : ∀ᶠ i in (R.U : Filter ℕ), (ρ i : ℝ) ≤ c * S.lam i) :
    Tendsto (fun i => Real.log (ρ i) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have blo_104 := (R.blo_104.mono_left R.hU).eventually_gt_atTop 0
  refine squeeze_zero' ?_ ?_ (by simpa using (scale_ratio_tends_to_zero S).const_mul c)
  · filter_upwards [blo_104] with i hi
    exact div_nonneg (Real.log_natCast_nonneg _) hi.le
  · filter_upwards [h, blo_104] with i hi hJi
    rw [mul_div_assoc']
    gcongr
    exact (Real.log_le_self (Nat.cast_nonneg _)).trans hi

theorem normalized_measure_tends_to_zero (C : ℝ) (k H : ℕ) (h : ∀ᶠ i in (R.U : Filter ℕ), (ρ i : ℝ) ≤ c * S.lam i) :
    Tendsto (fun i => prime_measure_bound C k (ρ i) H / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 0) := by
  have blo_104 := R.blo_104.mono_left R.hU
  obtain ⟨q, hq⟩ := bounded_scale_ratio_has_limit h
  have h₁ : Tendsto (fun i => Real.log (2 * H) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp blo_104).const_mul (Real.log (2 * H))
  have h₂ : Tendsto (fun i => Real.log (2 * k * ρ i) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
    have h' : ∀ᶠ i in (R.U : Filter ℕ), ((2 * k * ρ i : ℕ) : ℝ) ≤ 2 * k * c * S.lam i :=
      h.mono fun i hi => by
        push_cast
        rw [mul_assoc _ c]
        gcongr
    simpa using log_ratio_tends_to_zero h'
  have lim := ((hq.pow 2).const_mul (C * k ^ 3)).mul h₁ |>.add (((hq.pow 2).const_mul (C * k ^ 2)).mul h₂)
  rw [mul_zero, mul_zero, add_zero] at lim
  refine lim.congr' ?_
  filter_upwards [eventually_lambda_pos S, blo_104.eventually_gt_atTop 0] with i hl hi
  unfold prime_measure_bound
  field_simp

theorem ceil_size_bounds (S : ResidueDerivationData R) (a : ℝ≥0) :
    ∀ᶠ i in (R.U : Filter ℕ), ((⌈(a : ℝ) * S.lam i⌉₊ : ℕ) : ℝ) ≤ (a + 1) * S.lam i := by
  filter_upwards [(S.tendsto_lambda_at_top_1.mono_left R.hU).eventually_ge_atTop 1] with i hi
  have h₁ : (1 : ℝ) ≤ S.lam i := by exact_mod_cast hi
  have h₂ := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
  linarith

end Ari_102.number_field_zeta_condition.FiniteWeights_8
