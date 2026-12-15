import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusPrimeSet_M20871
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.EncardGeOfShortVector_M51919
import P.UnitSubgroup_M63431
import P.MemCongruenceSubgroupIff_M45720

namespace Deduction_1.IdealSeries.differential_continuity_condition_2

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem mem_s_unit_subgroup_1 (S : Finset (Ideal (𝓞 K))) {n : ℕ} (hn : 0 < n) (β : Kˣ)
    (h : β ^ n ∈ two_operator_vanishing_principle.submodule_group_condition_8.s_unit_subgroup K S) : β ∈ two_operator_vanishing_principle.submodule_group_condition_8.s_unit_subgroup K S := by
  classical
  unfold two_operator_vanishing_principle.submodule_group_condition_8.s_unit_subgroup at h ⊢
  simp only [Subgroup.mem_iInf] at h ⊢
  intro q hq
  have h_mem_1460 := h q hq
  obtain ⟨hqm, -⟩ := hq
  have eva_108 : q ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hqm (RingOfIntegers.not_isField K)
  let v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨q, hqm.isPrime, eva_108⟩
  have h_le_85 : v.asIdeal = q := rfl
  have : q.IsPrime := hqm.isPrime
  rw [two_operator_vanishing_principle.submodule_group_condition_8.mem_congruence_subgroup_iff] at h_mem_1460 ⊢
  obtain ⟨x, y, hx, hy, he, -⟩ := h_mem_1460
  have hvx : v.valuation K (algebraMap (𝓞 K) K x) = 1 :=
    (IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem (v := v)).2 hx
  have hvy : v.valuation K (algebraMap (𝓞 K) K y) = 1 :=
    (IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem (v := v)).2 hy
  have ten_101 : v.valuation K (β : K) ^ n = 1 := by
    have := congrArg (v.valuation K) he
    rw [map_mul, Units.val_pow_eq_pow_val, map_pow] at this
    have hx' : v.valuation K (x : K) = 1 := hvx
    have hy' : v.valuation K (y : K) = 1 := hvy
    rw [hx', hy', mul_one] at this
    exact this
  have form_nonneg_of_mem : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  have hv1 : v.valuation K (β : K) = 1 := by
    rcases lt_trichotomy (v.valuation K (β : K)) 1 with hlt | heq | hgt
    · exfalso
      have := pow_lt_one₀ zero_le hlt form_nonneg_of_mem
      rw [ten_101] at this
      exact lt_irrefl _ this
    · exact heq
    · exfalso
      have := one_lt_pow₀ hgt form_nonneg_of_mem
      rw [ten_101] at this
      exact lt_irrefl _ this
  obtain ⟨a, d, eventually_det_norm_controls_sum⟩ :=
    IsDedekindDomain.HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer v (β : K) hv1.le
  have h_loc_17015 : v.valuation K (algebraMap (𝓞 K) K (d : 𝓞 K)) = 1 :=
    (IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem (v := v)).2 d.2
  have hav : v.valuation K (algebraMap (𝓞 K) K a) = 1 := by
    rw [← eventually_det_norm_controls_sum, map_mul, hv1, h_loc_17015, mul_one]
  have ha : a ∉ q :=
    (IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem (v := v)).1 hav
  refine ⟨a, d, ha, d.2, eventually_det_norm_controls_sum, ?_⟩
  simp

end

end Deduction_1.IdealSeries.differential_continuity_condition_2
